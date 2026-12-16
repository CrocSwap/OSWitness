import Secp256k1.Keys
import Secp256k1.PublicVerification
import Secp256k1.PublicInverse
import Secp256k1.CanonicalBits
import Secp256k1.GeneratorCheck

namespace Secp256k1.ECDSA

/-- Parsed canonical scalar values; zero and high-s values may be represented,
    but verification rejects them. Opaque upstream object bytes are not exposed. -/
structure Signature where
  private mk ::
  r : Scalar
  s : Scalar

private def halfOrder : Words :=
  ⟨0xdfe92f46681b20a0, 0x5d576e7357a4501d, 0xffffffffffffffff, 0x7fffffffffffffff⟩

@[noinline] private def highBit (s : Scalar) : UInt64 := halfOrder.lessThanBit s.toWords

namespace Signature

def parseCompact (bytes : ByteArray) : Option Signature :=
  if bytes.size != 64 then none else
    let r := Words.readBE bytes
    let s := Words.readBE bytes 32
    if r.lessThanBit Words.scalarModulus != 1 || s.lessThanBit Words.scalarModulus != 1 then none
    else some ⟨Scalar.ofWords r, Scalar.ofWords s⟩

def serializeCompact (signature : Signature) : ByteArray :=
  signature.r.toWords.toBE ++ signature.s.toWords.toBE

def isHigh (signature : Signature) : Bool := highBit signature.s == 1

def normalize (signature : Signature) : Signature :=
  ⟨signature.r, Scalar.select (highBit signature.s) signature.s signature.s.neg⟩

/-- All DER lengths and branches are public. Check canonical DER length octets
    and reject lengths that cannot fit the native address space. -/
private def readLength (bytes : ByteArray) (offset limit : Nat) : Option (Nat × Nat) := Id.run do
  if offset ≥ limit then return none
  let first := bytes[offset]!
  if first == 0xff || first == 0x80 then return none
  if first < 0x80 then return some (first.toNat, offset+1)
  let count := (first &&& (0x7f : UInt8)).toNat
  if count > System.Platform.numBits / 8 || offset+1+count > limit then return none
  if bytes[offset+1]! == 0 then return none
  let mut length := 0
  for i in [:count] do length := 256*length + bytes[offset+1+i]!.toNat
  if length < 128 || length > limit-(offset+1+count) then return none
  return some (length, offset+1+count)

private def readInteger (bytes : ByteArray) (offset limit : Nat) : Option (Scalar × Nat) := do
  if offset ≥ limit || bytes[offset]! != 2 then none else
    let (length, start) ← readLength bytes (offset+1) limit
    if length == 0 || start+length > limit then none else
      let first := bytes[start]!
      if length > 1 && ((first == 0 && bytes[start+1]! < 0x80) ||
          (first == 0xff && bytes[start+1]! ≥ 0x80)) then none else
        let negative := first ≥ 0x80
        let skip := if first == 0 then 1 else 0
        let size := length-skip
        -- Upstream accepts these DER integers, representing them as scalar zero.
        if negative || size > 32 then some (Scalar.zero, start+length) else
          let padded := Bytes.replicate 0 (32-size) ++ bytes.extract (start+skip) (start+length)
          let raw := Words.readBE padded
          let value := if raw.lessThanBit Words.scalarModulus == 1 then Scalar.ofWords raw else Scalar.zero
          some (value, start+length)

def parseDER (bytes : ByteArray) : Option Signature := do
  if bytes.size == 0 || bytes[0]! != 0x30 then none else
    let (length, start) ← readLength bytes 1 bytes.size
    if start+length != bytes.size then none else
      let (r, next) ← readInteger bytes start bytes.size
      let (s, finish) ← readInteger bytes next bytes.size
      if finish != bytes.size then none else some ⟨r, s⟩

private def integerBytes (value : Scalar) : ByteArray := Id.run do
  let bytes := (ByteArray.empty.push 0) ++ value.toWords.toBE
  let mut start := 0
  for i in [:32] do
    if start == i && bytes[i]! == 0 && bytes[i+1]! < 0x80 then start := i+1
  return bytes.extract start 33

/-- The signature is a released output. Its DER length is public. -/
def serializeDER (signature : Signature) : ByteArray :=
  let r := integerBytes signature.r
  let s := integerBytes signature.s
  ((ByteArray.emptyWithCapacity 72).push 0x30 |>.push (4+r.size+s.size).toUInt8
    |>.push 2 |>.push r.size.toUInt8) ++ r ++
    ((ByteArray.empty.push 2).push s.size.toUInt8) ++ s

end Signature

/-- An attempt computes on a masked valid dummy nonce even if the supplied
    candidate is invalid. The retry bit is separate from the arithmetic result. -/
private structure SigningAttempt where
  signature : Signature
  validBit : UInt64

@[noinline] private def signingAttempt (key : SecretKey) (message : Scalar) (raw : Words) : SigningAttempt :=
  let nonceValid := raw.lessThanBit Words.scalarModulus &&& ((1 : UInt64) ^^^ raw.zeroBit)
  let nonce := Scalar.select nonceValid Scalar.one (Scalar.ofWords raw)
  let point := (Jacobian.multiplyGenerator nonce).normalize
  let r := Scalar.ofWords point.x.toWords
  let s := nonce.inverse.mul (message.add (r.mul key.scalar))
  let valid := nonceValid &&& ((1 : UInt64) ^^^ r.equalBit Scalar.zero) &&&
    ((1 : UInt64) ^^^ s.equalBit Scalar.zero)
  let s := Scalar.select (highBit s) s s.neg
  ⟨⟨r, s⟩, valid⟩

/-- Faithful RFC6979 retries. Termination of the deterministic nonce stream is
    not proved; the C API has the same unbounded retry behavior. Retry outcomes
    are observable and require an explicit release contract, not strict NI. -/
private def signDefaultLoop (key : SecretKey) (message : Scalar)
    (state : RFC6979.State) : Option Signature :=
  let (nonce, next) := RFC6979.next state
  let attempt := signingAttempt key message (Words.readBE nonce)
  if attempt.validBit == 1 then some attempt.signature else signDefaultLoop key message next
partial_fixpoint

/-- UNCHECKED deterministic ECDSA (RFC6979, low-s; 32-byte digest, optional 32-byte extra data): computes the signature WITHOUT the FR0 sign-then-verify check. Fault-injection risk
    tradeoff: a fault during signing (e.g. a glitched nonce or scalar step) can release a wrong signature that
    leaks the secret key; the checked default `ECDSA.sign` refuses to release such a signature. This variant is
    faster but carries NO FR0 claim (claim grade: functional only). Prefer `ECDSA.sign`. -/
def signUnchecked (key : SecretKey) (message : ByteArray) (extra : Option ByteArray := none) : Option Signature := do
  if message.size != 32 then none else
    let data ← match extra with
      | none => some ByteArray.empty
      | some data => if data.size == 32 then some data else none
    let m := Scalar.ofWords (Words.readBE message)
    let state := RFC6979.start (key.serialize ++ m.toWords.toBE ++ data)
    signDefaultLoop key m state

/-- A callback returns 32 nonce bytes, or none to abort. Counter is the upstream
    unsigned 32-bit attempt number. Caller-supplied callbacks need their own
    side-channel contract. Nonce bytes remain secret. -/
abbrev NonceFunction := ByteArray → ByteArray → UInt32 → Option ByteArray

private def signCustomLoop (key : SecretKey) (message : ByteArray) (m : Scalar)
    (nonce : NonceFunction) (counter : UInt32) : Option Signature := do
  let candidate ← nonce message key.serialize counter
  if candidate.size != 32 then none else
    let attempt := signingAttempt key m (Words.readBE candidate)
    if attempt.validBit == 1 then some attempt.signature
    else signCustomLoop key message m nonce (counter+(1 : UInt32))
partial_fixpoint

/-- UNCHECKED ECDSA with a caller nonce function: computes the signature WITHOUT the FR0 sign-then-verify check. Fault-injection risk
    tradeoff: a fault during signing (e.g. a glitched nonce or scalar step) can release a wrong signature that
    leaks the secret key; the checked default `ECDSA.signWithNonce` refuses to release such a signature. This variant is
    faster but carries NO FR0 claim (claim grade: functional only). Prefer `ECDSA.signWithNonce`. -/
def signWithNonceUnchecked (key : SecretKey) (message : ByteArray) (nonce : NonceFunction) : Option Signature :=
  if message.size != 32 then none else signCustomLoop key message
    (Scalar.ofWords (Words.readBE message)) nonce 0

/-- Context-aware ECDSA retains the default nonce stream, dummy-nonce
    masking, low-s normalization and retry behavior of the ordinary API. -/
@[noinline] private def signingAttemptWithView (view : Context.View) (key : SecretKey) (message : Scalar) (raw : Words) : SigningAttempt :=
  let nonceValid := raw.lessThanBit Words.scalarModulus &&& ((1 : UInt64) ^^^ raw.zeroBit)
  let nonce := Scalar.select nonceValid Scalar.one (Scalar.ofWords raw)
  let point := (view.multiply nonce).normalize
  let r := Scalar.ofWords point.x.toWords
  let s := nonce.inverse.mul (message.add (r.mul key.scalar))
  let valid := nonceValid &&& ((1 : UInt64) ^^^ r.equalBit Scalar.zero) &&&
    ((1 : UInt64) ^^^ s.equalBit Scalar.zero)
  let s := Scalar.select (highBit s) s s.neg
  ⟨⟨r, s⟩, valid⟩

/-- Faithful RFC6979 retries. Termination of the deterministic nonce stream is
    not proved; the C API has the same unbounded retry behavior. Retry outcomes
    are observable and require an explicit release contract, not strict NI. -/
private def signDefaultLoopWithView (view : Context.View) (key : SecretKey) (message : Scalar)
    (state : RFC6979.State) : Option Signature :=
  let (nonce, next) := RFC6979.next state
  let attempt := signingAttemptWithView view key message (Words.readBE nonce)
  if attempt.validBit == 1 then some attempt.signature else signDefaultLoopWithView view key message next
partial_fixpoint

/-- UNCHECKED deterministic ECDSA through a randomized context view: computes the signature WITHOUT the FR0 sign-then-verify check. Fault-injection risk
    tradeoff: a fault during signing (e.g. a glitched nonce or scalar step) can release a wrong signature that
    leaks the secret key; the checked default `ECDSA.signWithView` refuses to release such a signature. This variant is
    faster but carries NO FR0 claim (claim grade: functional only). Prefer `ECDSA.signWithView`. -/
def signWithViewUnchecked (view : Context.View) (key : SecretKey) (message : ByteArray) (extra : Option ByteArray := none) : Option Signature := do
  if message.size != 32 then none else
    let data ← match extra with
      | none => some ByteArray.empty
      | some data => if data.size == 32 then some data else none
    let m := Scalar.ofWords (Words.readBE message)
    let state := RFC6979.start (key.serialize ++ m.toWords.toBE ++ data)
    signDefaultLoopWithView view key m state

private def signCustomLoopWithView (view : Context.View) (key : SecretKey) (message : ByteArray) (m : Scalar)
    (nonce : NonceFunction) (counter : UInt32) : Option Signature := do
  let candidate ← nonce message key.serialize counter
  if candidate.size != 32 then none else
    let attempt := signingAttemptWithView view key m (Words.readBE candidate)
    if attempt.validBit == 1 then some attempt.signature
    else signCustomLoopWithView view key message m nonce (counter+(1 : UInt32))
partial_fixpoint

/-- UNCHECKED ECDSA with a caller nonce function through a randomized context view: computes the signature WITHOUT the FR0 sign-then-verify check. Fault-injection risk
    tradeoff: a fault during signing (e.g. a glitched nonce or scalar step) can release a wrong signature that
    leaks the secret key; the checked default `ECDSA.signWithNonceAndView` refuses to release such a signature. This variant is
    faster but carries NO FR0 claim (claim grade: functional only). Prefer `ECDSA.signWithNonceAndView`. -/
def signWithNonceAndViewUnchecked (view : Context.View) (key : SecretKey) (message : ByteArray) (nonce : NonceFunction) : Option Signature :=
  if message.size != 32 then none else signCustomLoopWithView view key message
    (Scalar.ofWords (Words.readBE message)) nonce 0

private def pMinusOrder : Words := ⟨0x402da1722fc9baee, 0x4551231950b75fc4, 1, 0⟩

/-- The x-coordinate test of `verifyKey` on its computed point: finite, and its affine x equals r or r+n.
    Both representatives are checked in Jacobian form, avoiding a field inversion. -/
def xMatches (point : Jacobian) (r : Scalar) : Bool :=
  if point.isInfinityBit == 1 then false else
    let rawR := r.toWords
    let rf := FE.ofWords rawR
    let z2 := point.z.square
    if (rf.mul z2).equalBit point.x == 1 then true else
      if rawR.lessThanBit pMinusOrder != 1 then false else
        ((rf.add (FE.ofWords Words.scalarModulus)).mul z2).equalBit point.x == 1

/-- Public-input verification. Reject a non-32-byte digest, high-s and zero r/s; compute
    u1*G + u2*P (u1 = z/s, u2 = r/s) and test its x-coordinate against r or r+n (`xMatches`). -/
def verifyKey (key : PublicKey) (message : ByteArray) (signature : Signature) : Bool :=
  if message.size != 32 || signature.isHigh || signature.r.equalBit Scalar.zero == 1 ||
      signature.s.equalBit Scalar.zero == 1 then false else
    let inverse := PublicInverse.scalarInverse signature.s
    let u1 := (Scalar.ofWords (Words.readBE message)).mul inverse
    let u2 := signature.r.mul inverse
    xMatches (PublicVerification.multiply key.point u1 u2) signature.r

def verifyCompact (publicKey message signature : ByteArray) : Bool :=
  match PublicKey.parse publicKey, Signature.parseCompact signature with
  | some key, some sig => verifyKey key message sig
  | _, _ => false

def verifyDER (publicKey message signature : ByteArray) : Bool :=
  match PublicKey.parse publicKey, Signature.parseDER signature with
  | some key, some sig => verifyKey key message sig
  | _, _ => false

/-! ## FR0: sign-then-verify at the result boundary
ECDSA has no stored public key; the standard FR0 predicate is `verifyKey key.publicKey` (d*G).
`fastCheck` decides the same predicate without computing d*G or the variable-base double multiplication:
`verifyKey` tests the x-coordinate of u1*G + u2*(d*G) with u1 = z/s, u2 = r/s; since d is known this point is
(u1 + u2*d)*G = ((z + r*d)/s)*G, i.e. the signer's own nonce point R = k*G re-derived from the released s.
`fastCheck` computes it with ONE fixed-base comb multiplication over an INDEPENDENT copy of the comb and its G table
(`Jacobian.multiplyGeneratorCheck`, Secp256k1/GeneratorCheck.lean; signing never reads that table) and applies
`verifyKey`'s exact x test (`xMatches`). Soundness (`Secp256k1.Spec.FR0Fast.ecdsa_fastCheck_sound`): fastCheck = true -> verifyKey d*G = true.
If a representation precondition fails (never for library-produced values) it falls back to `verifyKey`. -/

/-- FR0 check, optimized (see above). Secret-dependent arithmetic is fixed-width (scalar mul/add, comb);
    the inverted s and the compared point are public (s and r are released). -/
def fastCheck (key : SecretKey) (message : ByteArray) (signature : Signature) : Bool :=
  if message.size != 32 || signature.isHigh || signature.r.equalBit Scalar.zero == 1 ||
      signature.s.equalBit Scalar.zero == 1 then false else
  if !(key.scalar.isCanonical && signature.r.isCanonical && signature.s.isCanonical) then
    verifyKey key.publicKey message signature else
    let inverse := PublicInverse.scalarInverse signature.s
    let u1 := (Scalar.ofWords (Words.readBE message)).mul inverse
    let u2 := signature.r.mul inverse
    xMatches (Jacobian.multiplyGeneratorCheck (u1.add (u2.mul key.scalar))) signature.r

/-- FR0 result boundary: keep a candidate only if it verifies against d*G (decided by `fastCheck`). -/
def checkedSig (key : SecretKey) (message : ByteArray) (result : Option Signature) : Option Signature :=
  result.bind fun signature => if fastCheck key message signature then some signature else none

/-- Default deterministic libsecp256k1 ECDSA (RFC6979, low-s), FR0-checked: the result verifies against d*G.
    Input is a 32-byte message digest; optional extra data has exactly 32 bytes (upstream RFC6979 convention). -/
def sign (key : SecretKey) (message : ByteArray) (extra : Option ByteArray := none) : Option Signature :=
  checkedSig key message (signUnchecked key message extra)

/-- ECDSA with a caller nonce function, FR0-checked. -/
def signWithNonce (key : SecretKey) (message : ByteArray) (nonce : NonceFunction) : Option Signature :=
  checkedSig key message (signWithNonceUnchecked key message nonce)

/-- Deterministic ECDSA through a randomized context view, FR0-checked. -/
def signWithView (view : Context.View) (key : SecretKey) (message : ByteArray) (extra : Option ByteArray := none) :
    Option Signature :=
  checkedSig key message (signWithViewUnchecked view key message extra)

/-- ECDSA with a caller nonce function through a randomized context view, FR0-checked. -/
def signWithNonceAndView (view : Context.View) (key : SecretKey) (message : ByteArray) (nonce : NonceFunction) :
    Option Signature :=
  checkedSig key message (signWithNonceAndViewUnchecked view key message nonce)

end Secp256k1.ECDSA

namespace Secp256k1.ECDSA.Internal

/-- Internal recoverable signing primitive on fixed-width raw message/nonce
    words and a typed secret. The ordinary ECDSA path is unchanged. -/
@[noinline] def recoverableAttempt (key : SecretKey) (message raw : Words) :
    ECDSA.Signature × UInt64 × UInt8 :=
  let message := Scalar.ofWords message
  let nonceValid := raw.lessThanBit Words.scalarModulus &&& ((1 : UInt64) ^^^ raw.zeroBit)
  let nonce := Scalar.select nonceValid Scalar.one (Scalar.ofWords raw)
  let point := (Jacobian.multiplyGenerator nonce).normalize
  let x := point.x.toWords
  let r := Scalar.ofWords x
  let s := nonce.inverse.mul (message.add (r.mul key.scalar))
  let valid := nonceValid &&& ((1 : UInt64) ^^^ r.equalBit Scalar.zero) &&&
    ((1 : UInt64) ^^^ s.equalBit Scalar.zero)
  let high := ECDSA.highBit s
  let overflow := (1 : UInt64) ^^^ x.lessThanBit Words.scalarModulus
  let recoveryId := ((overflow <<< (1 : UInt64)) ||| ((point.y.l0 &&& (1 : UInt64)) ^^^ high)).toUInt8
  (ECDSA.Signature.mk r (Scalar.select high s s.neg),valid,recoveryId)

@[noinline] def recoverableAttemptWithView (view : Context.View) (key : SecretKey) (message raw : Words) :
    ECDSA.Signature × UInt64 × UInt8 :=
  let message := Scalar.ofWords message
  let nonceValid := raw.lessThanBit Words.scalarModulus &&& ((1 : UInt64) ^^^ raw.zeroBit)
  let nonce := Scalar.select nonceValid Scalar.one (Scalar.ofWords raw)
  let point := (view.multiply nonce).normalize
  let x := point.x.toWords
  let r := Scalar.ofWords x
  let s := nonce.inverse.mul (message.add (r.mul key.scalar))
  let valid := nonceValid &&& ((1 : UInt64) ^^^ r.equalBit Scalar.zero) &&&
    ((1 : UInt64) ^^^ s.equalBit Scalar.zero)
  let high := ECDSA.highBit s
  let overflow := (1 : UInt64) ^^^ x.lessThanBit Words.scalarModulus
  let recoveryId := ((overflow <<< (1 : UInt64)) ||| ((point.y.l0 &&& (1 : UInt64)) ^^^ high)).toUInt8
  (ECDSA.Signature.mk r (Scalar.select high s s.neg),valid,recoveryId)

end Secp256k1.ECDSA.Internal

/- Private owned-object bridges for the native ABI. Inputs are library-produced
   opaque objects. Checked public deserializers remain the untrusted boundary. -/
namespace Secp256k1.ECDSA.Native

private def signatureRead (bytes : ByteArray) : Signature :=
  ⟨Scalar.ofWords (Words.readBE bytes), Scalar.ofWords (Words.readBE bytes 32)⟩

@[export secp_lean_ecdsa_parse]
private def signatureParse (bytes : ByteArray) (der : UInt8) : Option ByteArray :=
  (if der == 0 then Signature.parseCompact bytes else Signature.parseDER bytes).map Signature.serializeCompact

@[export secp_lean_ecdsa_der]
private def signatureDER (bytes : ByteArray) : ByteArray := (signatureRead bytes).serializeDER

@[export secp_lean_ecdsa_normalize]
private def signatureNormalize (bytes : ByteArray) : ByteArray :=
  let signature := signatureRead bytes
  (ByteArray.empty.push (highBit signature.s).toUInt8) ++ signature.normalize.serializeCompact

@[export secp_lean_ecdsa_verify]
private def signatureVerify (key : PublicKey) (message signature : ByteArray) : UInt8 :=
  (verifyKey key message (signatureRead signature)).toUInt8

/-- FR0 (C ABI): decide whether a candidate (64-byte r||s) verifies against d*G of the secret object, by the same
    `fastCheck` as `checkedSig` (sound for `verifyKey key.publicKey`). -/
@[export secp_lean_ecdsa_verify_key]
private def signatureVerifyKey (key : SecretKey) (message signature : ByteArray) : UInt8 :=
  (fastCheck key message (signatureRead signature)).toUInt8

/-- The adapter retains the caller's original secret bytes for the callback;
    its owned SecretKey object has already selected the dummy one if invalid. -/
@[export secp_lean_ecdsa_attempt]
private def signatureAttempt (view : Context.View) (key : SecretKey) (message nonce : ByteArray) : ByteArray :=
  let result := Internal.recoverableAttemptWithView view key (Words.readBE message) (Words.readBE nonce)
  (ByteArray.empty.push result.2.1.toUInt8) ++ result.1.serializeCompact |>.push result.2.2

@[export secp_lean_nonce_rfc6979]
private def nonceRFC6979 (message secret data algorithm : ByteArray) (counter : UInt32) (mode : UInt8) : ByteArray :=
  (RFC6979.nonce message secret counter
    (if mode &&& 1 == 0 then none else some data)
    (if mode &&& 2 == 0 then none else some algorithm)).getD ByteArray.empty

end Secp256k1.ECDSA.Native
