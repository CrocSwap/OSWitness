import Secp256k1.ECDSA
import Secp256k1.CanonicalBits

namespace Secp256k1.Recovery

/-- Canonical r/s and a recovery id 0..3. Parsing permits zero/high-s values, as
    upstream does; recovery rejects zero scalars and impossible curve points. -/
structure Signature where
  private mk ::
  signature : ECDSA.Signature
  recoveryId : UInt8

abbrev Signature.r (signature : Signature) : Scalar := signature.signature.r
abbrev Signature.s (signature : Signature) : Scalar := signature.signature.s

namespace Signature

def parseCompact (bytes : ByteArray) (recoveryId : UInt8) : Option Signature := do
  if recoveryId >= 4 then none else
    let signature ← ECDSA.Signature.parseCompact bytes
    some ⟨signature,recoveryId⟩

/-- The recovery id is a separate result, not part of a standard wire format. -/
def serializeCompact (signature : Signature) : ByteArray × UInt8 :=
  (signature.r.toWords.toBE ++ signature.s.toWords.toBE,signature.recoveryId)

/-- Conversion preserves s, including a high-s value; normalize explicitly when
    the caller requires ordinary libsecp256k1 verification acceptance. -/
def toSignature (signature : Signature) : ECDSA.Signature :=
  signature.signature

end Signature

private structure SigningAttempt where
  signature : Signature
  validBit : UInt64

/-- Fixed-word nonce validation, low-s adjustment and recovery bits. Retry
    outcomes have the same unresolved release/ownership contract as ECDSA. -/
@[noinline] private def signingAttempt (key : SecretKey) (message : Words) (raw : Words) : SigningAttempt :=
  let (signature,valid,recoveryId) := ECDSA.Internal.recoverableAttempt key message raw
  ⟨⟨signature,recoveryId⟩,valid⟩

private def signDefaultLoop (key : SecretKey) (message : Words)
    (state : RFC6979.State) : Option Signature :=
  let (nonce,next) := RFC6979.next state
  let attempt := signingAttempt key message (Words.readBE nonce)
  if attempt.validBit == 1 then some attempt.signature else signDefaultLoop key message next
partial_fixpoint

/-- UNCHECKED recoverable deterministic ECDSA (RFC6979, low-s; 32-byte digest, optional 32-byte extra data): computes the recoverable signature WITHOUT the FR0 sign-then-verify check.
    Fault-injection risk tradeoff: a fault during signing can release a wrong signature that leaks the secret key;
    the checked default `Recovery.sign` refuses to release such a signature. Faster, but carries NO FR0 claim
    (claim grade: functional only). Prefer `Recovery.sign`. -/
def signUnchecked (key : SecretKey) (message : ByteArray) (extra : Option ByteArray := none) : Option Signature := do
  if message.size != 32 then none else
    let data ← match extra with
      | none => some ByteArray.empty
      | some data => if data.size == 32 then some data else none
    let m := Scalar.ofWords (Words.readBE message)
    signDefaultLoop key (Words.readBE message) (RFC6979.start (key.serialize ++ m.toWords.toBE ++ data))

private def signCustomLoop (key : SecretKey) (message : ByteArray) (m : Words)
    (nonce : ECDSA.NonceFunction) (counter : UInt32) : Option Signature := do
  let candidate ← nonce message key.serialize counter
  if candidate.size != 32 then none else
    let attempt := signingAttempt key m (Words.readBE candidate)
    if attempt.validBit == 1 then some attempt.signature
    else signCustomLoop key message m nonce (counter+(1 : UInt32))
partial_fixpoint

/-- UNCHECKED recoverable ECDSA with a caller nonce function: computes the recoverable signature WITHOUT the FR0 sign-then-verify check.
    Fault-injection risk tradeoff: a fault during signing can release a wrong signature that leaks the secret key;
    the checked default `Recovery.signWithNonce` refuses to release such a signature. Faster, but carries NO FR0 claim
    (claim grade: functional only). Prefer `Recovery.signWithNonce`. -/
def signWithNonceUnchecked (key : SecretKey) (message : ByteArray) (nonce : ECDSA.NonceFunction) : Option Signature :=
  if message.size != 32 then none else
    signCustomLoop key message (Words.readBE message) nonce 0

/-- Recoverable signing through a randomized generator snapshot. -/
@[noinline] private def signingAttemptWithView (view : Context.View) (key : SecretKey) (message : Words) (raw : Words) : SigningAttempt :=
  let (signature,valid,recoveryId) := ECDSA.Internal.recoverableAttemptWithView view key message raw
  ⟨⟨signature,recoveryId⟩,valid⟩

private def signDefaultLoopWithView (view : Context.View) (key : SecretKey) (message : Words)
    (state : RFC6979.State) : Option Signature :=
  let (nonce,next) := RFC6979.next state
  let attempt := signingAttemptWithView view key message (Words.readBE nonce)
  if attempt.validBit == 1 then some attempt.signature else signDefaultLoopWithView view key message next
partial_fixpoint

/-- UNCHECKED recoverable deterministic ECDSA through a randomized context view: computes the recoverable signature WITHOUT the FR0 sign-then-verify check.
    Fault-injection risk tradeoff: a fault during signing can release a wrong signature that leaks the secret key;
    the checked default `Recovery.signWithView` refuses to release such a signature. Faster, but carries NO FR0 claim
    (claim grade: functional only). Prefer `Recovery.signWithView`. -/
def signWithViewUnchecked (view : Context.View) (key : SecretKey) (message : ByteArray) (extra : Option ByteArray := none) : Option Signature := do
  if message.size != 32 then none else
    let data ← match extra with
      | none => some ByteArray.empty
      | some data => if data.size == 32 then some data else none
    let m := Scalar.ofWords (Words.readBE message)
    signDefaultLoopWithView view key (Words.readBE message) (RFC6979.start (key.serialize ++ m.toWords.toBE ++ data))

private def signCustomLoopWithView (view : Context.View) (key : SecretKey) (message : ByteArray) (m : Words)
    (nonce : ECDSA.NonceFunction) (counter : UInt32) : Option Signature := do
  let candidate ← nonce message key.serialize counter
  if candidate.size != 32 then none else
    let attempt := signingAttemptWithView view key m (Words.readBE candidate)
    if attempt.validBit == 1 then some attempt.signature
    else signCustomLoopWithView view key message m nonce (counter+(1 : UInt32))
partial_fixpoint

/-- UNCHECKED recoverable ECDSA with a caller nonce function through a randomized context view: computes the recoverable signature WITHOUT the FR0 sign-then-verify check.
    Fault-injection risk tradeoff: a fault during signing can release a wrong signature that leaks the secret key;
    the checked default `Recovery.signWithNonceAndView` refuses to release such a signature. Faster, but carries NO FR0 claim
    (claim grade: functional only). Prefer `Recovery.signWithNonceAndView`. -/
def signWithNonceAndViewUnchecked (view : Context.View) (key : SecretKey) (message : ByteArray) (nonce : ECDSA.NonceFunction) : Option Signature :=
  if message.size != 32 then none else
    signCustomLoopWithView view key message (Words.readBE message) nonce 0

private def pMinusOrder : Words := ⟨0x402da1722fc9baee,0x4551231950b75fc4,1,0⟩

/-- PUBLIC inputs: R has x=r or r+n, selected by bit 1, and parity bit 0. Recover
    Q = r^-1(sR-mG). High-s signatures are accepted; infinity and failed lifting
    are rejected. Uses public variable-time joint multiplication. -/
def recover (signature : Signature) (message : ByteArray) : Option PublicKey := do
  if message.size != 32 || signature.r.equalBit Scalar.zero == 1 ||
      signature.s.equalBit Scalar.zero == 1 then none else
    let raw := signature.r.toWords
    let overflow := (signature.recoveryId &&& (2 : UInt8)) != 0
    if overflow && raw.lessThanBit pMinusOrder != 1 then none else
      let x := if overflow then (FE.ofWords raw).add (FE.ofWords Words.scalarModulus) else FE.ofWords raw
      let leadByte := (2 : UInt8) ||| (signature.recoveryId &&& (1 : UInt8))
      let point ← PublicKey.parse ((ByteArray.empty.push leadByte) ++ x.toWords.toBE)
      let inverse := signature.r.inverse
      let u1 := ((Scalar.ofWords (Words.readBE message)).mul inverse).neg
      let u2 := signature.s.mul inverse
      let result := PublicVerification.multiply point.point u1 u2
      if result.isInfinityBit == 1 then none else
        let normalized := result.normalize
        PublicKey.parse ((ByteArray.empty.push 4) ++ normalized.x.toWords.toBE ++ normalized.y.toWords.toBE)

/-! ## FR0: sign-then-verify at the result boundary
Each public recoverable-signing entry point returns a signature only if `accepts` holds: (a) ECDSA verification
against d*G accepts its (r, s), and (b) public-key recovery from it returns d*G (compared as the canonical
uncompressed encoding). The boundary decides it with `fastAccepts`: (a) as in `ECDSA.fastCheck` (the point
((z + r*d)/s)*G, i.e. the signer's R = k*G, from ONE comb multiplication over the independent check table
`Jacobian.multiplyGeneratorCheck`, with `verifyKey`'s x test), and (b) by
checking that this R is exactly the point `recover` lifts from (r, recid) (same x incl. the r+n case, same y parity):
then recovery returns r^-1*(s*R - z*G) = d*G. No d*G, no lift_x square root, no second variable-base multiplication.
Soundness: `Secp256k1.Spec.FR0Fast.recovery_fastAccepts_sound` (fastAccepts = true -> accepts = true). -/

/-- The FR0 acceptance predicate (standard) for a recoverable signature produced by `key`. -/
def accepts (key : SecretKey) (message : ByteArray) (signature : Signature) : Bool :=
  ECDSA.verifyKey key.publicKey message signature.toSignature &&
    decide ((recover signature message).map (·.serialize false) = some (key.publicKey.serialize false))

/-- The point `recover` lifts from (r, recid) is `point`: same x (r or r+n per recid bit 1, with recover's range
    rule) and the y parity of recid bit 0. PUBLIC inputs (the nonce point of a released signature). -/
def recoveryMatches (point : Jacobian) (signature : Signature) : Bool :=
  let raw := signature.r.toWords
  let overflow := (signature.recoveryId &&& (2 : UInt8)) != 0
  if overflow && raw.lessThanBit pMinusOrder != 1 then false else
    let x := if overflow then (FE.ofWords raw).add (FE.ofWords Words.scalarModulus) else FE.ofWords raw
    let leadByte := (2 : UInt8) ||| (signature.recoveryId &&& (1 : UInt8))
    let a := PublicInverse.normalize point
    a.x.equalBit x == 1 && (a.y.l0 &&& (1 : UInt64)) == (leadByte &&& (1 : UInt8)).toUInt64

/-- FR0 check as run (optimized, see above). Falls back to `accepts` if a representation precondition fails
    (never for library-produced values). -/
def fastAccepts (key : SecretKey) (message : ByteArray) (signature : Signature) : Bool :=
  let sig := signature.toSignature
  if message.size != 32 || sig.isHigh || sig.r.equalBit Scalar.zero == 1 || sig.s.equalBit Scalar.zero == 1 then
    false else
  if !(key.scalar.isCanonical && sig.r.isCanonical && sig.s.isCanonical &&
      key.scalar.equalBit Scalar.zero == 0) then accepts key message signature else
    let inverse := PublicInverse.scalarInverse sig.s
    let u1 := (Scalar.ofWords (Words.readBE message)).mul inverse
    let u2 := sig.r.mul inverse
    let point := Jacobian.multiplyGeneratorCheck (u1.add (u2.mul key.scalar))
    ECDSA.xMatches point sig.r && recoveryMatches point signature

/-- FR0 result boundary. -/
def checkedSig (key : SecretKey) (message : ByteArray) (result : Option Signature) : Option Signature :=
  result.bind fun signature => if fastAccepts key message signature then some signature else none

/-- Recoverable deterministic ECDSA (RFC6979, low-s), FR0-checked: the result ECDSA-verifies against d*G and
    recovers d*G. Message is exactly a 32-byte digest; optional extra data has 32 bytes. -/
def sign (key : SecretKey) (message : ByteArray) (extra : Option ByteArray := none) : Option Signature :=
  checkedSig key message (signUnchecked key message extra)

/-- Recoverable ECDSA with a caller nonce function, FR0-checked. -/
def signWithNonce (key : SecretKey) (message : ByteArray) (nonce : ECDSA.NonceFunction) : Option Signature :=
  checkedSig key message (signWithNonceUnchecked key message nonce)

/-- Recoverable deterministic ECDSA through a randomized context view, FR0-checked. -/
def signWithView (view : Context.View) (key : SecretKey) (message : ByteArray) (extra : Option ByteArray := none) :
    Option Signature :=
  checkedSig key message (signWithViewUnchecked view key message extra)

/-- Recoverable ECDSA with a caller nonce function through a randomized context view, FR0-checked. -/
def signWithNonceAndView (view : Context.View) (key : SecretKey) (message : ByteArray)
    (nonce : ECDSA.NonceFunction) : Option Signature :=
  checkedSig key message (signWithNonceAndViewUnchecked view key message nonce)

end Secp256k1.Recovery

/- Private native recovery bridge. Input is a library-produced opaque object:
   canonical compact r||s followed by a recovery id in0..3. -/
namespace Secp256k1.Recovery.Native

private def signatureBytes (signature : Signature) : ByteArray :=
  signature.signature.serializeCompact ++ (ByteArray.empty.push signature.recoveryId)

private def signatureRead (bytes : ByteArray) : Option Signature :=
  Signature.parseCompact (bytes.extract 0 64) bytes[64]!

private def publicBytes (key : PublicKey) : ByteArray :=
  key.point.x.toWords.toBE ++ key.point.y.toWords.toBE

@[export secp_lean_recovery_recover]
private def recoverPublic (bytes message : ByteArray) : Option ByteArray := do
  let signature ← signatureRead bytes
  let key ← recover signature message
  return publicBytes key

/-- FR0 (C ABI): the boundary's `fastAccepts` check (implies `accepts`) on a 65-byte compact signature
    (r || s || recid) produced for `key`. -/
@[export secp_lean_recovery_accepts]
private def signatureAccepts (key : SecretKey) (message bytes : ByteArray) : UInt8 :=
  match signatureRead bytes with
  | none => 0
  | some signature => (fastAccepts key message signature).toUInt8

end Secp256k1.Recovery.Native
