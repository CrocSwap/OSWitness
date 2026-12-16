import Secp256k1.Schnorr
import Secp256k1.CanonicalBits
import Secp256k1.GeneratorCheck
import Std.Sync.Mutex

namespace Secp256k1.MuSig

private def hashScalar (tag : String) (bytes : ByteArray) : Scalar :=
  Scalar.ofWords (Words.readBE (SHA256.tagged tag.toUTF8 bytes))

private def compressed (point : Jacobian) : ByteArray :=
  (ByteArray.emptyWithCapacity 33).push ((2 : UInt8) ||| (point.y.l0 &&& 1).toUInt8) ++ point.x.toWords.toBE

private def publicPoint (point : Jacobian) : Option PublicKey :=
  if point.isInfinityBit == 1 then none else
    let point := point.normalize
    PublicKey.parse ((ByteArray.emptyWithCapacity 65).push 4 ++ point.x.toWords.toBE ++ point.y.toWords.toBE)

/-- Public aggregation state; opaque construction preserves the finite key and
    coefficient-list relationship. No opaque C object layout is exposed. -/
structure KeyAggCache where
  private mk ::
  publicKey : PublicKey
  private second : Option PublicKey
  private listHash : ByteArray
  private parityAcc : UInt64
  private tweakAcc : Scalar

private def coefficient (cache : KeyAggCache) (key : PublicKey) : Scalar :=
  if cache.second.any (fun second => key.serialize == second.serialize) then Scalar.one else
    hashScalar "KeyAgg coefficient" (cache.listHash ++ key.serialize)

/-- Input order and duplicates are significant. Public variable-time arithmetic. -/
def keyAgg (keys : Array PublicKey) : Option KeyAggCache := Id.run do
  if keys.isEmpty then return none
  let mut second := none
  let some firstKey := keys[0]? | return none
  let first := firstKey.serialize
  let mut encodings := ByteArray.emptyWithCapacity (33 * keys.size)
  for key in keys do
    encodings := encodings ++ key.serialize
    if second.isNone && key.serialize != first then second := some key
  let listHash := SHA256.tagged "KeyAgg list".toUTF8 encodings
  let mut sum := Jacobian.infinity
  for key in keys do
    let coeff := if second.any (fun s => key.serialize == s.serialize) then Scalar.one else
      hashScalar "KeyAgg coefficient" (listHash ++ key.serialize)
    sum := sum.add (PublicVerification.multiply key.point Scalar.zero coeff)
  return (publicPoint sum).map (fun key => ⟨key, second, listHash, 0, Scalar.zero⟩)

namespace KeyAggCache

def xOnly (cache : KeyAggCache) : XOnlyPublicKey := cache.publicKey.toXOnly

/-- Both EC and x-only tweak modes, including zero tweaks. A failed operation
    returns none and leaves the immutable original cache available. -/
def tweakAdd (cache : KeyAggCache) (tweak : ByteArray) (xOnly : Bool := false) : Option KeyAggCache := do
  if tweak.size != 32 then none else
    let raw := Words.readBE tweak
    if raw.lessThanBit Words.scalarModulus != 1 then none else
      let negate := if xOnly then cache.publicKey.parity.toUInt64 else 0
      let key := if negate == 1 then cache.publicKey.negate else cache.publicKey
      let result ← key.tweakAdd tweak
      let acc := Scalar.select negate cache.tweakAcc cache.tweakAcc.neg
      some ⟨result, cache.second, cache.listHash, cache.parityAcc ^^^ negate,
        acc.add (Scalar.ofWords raw)⟩

end KeyAggCache

structure PublicNonce where
  private mk ::
  private first : PublicKey
  private second : PublicKey

namespace PublicNonce

def parse (bytes : ByteArray) : Option PublicNonce := do
  if bytes.size != 66 then none else
    let first ← PublicKey.parse (bytes.extract 0 33)
    let second ← PublicKey.parse (bytes.extract 33 66)
    some ⟨first, second⟩

def serialize (nonce : PublicNonce) : ByteArray := nonce.first.serialize ++ nonce.second.serialize

end PublicNonce

structure AggregateNonce where
  private mk ::
  private first : Jacobian
  private second : Jacobian

private def serializeExt (point : Jacobian) : ByteArray :=
  if point.isInfinityBit == 1 then Bytes.replicate 0 33 else compressed point

private def parseExt (bytes : ByteArray) : Option Jacobian :=
  if bytes == Bytes.replicate 0 33 then some Jacobian.infinity else
    (PublicKey.parse bytes).map (fun key => key.point)

namespace AggregateNonce

def parse (bytes : ByteArray) : Option AggregateNonce := do
  if bytes.size != 66 then none else
    let first ← parseExt (bytes.extract 0 33)
    let second ← parseExt (bytes.extract 33 66)
    some ⟨first, second⟩

def serialize (nonce : AggregateNonce) : ByteArray := serializeExt nonce.first ++ serializeExt nonce.second

end AggregateNonce

/-- Public nonces must be finite individually; their two sums may be infinity. -/
def nonceAgg (nonces : Array PublicNonce) : Option AggregateNonce := Id.run do
  if nonces.isEmpty then return none
  let mut first := Jacobian.infinity
  let mut second := Jacobian.infinity
  for nonce in nonces do
    first := first.add nonce.first.point
    second := second.add nonce.second.point
  return some ⟨first.normalize, second.normalize⟩

structure PartialSignature where
  private mk ::
  private scalar : Scalar

namespace PartialSignature

def parse (bytes : ByteArray) : Option PartialSignature :=
  if bytes.size != 32 then none else
    let raw := Words.readBE bytes
    if raw.lessThanBit Words.scalarModulus != 1 then none else some ⟨Scalar.ofWords raw⟩

def serialize (signature : PartialSignature) : ByteArray := signature.scalar.toWords.toBE

end PartialSignature

structure Session where
  private mk ::
  private nonceParity : UInt64
  private nonceX : ByteArray
  private nonceCoeff : Scalar
  private challenge : Scalar
  private tweakPart : Scalar

private def effectiveNonce (first second : Jacobian) (coeff : Scalar) : Jacobian :=
  first.add (PublicVerification.multiply second Scalar.zero coeff)

/-- Public session processing. An infinite final nonce is replaced by G, as in
    upstream; no claim is made that arbitrary supplied nonces yield a signature. -/
def nonceProcess (nonce : AggregateNonce) (message : ByteArray) (cache : KeyAggCache) : Option Session :=
  if message.size != 32 then none else
    let keyX := cache.publicKey.point.x.toWords.toBE
    let coeff := hashScalar "MuSig/noncecoef" (nonce.serialize ++ keyX ++ message)
    let point := (effectiveNonce nonce.first nonce.second coeff).normalize
    let point := if point.isInfinityBit == 1 then Jacobian.generator else point
    let x := point.x.toWords.toBE
    let e := hashScalar "BIP0340/challenge" (x ++ keyX ++ message)
    let tweak := e.mul cache.tweakAcc
    let tweak := Scalar.select cache.publicKey.parity.toUInt64 tweak tweak.neg
    some ⟨point.y.l0 &&& 1, x, coeff, e, tweak⟩

private structure NonceData where
  first : Scalar
  second : Scalar
  publicKey : PublicKey

/-- Aliases share one mutex-protected consumption state. Neither secret payload
    nor a serializable copy is exposed. This is logical single use, not a native
    memory-erasure or allocator certificate. -/
structure SecretNonce where
  private mk ::
  private state : Std.Mutex (Option NonceData)

/-- An input randomness handle is consumed once on nonce generation. This
    prevents reuse of the same handle, not copies made before constructing it. -/
structure SecretRandomness where
  private mk ::
  private state : Std.Mutex (Option ByteArray)

namespace SecretRandomness

def new (bytes : ByteArray) : IO (Option SecretRandomness) := do
  if bytes.size != 32 then return none
  if (Words.readBE bytes).zeroBit == 1 then return none
  return some ⟨← Std.Mutex.new (some bytes)⟩

end SecretRandomness

private def takeState {α : Type} (state : Std.Mutex (Option α)) : IO (Option α) :=
  state.atomically do
    let value : Option α ← get
    set (none : Option α)
    return value

private def optional32 (bytes : Option ByteArray) : Bool := bytes.any (fun b => b.size != 32)

private def nonceSeedRaw (randomness : ByteArray) (key : Option ByteArray) (publicKey : PublicKey)
    (message : Option ByteArray) (aggregateKey : Option XOnlyPublicKey) (extra : Option ByteArray) : ByteArray :=
  let rand := match key with
    | none => randomness
    | some key => Bytes.xor (SHA256.tagged "MuSig/aux".toUTF8 randomness) key
  let pk := (ByteArray.emptyWithCapacity 34).push 33 ++ publicKey.serialize
  let agg := match aggregateKey with
    | none => Bytes.replicate 0 1
    | some key => (ByteArray.emptyWithCapacity 33).push 32 ++ key.serialize
  let msg := match message with
    | none => Bytes.replicate 0 1
    | some message => (Bytes.replicate 1 1) ++ Bytes.pushBE64 ByteArray.empty 32 ++ message
  let extra := match extra with
    | none => Bytes.replicate 0 4
    | some extra => Bytes.pushBE32 ByteArray.empty 32 ++ extra
  rand ++ pk ++ agg ++ msg ++ extra

private def nonceSeed (randomness : ByteArray) (key : Option SecretKey) (publicKey : PublicKey)
    (message : Option ByteArray) (aggregateKey : Option XOnlyPublicKey) (extra : Option ByteArray) : ByteArray :=
  nonceSeedRaw randomness (key.map SecretKey.serialize) publicKey message aggregateKey extra

private def generateNonce (randomness : ByteArray) (key : Option SecretKey) (publicKey : PublicKey)
    (message : Option ByteArray) (aggregateKey : Option XOnlyPublicKey) (extra : Option ByteArray)
    : IO (Option (SecretNonce × PublicNonce)) := do
  let seed := nonceSeed randomness key publicKey message aggregateKey extra
  let first := hashScalar "MuSig/nonce" (seed.push 0)
  let second := hashScalar "MuSig/nonce" (seed.push 1)
  let firstZero := first.equalBit Scalar.zero
  let secondZero := second.equalBit Scalar.zero
  let p1 := Jacobian.multiplyGenerator (Scalar.select firstZero first Scalar.one)
  let p2 := Jacobian.multiplyGenerator (Scalar.select secondZero second Scalar.one)
  -- Upstream assumes nonzero hash-derived nonces. Return an explicit failure in
  -- that negligible exceptional domain instead of constructing an invalid key.
  if (firstZero ||| secondZero) == 1 then return none
  let some pk1 := publicPoint p1 | return none
  let some pk2 := publicPoint p2 | return none
  let state ← Std.Mutex.new (some (NonceData.mk first second publicKey))
  return some (⟨state⟩, ⟨pk1, pk2⟩)

/-- Input presence and lengths are public. Supplied optional keys are validated
    typed keys; raw invalid-key/C-lifecycle adapters are a separate API layer. -/
def nonceGenWithAggregateKey (randomness : SecretRandomness) (publicKey : PublicKey)
    (key : Option SecretKey := none) (message : Option ByteArray := none)
    (aggregateKey : Option XOnlyPublicKey := none) (extra : Option ByteArray := none)
    : IO (Option (SecretNonce × PublicNonce)) := do
  if optional32 message || optional32 extra then return none
  let some bytes ← takeState randomness.state | return none
  generateNonce bytes key publicKey message aggregateKey extra

def nonceGen (randomness : SecretRandomness) (publicKey : PublicKey)
    (key : Option SecretKey := none) (message : Option ByteArray := none)
    (cache : Option KeyAggCache := none) (extra : Option ByteArray := none)
    : IO (Option (SecretNonce × PublicNonce)) :=
  nonceGenWithAggregateKey randomness publicKey key message (cache.map KeyAggCache.xOnly) extra

/-- The counter must never repeat for this keypair across all calls/processes.
    This caller obligation matches the upstream counter API; it is not enforced
    by constructing a new secret-nonce handle on each call. -/
def nonceGenCounter (counter : UInt64) (pair : KeyPair) (message : Option ByteArray := none)
    (cache : Option KeyAggCache := none) (extra : Option ByteArray := none)
    : IO (Option (SecretNonce × PublicNonce)) := do
  if optional32 message || optional32 extra then return none
  let randomness := Bytes.pushBE64 ByteArray.empty counter ++ Bytes.replicate 0 24
  generateNonce randomness (some pair.secret) pair.publicKey message (cache.map KeyAggCache.xOnly) extra

/-- Pure material shared by the managed handle and native fixed-storage adapters.
    Optional raw secret bytes are hashed verbatim; native scalar validity is a
    separate mask, matching upstream's invalid optional-key behavior. -/
private def nonceMaterialWithView (view : Context.View) (randomness : ByteArray) (key : Option ByteArray)
    (publicKey : PublicKey) (message : Option ByteArray) (aggregateKey : Option XOnlyPublicKey)
    (extra : Option ByteArray) : Option (NonceData × PublicNonce) := do
  let seed := nonceSeedRaw randomness key publicKey message aggregateKey extra
  let first := hashScalar "MuSig/nonce" (seed.push 0)
  let second := hashScalar "MuSig/nonce" (seed.push 1)
  let firstZero := first.equalBit Scalar.zero
  let secondZero := second.equalBit Scalar.zero
  let p1 := view.multiply (Scalar.select firstZero first Scalar.one)
  let p2 := view.multiply (Scalar.select secondZero second Scalar.one)
  if (firstZero ||| secondZero) == 1 then none else do
    let pk1 ← publicPoint p1
    let pk2 ← publicPoint p2
    some (⟨first, second, publicKey⟩, ⟨pk1, pk2⟩)

private def generateNonceWithView (view : Context.View) (randomness : ByteArray) (key : Option SecretKey) (publicKey : PublicKey)
    (message : Option ByteArray) (aggregateKey : Option XOnlyPublicKey) (extra : Option ByteArray)
    : IO (Option (SecretNonce × PublicNonce)) := do
  let some (data, publicNonce) := nonceMaterialWithView view randomness (key.map SecretKey.serialize)
    publicKey message aggregateKey extra | return none
  let state ← Std.Mutex.new (some data)
  return some (⟨state⟩, publicNonce)

/-- Input presence and lengths are public. Supplied optional keys are validated
    typed keys; raw invalid-key/C-lifecycle adapters are a separate API layer. -/
def nonceGenWithAggregateKeyAndView (view : Context.View) (randomness : SecretRandomness) (publicKey : PublicKey)
    (key : Option SecretKey := none) (message : Option ByteArray := none)
    (aggregateKey : Option XOnlyPublicKey := none) (extra : Option ByteArray := none)
    : IO (Option (SecretNonce × PublicNonce)) := do
  if optional32 message || optional32 extra then return none
  let some bytes ← takeState randomness.state | return none
  generateNonceWithView view bytes key publicKey message aggregateKey extra

def nonceGenWithView (view : Context.View) (randomness : SecretRandomness) (publicKey : PublicKey)
    (key : Option SecretKey := none) (message : Option ByteArray := none)
    (cache : Option KeyAggCache := none) (extra : Option ByteArray := none)
    : IO (Option (SecretNonce × PublicNonce)) :=
  nonceGenWithAggregateKeyAndView view randomness publicKey key message (cache.map KeyAggCache.xOnly) extra

/-- The counter must never repeat for this keypair across all calls/processes.
    This caller obligation matches the upstream counter API; it is not enforced
    by constructing a new secret-nonce handle on each call. -/
def nonceGenCounterWithView (view : Context.View) (counter : UInt64) (pair : KeyPair) (message : Option ByteArray := none)
    (cache : Option KeyAggCache := none) (extra : Option ByteArray := none)
    : IO (Option (SecretNonce × PublicNonce)) := do
  if optional32 message || optional32 extra then return none
  let randomness := Bytes.pushBE64 ByteArray.empty counter ++ Bytes.replicate 0 24
  generateNonceWithView view randomness (some pair.secret) pair.publicKey message (cache.map KeyAggCache.xOnly) extra

private def partialSignDataUnchecked (data : NonceData) (pair : KeyPair) (cache : KeyAggCache)
    (session : Session) : Option PartialSignature := do
  if data.publicKey.serialize != pair.publicKey.serialize then none else
    let bit := cache.publicKey.parity.toUInt64 ^^^ cache.parityAcc
    let secret := Scalar.select bit pair.secret.scalar pair.secret.scalar.neg
    let secret := secret.mul (coefficient cache data.publicKey)
    let first := Scalar.select session.nonceParity data.first data.first.neg
    let second := Scalar.select session.nonceParity data.second data.second.neg
    some ⟨(session.challenge.mul secret).add (first.add (session.nonceCoeff.mul second))⟩

/-- Public, variable-time partial verification, including infinity cases. -/
def partialVerify (signature : PartialSignature) (nonce : PublicNonce) (key : PublicKey)
    (cache : KeyAggCache) (session : Session) : Bool :=
  let r := effectiveNonce nonce.first.point nonce.second.point session.nonceCoeff
  let r := if session.nonceParity == 1 then r.neg else r
  let e := session.challenge.mul (coefficient cache key)
  let e := Scalar.select (cache.publicKey.parity.toUInt64 ^^^ cache.parityAcc) e e.neg
  let result := PublicVerification.multiply key.point signature.scalar.neg e
  (result.add r).isInfinityBit == 1

/-- The signer's own public nonce, recomputed from its secret nonce scalars (the FR0 check's nonce input). -/
private def ownPublicNonce (data : NonceData) : Option PublicNonce := do
  let first ← publicPoint (Jacobian.multiplyGenerator data.first)
  let second ← publicPoint (Jacobian.multiplyGenerator data.second)
  some ⟨first, second⟩

/-- FR0 check (standard form): `partialVerify` against the signer's own public nonce (recomputed from its secret
    nonce scalars) and stored public key, for this keyagg cache and session. -/
private def partialCheckStandard (data : NonceData) (pair : KeyPair) (cache : KeyAggCache) (session : Session)
    (signature : PartialSignature) : Bool :=
  (ownPublicNonce data).any fun nonce => partialVerify signature nonce pair.publicKey cache session

/-- FR0 check as run (optimized). `partialVerify` needs the effective nonce point R1 + b*R2 (b = session nonce
    coefficient). Its standard computation costs two fixed-base multiplications (the public nonce R1 = k1*G,
    R2 = k2*G) plus a variable-base multiplication b*R2. The signer knows k1, k2, so R1 + b*R2 = (k1 + b*k2)*G:
    ONE fixed-base comb multiplication, over the independent check table (`Jacobian.multiplyGeneratorCheck`, v4(c):
    nonce generation and signing never read it). The rest of `partialVerify` (challenge term, s*G - e*P with the STORED
    public key, final infinity test) is unchanged. Soundness (`Secp256k1.Spec.FR0Fast.musig_partialCheck_sound`):
    partialCheck = true -> the standard check holds. Representation preconditions (canonical scalars, nonzero
    nonce scalars, a canonical on-curve stored key) hold for every library-produced value; otherwise it falls back
    to `partialCheckStandard`. -/
private def partialCheck (data : NonceData) (pair : KeyPair) (cache : KeyAggCache) (session : Session)
    (signature : PartialSignature) : Bool :=
  let e := session.challenge.mul (coefficient cache pair.publicKey)
  let e := Scalar.select (cache.publicKey.parity.toUInt64 ^^^ cache.parityAcc) e e.neg
  let sn := signature.scalar.neg
  if data.first.isCanonical && data.second.isCanonical && session.nonceCoeff.isCanonical &&
      e.isCanonical && sn.isCanonical && data.first.equalBit Scalar.zero == 0 &&
      data.second.equalBit Scalar.zero == 0 && pair.publicKey.point.isCanonical &&
      pair.publicKey.point.onCurveBit == 1 then
    let r := Jacobian.multiplyGeneratorCheck (data.first.add (session.nonceCoeff.mul data.second))
    let r := if session.nonceParity == 1 then r.neg else r
    let result := PublicVerification.multiply pair.publicKey.point sn e
    (result.add r).isInfinityBit == 1
  else partialCheckStandard data pair cache session signature

/-- FR0 result boundary: a partial signature is released only if `partialVerify` accepts it against the signer's
    own public nonce and stored public key, for this keyagg cache and session (decided by `partialCheck`).
    Covers the PARTIAL signature only. -/
private def partialSignData (data : NonceData) (pair : KeyPair) (cache : KeyAggCache)
    (session : Session) : Option PartialSignature := do
  let signature ← partialSignDataUnchecked data pair cache session
  if partialCheck data pair cache session signature then some signature else none

/-- Consume the nonce *before* binding checks, including on failure. Concurrent
    aliases cannot both obtain the secret payload. Nonce/key binding is public;
    secret arithmetic uses masks for all parity adjustments. FR0-checked: a released partial signature passes
    `partialVerify` against this signer's own public nonce and stored public key. -/
def partialSign (nonce : SecretNonce) (pair : KeyPair) (cache : KeyAggCache)
    (session : Session) : IO (Option PartialSignature) := do
  let some data ← takeState nonce.state | return none
  return partialSignData data pair cache session

/-- UNCHECKED MuSig2 partial signing: consumes the secret nonce and computes the partial signature WITHOUT the FR0
    `partialVerify` check. Fault-injection risk tradeoff: a fault during signing can release a wrong partial
    signature that leaks the secret key (and the nonce is already consumed); the checked default
    `MuSig.partialSign` refuses to release such a signature. Faster, but carries NO FR0 claim (claim grade:
    functional only). Prefer `MuSig.partialSign`. -/
def partialSignUnchecked (nonce : SecretNonce) (pair : KeyPair) (cache : KeyAggCache)
    (session : Session) : IO (Option PartialSignature) := do
  let some data ← takeState nonce.state | return none
  return partialSignDataUnchecked data pair cache session

def partialAggregate (signatures : Array PartialSignature) (session : Session) : Option ByteArray := Id.run do
  if signatures.isEmpty then return none
  let mut s := session.tweakPart
  for signature in signatures do s := s.add signature.scalar
  return some (session.nonceX ++ s.toWords.toBE)

end Secp256k1.MuSig

/- Native-only fixed-storage bridges. PublicKey constructors remain private
   to Keys: C supplies owned public objects through its existing private decoder.
   The adapter checks tags and consumes native secret-nonce bytes; no Lean
   references escape an API call. -/
namespace Secp256k1.MuSig.Native

private def publicBytes (key : PublicKey) : ByteArray :=
  key.point.x.toWords.toBE ++ key.point.y.toWords.toBE

private def pointBytes (point : Jacobian) : ByteArray :=
  if point.isInfinityBit == 1 then Bytes.replicate 0 64
  else point.x.toWords.toBE ++ point.y.toWords.toBE

private def pointRead (bytes : ByteArray) : Jacobian :=
  if (Words.readBE bytes).zeroBit == 1 then Jacobian.infinity
  else ⟨FE.ofWords (Words.readBE bytes), FE.ofWords (Words.readBE bytes 32), FE.one⟩

private def cacheBytes (cache : KeyAggCache) : ByteArray :=
  publicBytes cache.publicKey ++ ((cache.second.map publicBytes).getD (Bytes.replicate 0 64))
    ++ cache.listHash ++ (ByteArray.empty.push cache.parityAcc.toUInt8) ++ cache.tweakAcc.toWords.toBE

@[export secp_lean_musig_cache_object]
private def cacheObject (bytes : ByteArray) (key second : PublicKey) (hasSecond : UInt8) : KeyAggCache :=
  ⟨key, if hasSecond == 0 then none else some second, bytes.extract 128 160,
    (bytes[160]! &&& 1).toUInt64, Scalar.ofWords (Words.readBE bytes 161)⟩

@[export secp_lean_musig_cache_present]
private def cachePresent (cache : KeyAggCache) : Option KeyAggCache := some cache

private def nonceBytes (nonce : PublicNonce) : ByteArray :=
  publicBytes nonce.first ++ publicBytes nonce.second
@[export secp_lean_musig_nonce_object]
private def nonceObject (first second : PublicKey) : PublicNonce := ⟨first, second⟩

private def aggregateBytes (nonce : AggregateNonce) : ByteArray :=
  pointBytes nonce.first ++ pointBytes nonce.second
@[export secp_lean_musig_aggregate_object]
private def aggregateObject (bytes : ByteArray) : AggregateNonce :=
  ⟨pointRead bytes, pointRead (bytes.extract 64 128)⟩

private def secretBytes (data : NonceData) : ByteArray :=
  data.first.toWords.toBE ++ data.second.toWords.toBE ++ publicBytes data.publicKey
@[export secp_lean_musig_secret_object]
private def secretObject (bytes : ByteArray) (key : PublicKey) : NonceData :=
  ⟨Scalar.ofWords (Words.readBE bytes), Scalar.ofWords (Words.readBE bytes 32), key⟩

private def sessionBytes (session : Session) : ByteArray :=
  (ByteArray.empty.push session.nonceParity.toUInt8) ++ session.nonceX ++ session.nonceCoeff.toWords.toBE
    ++ session.challenge.toWords.toBE ++ session.tweakPart.toWords.toBE
@[export secp_lean_musig_session_object]
private def sessionObject (bytes : ByteArray) : Session :=
  ⟨bytes[0]!.toUInt64, bytes.extract 1 33, Scalar.ofWords (Words.readBE bytes 33),
    Scalar.ofWords (Words.readBE bytes 65), Scalar.ofWords (Words.readBE bytes 97)⟩
private def partialRead (bytes : ByteArray) : PartialSignature := ⟨Scalar.ofWords (Words.readBE bytes)⟩

@[export secp_lean_musig_parse]
private def parseObject (bytes : ByteArray) (kind : UInt8) : Option ByteArray :=
  if kind == 0 then (PublicNonce.parse bytes).map nonceBytes
  else if kind == 1 then (AggregateNonce.parse bytes).map aggregateBytes
  else (PartialSignature.parse bytes).map PartialSignature.serialize

@[export secp_lean_musig_keyagg]
private def aggregateKeys (keys : Array PublicKey) : Option ByteArray :=
  (keyAgg keys).map cacheBytes

@[export secp_lean_musig_tweak]
private def tweakCache (cache : KeyAggCache) (tweak : ByteArray) (xOnly : UInt8) : Option ByteArray :=
  (cache.tweakAdd tweak (xOnly != 0)).map cacheBytes

@[export secp_lean_musig_noncegen]
private def generatePublic (view : Context.View) (key : PublicKey) (inputs : Array ByteArray)
    (cache : Option KeyAggCache) (flags : UInt8) : Option ByteArray := do
  let secret := if flags &&& 1 == 0 then none else some inputs[1]!
  let message := if flags &&& 2 == 0 then none else some inputs[2]!
  let aggregate := cache.map KeyAggCache.xOnly
  let extra := if flags &&& 8 == 0 then none else some inputs[4]!
  let (data, nonce) ← nonceMaterialWithView view inputs[0]! secret key message aggregate extra
  let valid := if flags &&& 1 == 0 then (1 : UInt64) else
    let raw := Words.readBE inputs[1]!
    raw.lessThanBit Words.scalarModulus &&& (1 ^^^ raw.zeroBit)
  return (ByteArray.empty.push valid.toUInt8) ++ secretBytes data ++ nonceBytes nonce

@[export secp_lean_musig_nonceagg]
private def aggregateNonces (nonces : Array PublicNonce) : Option ByteArray :=
  (nonceAgg nonces).map aggregateBytes

@[export secp_lean_musig_process]
private def processNonce (nonce : AggregateNonce) (message : ByteArray) (cache : KeyAggCache) : Option ByteArray :=
  (nonceProcess nonce message cache).map sessionBytes

@[export secp_lean_musig_sign]
private def signPartial (nonce : NonceData) (pair : KeyPair) (cache : KeyAggCache) (session : Session) : Option ByteArray :=
  (partialSignData nonce pair cache session).map PartialSignature.serialize

@[export secp_lean_musig_verify]
private def verifyPartial (signature : ByteArray) (nonce : PublicNonce) (key : PublicKey)
    (cache : KeyAggCache) (session : Session) : UInt8 :=
  (partialVerify (partialRead signature) nonce key cache session).toUInt8

@[export secp_lean_musig_aggregate]
private def aggregatePartials (signatures : Array ByteArray) (session : Session) : Option ByteArray :=
  partialAggregate (signatures.map partialRead) session

end Secp256k1.MuSig.Native
