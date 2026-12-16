import Secp256k1.Generator
import Secp256k1.ContextCore
import Secp256k1.VariableBase
import Secp256k1.Hash
import Secp256k1.PublicVerification

namespace Secp256k1

/-- A parsed nonzero scalar below n. The constructor is internal. -/
structure SecretKey where
  private mk ::
  scalar : Scalar

/-- A validated, finite, normalized secp256k1 point. -/
structure PublicKey where
  private mk ::
  point : Jacobian

/-- The even-y representative of a validated x-only public key. -/
structure XOnlyPublicKey where
  private mk ::
  point : Jacobian

/-- Cached public key for the libsecp256k1 keypair/signing API shape. -/
structure KeyPair where
  private mk ::
  secret : SecretKey
  publicKey : PublicKey

namespace SecretKey

/-- Secret-key validity is an explicit API result/release. No reduction before
    checking the canonical range, so n and larger encodings are rejected. -/
def parse (bytes : ByteArray) : Option SecretKey :=
  if bytes.size != 32 then none else
    let raw := Words.readBE bytes
    let valid := (raw.lessThanBit Words.scalarModulus) &&& ((1 : UInt64) ^^^ raw.zeroBit)
    if valid == 1 then some ⟨Scalar.ofWords raw⟩ else none

def serialize (key : SecretKey) : ByteArray := key.scalar.toWords.toBE

def publicKey (key : SecretKey) : PublicKey :=
  ⟨(Jacobian.multiplyGenerator key.scalar).normalize⟩

def keyPair (key : SecretKey) : KeyPair := ⟨key, key.publicKey⟩

/-- Key creation through an immutable randomized generator snapshot. Context
    factories preserve the same scalar-times-G value as the ordinary path. -/
def publicKeyWithView (key : SecretKey) (view : Context.View) : PublicKey :=
  ⟨(view.multiply key.scalar).normalize⟩

def keyPairWithView (key : SecretKey) (view : Context.View) : KeyPair :=
  ⟨key, key.publicKeyWithView view⟩

def negate (key : SecretKey) : SecretKey := ⟨key.scalar.neg⟩

/-- Canonical tweak, including zero. Failure (out of range or zero result) is
    an explicit API outcome. Arithmetic precedes the final validity branch. -/
def tweakAdd (key : SecretKey) (tweak : ByteArray) : Option SecretKey :=
  if tweak.size != 32 then none else
    let raw := Words.readBE tweak
    let result := key.scalar.add (Scalar.ofWords raw)
    let valid := raw.lessThanBit Words.scalarModulus &&& ((1 : UInt64) ^^^ result.equalBit Scalar.zero)
    if valid == 1 then some ⟨result⟩ else none

/-- Multiplicative secret-key tweak; zero and ≥n tweaks fail. -/
def tweakMul (key : SecretKey) (tweak : ByteArray) : Option SecretKey :=
  if tweak.size != 32 then none else
    let raw := Words.readBE tweak
    let result := key.scalar.mul (Scalar.ofWords raw)
    let valid := raw.lessThanBit Words.scalarModulus &&& ((1 : UInt64) ^^^ result.equalBit Scalar.zero)
    if valid == 1 then some ⟨result⟩ else none

end SecretKey

/-- Public-input point lifting with strict field range and square-root checks. -/
private def liftX (raw : Words) (odd : UInt64) : Option Jacobian :=
  if raw.lessThanBit Words.fieldModulus != 1 then none else
    let x := FE.ofWords raw
    let rhs := (x.square.mul x).add (FE.ofWords ⟨7, 0, 0, 0⟩)
    let y := rhs.sqrtCandidate
    if y.square.equalBit rhs != 1 then none else
      let y := FE.select ((y.l0 ^^^ odd) &&& (1 : UInt64)) y y.neg
      some ⟨x, y, FE.one⟩

/-- Lexicographic comparison of public, equally sized canonical encodings. -/
private def compareEncoding (a b : ByteArray) : Ordering := Id.run do
  for i in [:a.size] do
    if a[i]! < b[i]! then return .lt
    if a[i]! > b[i]! then return .gt
  return .eq

namespace PublicKey

/-- SEC1 parsing, including upstream-compatible hybrid encodings (06/07). -/
def parse (bytes : ByteArray) : Option PublicKey := do
  if bytes.size == 33 then
    let tag := bytes[0]!
    if tag != 2 && tag != 3 then none else
      let point ← liftX (Words.readBE bytes 1) ((tag &&& (1 : UInt8)).toUInt64)
      some ⟨point⟩
  else if bytes.size == 65 then
    let tag := bytes[0]!
    if tag != 4 && tag != 6 && tag != 7 then none else
      let x := Words.readBE bytes 1
      let y := Words.readBE bytes 33
      if x.lessThanBit Words.fieldModulus != 1 || y.lessThanBit Words.fieldModulus != 1 then none else
        let point : Jacobian := ⟨FE.ofWords x, FE.ofWords y, FE.one⟩
        if tag != 4 && (point.y.l0 &&& (1 : UInt64)) != (tag &&& (1 : UInt8)).toUInt64 then none
        else if point.onCurveBit != 1 then none else some ⟨point⟩
  else none

/-- The mode is public. Parity only determines a scalar output byte. -/
def serialize (key : PublicKey) (compressed : Bool := true) : ByteArray :=
  if compressed then
    let leadByte := (2 : UInt8) ||| (key.point.y.l0 &&& (1 : UInt64)).toUInt8
    (ByteArray.emptyWithCapacity 33).push leadByte ++ key.point.x.toWords.toBE
  else
    (ByteArray.emptyWithCapacity 65).push 4 ++ key.point.x.toWords.toBE ++ key.point.y.toWords.toBE

def negate (key : PublicKey) : PublicKey := ⟨key.point.neg⟩

def toXOnly (key : PublicKey) : XOnlyPublicKey :=
  ⟨Jacobian.select (key.point.y.l0 &&& (1 : UInt64)) key.point key.point.neg⟩

/-- Parity of the original full key, as returned alongside upstream x-only keys. -/
def parity (key : PublicKey) : UInt8 := (key.point.y.l0 &&& (1 : UInt64)).toUInt8

/-- Upstream orders full keys by compressed SEC1 bytes, including the prefix. -/
def compare (a b : PublicKey) : Ordering := compareEncoding a.serialize b.serialize

def sort (keys : Array PublicKey) : Array PublicKey :=
  keys.qsort (fun a b => a.compare b == .lt)

/-- PUBLIC key and tweak only: uses variable-time joint multiplication. -/
def tweakAdd (key : PublicKey) (tweak : ByteArray) : Option PublicKey :=
  if tweak.size != 32 then none else
    let raw := Words.readBE tweak
    if raw.lessThanBit Words.scalarModulus != 1 then none else
      let result := PublicVerification.multiply key.point (Scalar.ofWords raw) Scalar.one
      if result.isInfinityBit == 1 then none else some ⟨result.normalize⟩

/-- PUBLIC key and tweak only; zero and ≥n tweaks fail. -/
def tweakMul (key : PublicKey) (tweak : ByteArray) : Option PublicKey :=
  if tweak.size != 32 then none else
    let raw := Words.readBE tweak
    if raw.lessThanBit Words.scalarModulus != 1 then none else
      let result := PublicVerification.multiply key.point Scalar.zero (Scalar.ofWords raw)
      if result.isInfinityBit == 1 then none else some ⟨result.normalize⟩

/-- Sum public keys; an empty input or an infinity result fails. -/
def combine (keys : Array PublicKey) : Option PublicKey := Id.run do
  let mut result := Jacobian.infinity
  for key in keys do
    result := result.add key.point
  if result.isInfinityBit == 1 then return none
  return some ⟨result.normalize⟩

end PublicKey

namespace XOnlyPublicKey

def parse (bytes : ByteArray) : Option XOnlyPublicKey := do
  if bytes.size != 32 then none else
    let point ← liftX (Words.readBE bytes) 0
    some ⟨point⟩

def serialize (key : XOnlyPublicKey) : ByteArray := key.point.x.toWords.toBE

def compare (a b : XOnlyPublicKey) : Ordering := compareEncoding a.serialize b.serialize

/-- PUBLIC inputs: add tweak*G to the even-y representative, returning the
    full key (whose parity is needed for a subsequent tweak check). -/
def tweakAdd (key : XOnlyPublicKey) (tweak : ByteArray) : Option PublicKey :=
  PublicKey.tweakAdd ⟨key.point⟩ tweak

/-- Exact x-coordinate and parity check. Parity values other than 0/1 fail. -/
def checkTweak (key : XOnlyPublicKey) (expectedX : ByteArray) (parity : UInt8)
    (tweak : ByteArray) : Bool :=
  match key.tweakAdd tweak with
  | none => false
  | some result => result.point.x.toWords.toBE == expectedX && result.parity == parity

end XOnlyPublicKey

namespace KeyPair

def toXOnly (pair : KeyPair) : XOnlyPublicKey := pair.publicKey.toXOnly

/-- Adjust the secret to the even-y representative before adding the tweak.
    Parity uses scalar masks; the new public key uses secret-bearing fixed-base
    multiplication. Failure is the same explicit release as secret-key tweaks. -/
def tweakXOnly (pair : KeyPair) (tweak : ByteArray) : Option KeyPair := do
  let evenSecret : SecretKey := ⟨Scalar.select (pair.publicKey.point.y.l0 &&& (1 : UInt64))
    pair.secret.scalar pair.secret.scalar.neg⟩
  let secret ← evenSecret.tweakAdd tweak
  return secret.keyPair

/-- The same masked parity adjustment and tweak acceptance, with the new
    cached public key computed through the supplied generator snapshot. -/
def tweakXOnlyWithView (pair : KeyPair) (view : Context.View) (tweak : ByteArray) : Option KeyPair := do
  let evenSecret : SecretKey := ⟨Scalar.select (pair.publicKey.point.y.l0 &&& (1 : UInt64))
    pair.secret.scalar pair.secret.scalar.neg⟩
  let secret ← evenSecret.tweakAdd tweak
  return secret.keyPairWithView view

end KeyPair

namespace ECDH

/-- The upstream default: SHA256 of the compressed shared point (including y
    parity), using fixed-schedule GLV/window multiplication. -/
def sharedSecret (peer : PublicKey) (key : SecretKey) : ByteArray :=
  let shared : PublicKey := ⟨(peer.point.multiply key.scalar).normalize⟩
  SHA256.hash (shared.serialize true)

/-- Application hash callback over the canonical 32-byte x/y shared coordinates.
    Capture application data in the closure; none reports callback failure.
    Output length is application-defined, as in upstream's custom hash callback.
    The callback needs its own trace/ownership/timing contract for secret inputs. -/
abbrev HashFn := ByteArray → ByteArray → Option ByteArray

/-- Custom ECDH hashing on typed valid inputs. The shared-point computation uses
    the same fixed-schedule multiplication as default ECDH. No native callback
    or surrounding runtime side-channel certificate is claimed. -/
def sharedSecretWith (peer : PublicKey) (key : SecretKey) (hashFn : HashFn) : Option ByteArray :=
  let shared := (peer.point.multiply key.scalar).normalize
  hashFn shared.x.toWords.toBE shared.y.toWords.toBE

end ECDH

/- Private byte bridge for the native ABI. Opaque public objects are canonical
   x||y bytes produced by this library, not attacker-supplied point encodings.
   The checked SEC1/x-only parsers below are the untrusted input boundary. -/
namespace NativeKeys

private def publicBytes (key : PublicKey) : ByteArray :=
  key.point.x.toWords.toBE ++ key.point.y.toWords.toBE

private def publicRead (bytes : ByteArray) : PublicKey :=
  ⟨⟨FE.ofWords (Words.readBE bytes), FE.ofWords (Words.readBE bytes 32), FE.one⟩⟩

@[export secp_lean_public_parse]
private def publicParse (bytes : ByteArray) : Option ByteArray :=
  (PublicKey.parse bytes).map publicBytes

@[export secp_lean_xonly_parse]
private def xonlyParse (bytes : ByteArray) : Option ByteArray := do
  let key ← XOnlyPublicKey.parse bytes
  return publicBytes ⟨key.point⟩

@[export secp_lean_public_negate]
private def publicNegate (bytes : ByteArray) : ByteArray :=
  publicBytes (publicRead bytes).negate

@[export secp_lean_public_tweak]
private def publicTweak (bytes tweak : ByteArray) (multiply : UInt8) : Option ByteArray :=
  let key := publicRead bytes
  (if multiply == 0 then key.tweakAdd tweak else key.tweakMul tweak).map publicBytes

@[export secp_lean_public_combine]
private def publicCombine (keys : Array ByteArray) : Option ByteArray :=
  (PublicKey.combine (keys.map publicRead)).map publicBytes

@[export secp_lean_public_to_xonly]
private def publicToXOnly (bytes : ByteArray) : ByteArray :=
  let key := publicRead bytes
  (ByteArray.emptyWithCapacity 65).push key.parity ++ publicBytes ⟨key.toXOnly.point⟩

private def secretValidity (raw : Words) : UInt64 :=
  raw.lessThanBit Words.scalarModulus &&& ((1 : UInt64) ^^^ raw.zeroBit)

@[export secp_lean_secret_verify]
private def secretVerify (bytes : ByteArray) : UInt8 :=
  (secretValidity (Words.readBE bytes)).toUInt8

/-- The operation selector is public: 0=negate, 1=add, 2=multiply, 3=even-y
    keypair add. Parity is the cached public key's public y bit. All private
    validity checks are scalar masks; only the returned status releases them. -/
@[export secp_lean_secret_transform]
private def secretTransform (bytes tweak : ByteArray) (operation parity : UInt8) : ByteArray :=
  let raw := Words.readBE bytes
  let scalar := Scalar.ofWords raw
  let adjusted := if operation == 3 then Scalar.select parity.toUInt64 scalar scalar.neg else scalar
  let term := if operation == 0 then (⟨0, 0, 0, 0⟩ : Words) else Words.readBE tweak
  let result := if operation == 0 then scalar.neg
    else if operation == 2 then adjusted.mul (Scalar.ofWords term)
    else adjusted.add (Scalar.ofWords term)
  let tweakValid := if operation == 0 then (1 : UInt64) else term.lessThanBit Words.scalarModulus
  let valid := secretValidity raw &&& tweakValid &&& ((1 : UInt64) ^^^ result.equalBit Scalar.zero)
  let result := Scalar.select valid Scalar.zero result
  (ByteArray.emptyWithCapacity 33).push valid.toUInt8 ++ result.toWords.toBE

private def compressedBytes (bytes : ByteArray) : ByteArray :=
  (ByteArray.emptyWithCapacity 33).push ((2 : UInt8) ||| (bytes[63]! &&& 1)) ++ bytes.extract 0 32

/-- Public sorting keeps native pointers as public machine words. Generic
    arrays/boxed pointer values are outside secret-bearing arithmetic. -/
@[export secp_lean_public_sort]
private def publicSort (keys : Array (USize × ByteArray)) : Array USize :=
  let entries := keys.map (fun entry => (entry.1, compressedBytes entry.2))
  (entries.qsort (fun a b => compareEncoding a.2 b.2 == .lt)).map Prod.fst

@[export secp_lean_tagged_sha256]
private def taggedHash (tag message : ByteArray) : ByteArray := SHA256.tagged tag message

/- Owned native-only objects; constructors remain private to this module. -/
@[export secp_lean_public_object]
private def publicObject (bytes : ByteArray) : PublicKey := publicRead bytes

@[export secp_lean_xonly_object]
private def xonlyObject (bytes : ByteArray) : XOnlyPublicKey := ⟨(publicRead bytes).point⟩

@[export secp_lean_secret_object]
private def secretObject (bytes : ByteArray) : SecretKey :=
  let raw := Words.readBE bytes
  ⟨Scalar.select (secretValidity raw) Scalar.one (Scalar.ofWords raw)⟩

/-- Unchecked keypair object (pre-FR1). FR1: PRIVATE and NOT exported. It is kept only for the existing
    roundtrip lemma (Secp256k1Proofs.NativeSignatures.keypair_object_roundtrip); no C export and no public
    Lean API reaches it (decl-level reachability check: docs/fr0-fr1/IMPLEMENTATION-v1.md). -/
private def keypairObject (bytes : ByteArray) : KeyPair :=
  ⟨secretObject (bytes.extract 0 32), publicRead (bytes.extract 32 96)⟩

/-- FR1: stored keypair bytes (secret 32 || public x||y 64) are accepted only if the secret is in range and the
    stored public part is exactly the canonical x||y encoding of d*G. On acceptance the returned pair's public key
    IS d*G (not the stored bytes re-read). Any mismatch fails closed (`none`). -/
@[export secp_lean_keypair_object_checked]
private def keypairObjectChecked (bytes : ByteArray) : Option KeyPair :=
  let secret := secretObject (bytes.extract 0 32)
  if secretValidity (Words.readBE (bytes.extract 0 32)) = 1 ∧
      bytes.extract 32 96 = publicBytes secret.publicKey then
    some ⟨secret, secret.publicKey⟩
  else none

/-- FR1 characterization: accepted iff the secret is valid and the stored public part is the canonical x||y of d*G,
    and then the pair is exactly `(secretObject …).keyPair`. -/
theorem keypairObjectChecked_iff (bytes : ByteArray) (pair : KeyPair) :
    keypairObjectChecked bytes = some pair ↔
      (secretValidity (Words.readBE (bytes.extract 0 32)) = 1 ∧
        bytes.extract 32 96 = publicBytes (secretObject (bytes.extract 0 32)).publicKey) ∧
      pair = (secretObject (bytes.extract 0 32)).keyPair := by
  unfold keypairObjectChecked
  dsimp only
  split
  · rename_i hc
    simp only [Option.some.injEq]
    exact ⟨fun h => ⟨hc, h ▸ rfl⟩, fun h => h.2 ▸ rfl⟩
  · rename_i hc
    simp only [reduceCtorEq, false_iff, not_and]
    intro h1 _; exact absurd h1 hc

/-- FR1 soundness: an accepted pair's public key is d*G. -/
theorem keypairObjectChecked_sound (bytes : ByteArray) (pair : KeyPair)
    (h : keypairObjectChecked bytes = some pair) : pair.publicKey = pair.secret.publicKey := by
  obtain ⟨-, rfl⟩ := (keypairObjectChecked_iff bytes pair).mp h
  rfl

/-- FR1 on the stored bytes: an accepted keypair's stored public part is exactly the canonical x||y of d*G. -/
theorem keypairObjectChecked_stored (bytes : ByteArray) (pair : KeyPair)
    (h : keypairObjectChecked bytes = some pair) : bytes.extract 32 96 = publicBytes pair.secret.publicKey := by
  obtain ⟨⟨-, hb⟩, rfl⟩ := (keypairObjectChecked_iff bytes pair).mp h
  exact hb

/-- Invalid ECDH scalars compute the dummy-one shared point. The caller still
    invokes the application hash callback and combines validity at the return. -/
@[export secp_lean_ecdh_point]
private def ecdhPoint (peer secret : ByteArray) : ByteArray :=
  let raw := Words.readBE secret
  let valid := secretValidity raw
  let point := ((publicRead peer).point.multiply (secretObject secret).scalar).normalize
  (ByteArray.empty.push valid.toUInt8) ++ point.x.toWords.toBE ++ point.y.toWords.toBE

@[export secp_lean_ecdh_hash]
private def ecdhHash (x y : ByteArray) : ByteArray :=
  SHA256.hash ((ByteArray.empty.push ((2 : UInt8) ||| (y[31]! &&& 1))) ++ x)

end NativeKeys
end Secp256k1
