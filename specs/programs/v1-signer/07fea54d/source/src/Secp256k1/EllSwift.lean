import Secp256k1.Keys

namespace Secp256k1.EllSwift

/- Public-input ElligatorSwift maps. Branches and rejection-search iterations
   depend on the point and PRNG stream; these require explicit releases for
   `create`. This module does not supply a compiled side-channel certificate. -/

private def seven : FE := FE.ofWords ⟨7, 0, 0, 0⟩
private def c1 : FE := FE.ofWords
  ⟨0x3ec693d68e6afa40, 0x630fb68aed0a766a, 0x919bb86153cbcb16, 0x851695d49a83f8ef⟩
private def c2 : FE := FE.ofWords
  ⟨0xc1396c28719501ee, 0x9cf0497512f58995, 0x6e64479eac3434e9, 0x7ae96a2b657c0710⟩
private def c3 : FE := c1.neg
private def c4 : FE := c2.neg

private def square? (a : FE) : Bool := a.sqrtCandidate.square.equalBit a == 1
private def curveRhs (x : FE) : FE := (x.square.mul x).add seven
private def xOnCurve (x : FE) : Bool := square? (curveRhs x)

private def fractionOnCurve (n d : FE) : Bool :=
  let d4 := d.square.square
  square? (((d.mul n).mul n.square).add ((d4.times8).sub d4))

/-- The public x-coordinate map, retaining a fraction until branch selection. -/
private def decodeFraction (u t : FE) : FE × FE :=
  let u := if u.equalBit FE.zero == 1 then FE.one else u
  let s := if t.equalBit FE.zero == 1 then FE.one else t.square
  let l := u.square
  let g := (l.mul u).add seven
  let p := g.add s
  let s := if p.equalBit FE.zero == 1 then s.times4 else s
  let p := g.add s
  let d := (s.mul l).times3
  let n := (d.mul u).sub p.square
  if fractionOnCurve n d then (n, d) else
    let n := u.mul ((c1.mul s).add (c2.mul g))
    if fractionOnCurve n p then (n, p) else ((n.add (p.mul u)).neg, p)

/-- Every 64-byte string decodes. The two input field elements are reduced
    modulo p; the reduced original t selects the output y parity. -/
def decode (encoding : ByteArray) : Option PublicKey := do
  if encoding.size != 64 then none else
    let u := FE.ofWords (Words.readBE encoding)
    let t := FE.ofWords (Words.readBE encoding 32)
    let (n, d) := decodeFraction u t
    let x := n.mul d.inverse
    let leadByte := (2 : UInt8) ||| (t.l0 &&& 1).toUInt8
    PublicKey.parse ((ByteArray.emptyWithCapacity 33).push leadByte ++ x.toWords.toBE)

private def inverseUnchecked (x u : FE) (branch : UInt8) : Option FE := do
  let (s, v) ← if branch &&& 2 == 0 then do
    if xOnCurve (x.add u).neg then none else
      let s := ((u.add x).square.neg).add (u.mul x)
      let g := curveRhs u
      if !square? (s.mul g) then none else
        some (s.inverse.mul g, x)
  else do
    let s := x.sub u
    if !square? s then none else
      let q := (s.mul ((curveRhs u).times4.add ((u.square.mul s).times3))).neg
      let r := q.sqrtCandidate
      if r.square.equalBit q != 1 ||
          (branch &&& 1 != 0 && r.equalBit FE.zero == 1) || s.equalBit FE.zero == 1 then none else
        some (s, ((r.mul s.inverse).sub u).half)
  let w := s.sqrtCandidate
  let w := if branch &&& 5 == 0 || branch &&& 5 == 5 then w.neg else w
  let c := if branch &&& 1 == 0 then c3 else c4
  some (w.mul ((c.mul u).add v))

/-- Internal public-input inverse map, exposed for branch-specific vectors.
    x must be a curve x-coordinate and branch must be in [0,8).
    The encoding search follows upstream even for the negligible hash-to-u=0
    event; roundtrip guarantees for this inverse require nonzero u. -/
def inverseMap (x u : FE) (branch : UInt8) : Option FE :=
  if branch >= 8 || !xOnCurve x then none else inverseUnchecked x u branch

/- The tagged hash prefix is compressed once. Both seeds used below are 64 or
   96 bytes, so each counter then needs exactly one compression, like upstream. -/
private structure Prng where
  state : SHA256.State
  tail : ByteArray
  bytes : UInt64

private def prngStart (tag seed : ByteArray) : Prng :=
  let tagHash := SHA256.hash tag
  let state := SHA256.compressBytes SHA256.initial (tagHash ++ tagHash) 0
  let state := SHA256.compressBytes state seed 0
  ⟨state, seed.extract 64 seed.size, 64 + seed.size.toUInt64⟩

private def Prng.next (prng : Prng) (counter : UInt32) : ByteArray :=
  let tail := prng.tail.push counter.toUInt8
    |>.push (counter >>> 8).toUInt8 |>.push (counter >>> 16).toUInt8 |>.push (counter >>> 24).toUInt8
  let tail := tail.push 0x80 ++ Bytes.replicate 0 (55 - tail.size)
  let tail := Bytes.pushBE64 tail ((prng.bytes + 4) * 8)
  (SHA256.compressBytes prng.state tail 0).toBytes

private def encodeLoop (x : FE) (prng : Prng) (pool : ByteArray)
    (remaining counter : UInt32) : ByteArray × FE :=
  let (pool, remaining, counter) := if remaining == 0 then
      (prng.next counter, (64 : UInt32), counter + 1) else (pool, remaining, counter)
  let remaining := remaining - 1
  let branch := (pool[(remaining >>> 1).toNat]! >>> ((remaining &&& 1) <<< 2).toUInt8) &&& 7
  let u32 := prng.next counter
  match inverseUnchecked x (FE.ofWords (Words.readBE u32)) branch with
  | some t => (u32, t)
  | none => encodeLoop x prng pool remaining (counter + 1)
partial_fixpoint

private def encodePoint (point : Jacobian) (prng : Prng) : ByteArray :=
  let (u32, t) := encodeLoop point.x prng ByteArray.empty 0 0
  let t := if (t.l0 &&& 1) != (point.y.l0 &&& 1) then t.neg else t
  u32 ++ t.toWords.toBE

/-- Deterministic v0.7.1 encoding with mandatory 32-byte randomness. Variable
    time in the public point and randomness, matching the upstream API domain. -/
def encode (key : PublicKey) (randomness : ByteArray) : Option ByteArray :=
  if randomness.size != 32 then none else
    some (encodePoint key.point (prngStart "secp256k1_ellswift_encode".toUTF8
      (key.serialize ++ Bytes.replicate 0 31 ++ randomness)))

/-- Secret-bearing fixed-base multiplication followed by rejection search.
    Upstream explicitly declassifies the point and seeded hash state. A reviewed
    release/PRNG contract is still required here, including auxiliary randomness;
    this compatibility implementation has no unconditional trace proof. -/
def create (key : SecretKey) (auxiliary : Option ByteArray := none) : Option ByteArray :=
  if auxiliary.any (fun a => a.size != 32) then none else
    let seed := key.serialize ++ Bytes.replicate 0 32 ++ auxiliary.getD ByteArray.empty
    some (encodePoint key.publicKey.point (prngStart "secp256k1_ellswift_create".toUTF8 seed))

structure CreateResult where
  encoding : ByteArray
  validScalar : UInt64

/-- Raw creation preserves upstream's invalid-secret behavior: compute with a
    masked dummy scalar and the original secret's hash seed, then mask all 64
    output bytes to zero. Malformed public lengths return none. -/
def createRaw (secret : ByteArray) (auxiliary : Option ByteArray := none) : Option CreateResult := do
  if secret.size != 32 || auxiliary.any (fun a => a.size != 32) then none else
    let raw := Words.readBE secret
    let valid := raw.lessThanBit Words.scalarModulus &&& (1 ^^^ raw.zeroBit)
    let scalar := Scalar.select (1 ^^^ valid) (Scalar.ofWords raw) Scalar.one
    let point := (Jacobian.multiplyGenerator scalar).normalize
    let seed := secret ++ Bytes.replicate 0 32 ++ auxiliary.getD ByteArray.empty
    let encoding := encodePoint point (prngStart "secp256k1_ellswift_create".toUTF8 seed)
    let mask := (0 : UInt8) - valid.toUInt8
    let encoding := Id.run do
      let mut out := ByteArray.emptyWithCapacity 64
      for i in [:64] do out := out.push (encoding[i]! &&& mask)
      return out
    some ⟨encoding, valid⟩

/-- Context-aware creation retains the same deterministic encoding seed. -/
def createWithView (view : Context.View) (key : SecretKey) (auxiliary : Option ByteArray := none) : Option ByteArray :=
  if auxiliary.any (fun a => a.size != 32) then none else
    let seed := key.serialize ++ Bytes.replicate 0 32 ++ auxiliary.getD ByteArray.empty
    some (encodePoint (key.publicKeyWithView view).point (prngStart "secp256k1_ellswift_create".toUTF8 seed))

def createRawWithView (view : Context.View) (secret : ByteArray) (auxiliary : Option ByteArray := none) : Option CreateResult := do
  if secret.size != 32 || auxiliary.any (fun a => a.size != 32) then none else
    let raw := Words.readBE secret
    let valid := raw.lessThanBit Words.scalarModulus &&& (1 ^^^ raw.zeroBit)
    let scalar := Scalar.select (1 ^^^ valid) (Scalar.ofWords raw) Scalar.one
    let point := (view.multiply scalar).normalize
    let seed := secret ++ Bytes.replicate 0 32 ++ auxiliary.getD ByteArray.empty
    let encoding := encodePoint point (prngStart "secp256k1_ellswift_create".toUTF8 seed)
    let mask := (0 : UInt8) - valid.toUInt8
    let encoding := Id.run do
      let mut out := ByteArray.emptyWithCapacity 64
      for i in [:64] do out := out.push (encoding[i]! &&& mask)
      return out
    some ⟨encoding, valid⟩

/-- App-supplied hashing of shared x32, followed by both original encodings.
    The callback owns its application data through a closure. -/
abbrev HashFn := ByteArray → ByteArray → ByteArray → Option ByteArray

def hashBIP324 : HashFn := fun x a b =>
  some (SHA256.tagged "bip324_ellswift_xonly_ecdh".toUTF8 (a ++ b ++ x))

def hashPrefix (lead : ByteArray) : HashFn := fun x a b =>
  if lead.size != 64 then none else some (SHA256.hash (lead ++ a ++ b ++ x))

/-- X-only ECDH, with party=false for A and party=true for B. The peer decoding
    is public; secret multiplication uses the existing fixed-schedule GLV path.
    This initial implementation lifts the peer point, rather than using an
    optimized fraction-only multiplication. -/
def xdh (a b : ByteArray) (key : SecretKey) (party : Bool)
    (hashFn : HashFn := hashBIP324) : Option ByteArray := do
  if a.size != 64 || b.size != 64 then none else
    let peer ← decode (if party then a else b)
    let x := (peer.point.multiply key.scalar).normalize.x.toWords.toBE
    hashFn x a b

/-- Preserve the hash result separately from scalar validity, including the
    dummy-one result on an invalid scalar. This permits checking the C callback
    input on failures; it is not a guarantee about effects in a pure callback. -/
structure RawResult where
  output : Option ByteArray
  validScalar : UInt64

/-- Raw XDH scalar domain differs from SecretKey.parse: upstream reduces modulo
    n and rejects only zero *after* reduction, so n+1 is accepted. -/
def xdhRawResult (a b secret : ByteArray) (party : Bool)
    (hashFn : HashFn := hashBIP324) : Option RawResult := do
  if a.size != 64 || b.size != 64 || secret.size != 32 then none else
    let peer ← decode (if party then a else b)
    let scalar := Scalar.ofWords (Words.readBE secret)
    let zero := scalar.equalBit Scalar.zero
    let safeScalar := Scalar.select zero scalar Scalar.one
    let x := (peer.point.multiply safeScalar).normalize.x.toWords.toBE
    some ⟨hashFn x a b, 1 ^^^ zero⟩

def xdhRaw (a b secret : ByteArray) (party : Bool)
    (hashFn : HashFn := hashBIP324) : Option ByteArray := do
  let result ← xdhRawResult a b secret party hashFn
  if result.validScalar == 1 then result.output else none

end Secp256k1.EllSwift

/- Native-only bridges consume owned, decoded context/public objects. Hash
   callbacks remain in C so their original pointers and effects are preserved. -/
namespace Secp256k1.EllSwift.Native

private def publicBytes (key : PublicKey) : ByteArray :=
  key.point.x.toWords.toBE ++ key.point.y.toWords.toBE

@[export secp_lean_ellswift_encode]
private def encodePublic (key : PublicKey) (randomness : ByteArray) : Option ByteArray :=
  encode key randomness

@[export secp_lean_ellswift_decode]
private def decodePublic (encoding : ByteArray) : Option ByteArray :=
  (decode encoding).map publicBytes

@[export secp_lean_ellswift_create]
private def createPublic (view : Context.View) (secret auxiliary : ByteArray)
    (hasAuxiliary : UInt8) : Option ByteArray := do
  let result ← createRawWithView view secret (if hasAuxiliary == 0 then none else some auxiliary)
  return (ByteArray.empty.push result.validScalar.toUInt8) ++ result.encoding

@[export secp_lean_ellswift_point]
private def sharedPoint (a b secret : ByteArray) (party : UInt8) : Option ByteArray := do
  let result ← xdhRawResult a b secret (party != 0) (fun x _ _ => some x)
  let x ← result.output
  return (ByteArray.empty.push result.validScalar.toUInt8) ++ x

@[export secp_lean_ellswift_hash]
private def sharedHash (x a b lead : ByteArray) (bip324 : UInt8) : ByteArray :=
  if bip324 == 0 then SHA256.hash (lead ++ a ++ b ++ x)
  else SHA256.tagged "bip324_ellswift_xonly_ecdh".toUTF8 (a ++ b ++ x)

end Secp256k1.EllSwift.Native
