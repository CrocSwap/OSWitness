import Secp256k1.Bytes
import Secp256k1.Group

namespace Secp256k1.PublicInverse

/- Variable-time operations for PUBLIC inputs only. These definitions are not
   used by signing, nonce generation, secret-key creation or ECDH. Payloads are
   four explicit UInt64 limbs; the bounded loop counter is UInt32. -/

@[inline] def zero : Words := ⟨0, 0, 0, 0⟩
@[inline] def one : Words := ⟨1, 0, 0, 0⟩

@[inline] def isOne (a : Words) : Bool :=
  a.w0 == 1 && a.w1 == 0 && a.w2 == 0 && a.w3 == 0

@[inline] def isEven (a : Words) : Bool := a.w0 &&& (1 : UInt64) == 0

@[inline] def half (a : Words) : Words :=
  ⟨(a.w0 >>> (1 : UInt64)) ||| (a.w1 <<< (63 : UInt64)),
   (a.w1 >>> (1 : UInt64)) ||| (a.w2 <<< (63 : UInt64)),
   (a.w2 >>> (1 : UInt64)) ||| (a.w3 <<< (63 : UInt64)),
   a.w3 >>> (1 : UInt64)⟩

/-- Four-word subtraction modulo 2^256. Callers of the natural subtraction
    refinement establish that the minuend is at least the subtrahend. -/
@[inline] def sub (a b : Words) : Words :=
  let c0 := Word.borrowBit a.w0 b.w0
  let d1 := a.w1 - b.w1
  let c1 := Word.borrowBit a.w1 b.w1 ||| Word.borrowBit d1 c0
  let d2 := a.w2 - b.w2
  let c2 := Word.borrowBit a.w2 b.w2 ||| Word.borrowBit d2 c1
  ⟨a.w0-b.w0, d1-c0, d2-c1, a.w3-b.w3-c2⟩

@[inline] def addCarry (a b carry : UInt64) : UInt64 :=
  let s := a+b
  Word.borrowBit s a ||| Word.borrowBit (s+carry) s

/-- Four-word addition modulo 2^256. -/
@[inline] def add (a b : Words) : Words :=
  let c0 := addCarry a.w0 b.w0 0
  let c1 := addCarry a.w1 b.w1 c0
  let c2 := addCarry a.w2 b.w2 c1
  ⟨a.w0+b.w0, a.w1+b.w1+c0, a.w2+b.w2+c1, a.w3+b.w3+c2⟩

/-- Canonical subtraction for operands below the supplied modulus. -/
@[inline] def subMod (modulus a b : Words) : Words :=
  if a.lessThanBit b == 1 then sub modulus (sub b a) else sub a b

/-- The caller supplies ceil(modulus/2), computed once for the whole inverse. -/
@[inline] def halfMod (halfModulus a : Words) : Words :=
  if isEven a then half a else add (half a) halfModulus

/-- The fuel bound is proved from the sum of the two integer bit lengths.
    The zero-fuel result is unreachable on coprime 256-bit inputs. -/
def loop (fuel : UInt32) (modulus halfModulus u v x y : Words) : Words :=
  if fuel == 0 then zero else
  if isOne u then x else if isOne v then y else
  let next := fuel - (1 : UInt32)
  if isEven u then loop next modulus halfModulus (half u) v (halfMod halfModulus x) y
  else if isEven v then loop next modulus halfModulus u (half v) x (halfMod halfModulus y)
  else if u.lessThanBit v == 1 then
    loop next modulus halfModulus u (half (sub v u)) x
      (halfMod halfModulus (subMod modulus y x))
  else
    loop next modulus halfModulus (half (sub u v)) v
      (halfMod halfModulus (subMod modulus x y)) y
termination_by fuel.toNat
decreasing_by
  all_goals
    have hz : fuel.toNat ≠ 0 := by
      intro he
      have hw : fuel = 0 := UInt32.toNat.inj he
      simp_all
    simp only [UInt32.toNat_sub, UInt32.reduceToNat]
    have hb := fuel.toNat_lt
    omega

/-- Public-only inverse of a reduced input modulo an odd prime below 2^256.
    Zero maps to zero. The mathematical contract is proved separately. -/
def inverse (modulus a : Words) : Words :=
  if a.zeroBit == 1 then zero else
    loop (512 : UInt32) modulus (add (half modulus) one) a modulus one zero

/-- Public-input wrappers. Never substitute these in secret-bearing paths. -/
@[noinline] def fieldInverse (a : FE) : FE :=
  FE.ofWords (inverse Words.fieldModulus a.toWords)

@[noinline] def scalarInverse (a : Scalar) : Scalar :=
  Scalar.ofWords (inverse Words.scalarModulus a.toWords)

/-- Public verification normalization with a variable-time field inverse. -/
@[noinline] def normalize (a : Jacobian) : Jacobian :=
  let zi := fieldInverse a.z
  let zi2 := zi.square
  let x := a.x.mul zi2
  let y := (a.y.mul zi2).mul zi
  Jacobian.select a.isInfinityBit ⟨x, y, FE.one⟩ Jacobian.infinity

end Secp256k1.PublicInverse
