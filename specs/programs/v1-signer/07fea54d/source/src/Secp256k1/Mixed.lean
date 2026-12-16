import Secp256k1.Group

namespace Secp256k1

/-- Internal affine coordinates; the infinity flag is a scalar mask bit.
    Finite inputs to mixed addition must have been validated on the curve. -/
structure Affine where
  x : FE
  y : FE
  infinityBit : UInt64

namespace Affine

def infinity : Affine := ⟨FE.zero, FE.one, 1⟩

@[noinline] def select (bit : UInt64) (a b : Affine) : Affine :=
  let mask : UInt64 := (0 : UInt64) - (bit &&& (1 : UInt64))
  ⟨FE.select bit a.x b.x, FE.select bit a.y b.y,
   (a.infinityBit &&& (~~~mask)) ||| (b.infinityBit &&& mask)⟩

end Affine

namespace Jacobian

/-- Unified mixed addition/doubling, including opposite points, the y₁ = -y₂
    degeneracy with unequal x, and infinity. Every case is scalar-selected.

    The Brier–Joye slope is R/M = ((U₁+U₂)²-U₁U₂)/(S₁+S₂).
    When M = 0 use (2S₁)/(U₁-U₂). Y uses branchless field halving.
    This implements the same algebraic strategy as upstream gej_add_ge,
    with canonical field operations and explicit handling of b = infinity. -/
@[noinline] def addAffine (a : Jacobian) (b : Affine) : Jacobian :=
  let zz := a.z.square
  let u1 := a.x
  let u2 := b.x.mul zz
  let s1 := a.y
  let s2 := (b.y.mul zz).mul a.z
  let t := u1.add u2
  let m := s1.add s2
  let rr := t.square.sub (u1.mul u2)
  let degenerate := m.equalBit FE.zero
  let numerator := FE.select degenerate rr s1.twice
  let denominator := FE.select degenerate m (u1.sub u2)
  let d2 := denominator.square
  let q := (t.mul d2).neg
  let d4 := FE.select degenerate d2.square FE.zero
  let x := numerator.square.add q
  let y := ((numerator.mul (x.twice.add q)).add d4).neg.half
  let z := a.z.mul denominator
  let result := select a.isInfinityBit ⟨x, y, z⟩ ⟨b.x, b.y, FE.one⟩
  select b.infinityBit result a

end Jacobian
end Secp256k1
