import Secp256k1.Powers

namespace Secp256k1

/-- Internal Jacobian coordinates. Infinity is represented by z = 0.
    Public API constructors must validate points before reaching this layer. -/
structure Jacobian where
  x : FE
  y : FE
  z : FE
  deriving Repr

namespace Jacobian

def infinity : Jacobian := ⟨FE.zero, FE.one, FE.zero⟩

def generator : Jacobian :=
  ⟨FE.ofWords ⟨0x59f2815b16f81798, 0x029bfcdb2dce28d9,
      0x55a06295ce870b07, 0x79be667ef9dcbbac⟩,
   FE.ofWords ⟨0x9c47d08ffb10d4b8, 0xfd17b448a6855419,
      0x5da4fbfc0e1108a8, 0x483ada7726a3c465⟩, FE.one⟩

@[inline] def isInfinityBit (a : Jacobian) : UInt64 := a.z.equalBit FE.zero

/-- Selection acts on every scalar coordinate, not on the point's heap pointer. -/
@[inline] def select (bit : UInt64) (a b : Jacobian) : Jacobian :=
  ⟨FE.select bit a.x b.x, FE.select bit a.y b.y, FE.select bit a.z b.z⟩

@[inline] def neg (a : Jacobian) : Jacobian :=
  select a.isInfinityBit ⟨a.x, a.y.neg, a.z⟩ infinity

/-- EFD dbl-2009-l (a = 0), with scalar-masked infinity handling. -/
@[noinline] def doubleBaseline (a : Jacobian) : Jacobian :=
  let aa := a.x.square
  let bb := a.y.square
  let cc := bb.square
  let d := ((a.x.add bb).square.sub aa |>.sub cc).twice
  let e := aa.times3
  let f := e.square
  let x := f.sub d.twice
  let y := (e.mul (d.sub x)).sub cc.times8
  let z := (a.y.mul a.z).twice
  select (a.isInfinityBit ||| a.y.equalBit FE.zero) ⟨x, y, z⟩ infinity

/-- The a=0 doubling formula with L=3X²/2 and Z'=YZ. Infinity and y=0
    naturally have output z=0; their x/y are intentionally unspecified until
    normalization. No exceptional-case selection or secret branch is needed. -/
@[noinline] def double (a : Jacobian) : Jacobian :=
  let s := a.y.square
  let l := a.x.square.times3.half
  let t := a.x.mul s
  let x := l.square.subTwice t
  let y := (l.mul (x.sub t)).negAdd s.square
  let z := a.y.mul a.z
  ⟨x, y, z⟩

/-- Jacobian addition with all exceptional cases computed and scalar-selected.
    This baseline deliberately favors explicit correctness over operation count.
    Source: EFD add-1998-cmo-2, plus doubling/opposite/infinity resolution. -/
@[noinline] def add (a b : Jacobian) : Jacobian :=
  let z1z1 := a.z.square
  let z2z2 := b.z.square
  let u1 := a.x.mul z2z2
  let u2 := b.x.mul z1z1
  let s1 := (a.y.mul b.z).mul z2z2
  let s2 := (b.y.mul a.z).mul z1z1
  let h := u2.sub u1
  let r := s2.sub s1
  let hh := h.square
  let hhh := h.mul hh
  let v := u1.mul hh
  let x := r.square.subSubTwice hhh v
  let y := (r.mul (v.sub x)).sub (s1.mul hhh)
  let z := (a.z.mul b.z).mul h
  let exceptional := select (r.equalBit FE.zero) infinity a.double
  let result := select (h.equalBit FE.zero) ⟨x, y, z⟩ exceptional
  let result := select a.isInfinityBit result b
  select b.isInfinityBit result a

/-- Convert to affine coordinates; infinity stays the canonical infinity.
    Inversion has a fixed public exponent schedule, including for z = 0. -/
@[noinline] def normalize (a : Jacobian) : Jacobian :=
  let zi := a.z.inverse
  let zi2 := zi.square
  let x := a.x.mul zi2
  let y := (a.y.mul zi2).mul zi
  select a.isInfinityBit ⟨x, y, FE.one⟩ infinity

/-- Projective equality without inversion. Validated points are assumed. -/
@[noinline] def equalBit (a b : Jacobian) : UInt64 :=
  let z1z1 := a.z.square
  let z2z2 := b.z.square
  let xeq := (a.x.mul z2z2).equalBit (b.x.mul z1z1)
  let yeq := ((a.y.mul b.z).mul z2z2).equalBit ((b.y.mul a.z).mul z1z1)
  let ai := a.isInfinityBit
  let bi := b.isInfinityBit
  (ai &&& bi) ||| (((1 : UInt64) ^^^ (ai ||| bi)) &&& xeq &&& yeq)

/-- Curve equation in Jacobian coordinates, for internal validation tests. -/
@[noinline] def onCurveBit (a : Jacobian) : UInt64 :=
  let z2 := a.z.square
  let z6 := z2.square.mul z2
  let seven := FE.ofWords ⟨7, 0, 0, 0⟩
  a.isInfinityBit ||| a.y.square.equalBit ((a.x.square.mul a.x).add (seven.mul z6))

end Jacobian
end Secp256k1
