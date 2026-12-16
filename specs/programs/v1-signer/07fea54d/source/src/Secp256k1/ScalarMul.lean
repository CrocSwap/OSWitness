import Secp256k1.Group

namespace Secp256k1

/-- The index is public. Secret scalar bits are returned as mask bits. -/
@[inline] def Words.bit (a : Words) (index : UInt64) : UInt64 :=
  let word := if index < 64 then a.w0 else if index < 128 then a.w1
    else if index < 192 then a.w2 else a.w3
  (word >>> (index &&& (63 : UInt64))) &&& (1 : UInt64)

namespace Jacobian

/-- Baseline fixed 256-step double-and-add-always. The only branch depends on a
    public counter. Termination's Nat measure is erased from native execution. -/
private def mulLoop (count : UInt64) (scalar : Words) (point acc : Jacobian) : Jacobian :=
  if h : count = 0 then acc else
    let index := count - 1
    let doubled := acc.double
    let added := doubled.add point
    mulLoop index scalar point (select (scalar.bit index) doubled added)
termination_by count.toNat
decreasing_by
  have hn : count.toNat ≠ 0 := by
    intro hz
    exact h (UInt64.toNat_inj.mp hz)
  have hle : (1 : UInt64) ≤ count := Nat.one_le_iff_ne_zero.mpr hn
  rw [UInt64.toNat_sub_of_le _ _ hle]
  exact Nat.sub_lt (Nat.pos_of_ne_zero hn) (by decide)

@[noinline] def multiplyBaseline (point : Jacobian) (scalar : Scalar) : Jacobian :=
  mulLoop 256 scalar.toWords point infinity

@[noinline] def multiplyGeneratorBaseline (scalar : Scalar) : Jacobian :=
  generator.multiplyBaseline scalar

end Jacobian
end Secp256k1
