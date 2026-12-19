/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Mmap

@[expose] public section
namespace OSWitness.Standard
open OSWitness.Linux (pageSize)
set_option autoImplicit false

/-- A half-open byte range supplied by the caller for one address space. -/
structure DeclaredRange where
  lo : Nat
  hi : Nat

def DeclaredRange.Valid (r : DeclaredRange) : Prop :=
  r.lo < r.hi ∧ r.hi ≤ 2^64

/-- The end byte is excluded even at a page boundary. -/
def DeclaredPage (ranges : List DeclaredRange) (page : Nat) : Prop :=
  ∃ r ∈ ranges, r.lo / pageSize ≤ page ∧ page ≤ (r.hi - 1) / pageSize

end OSWitness.Standard
end
