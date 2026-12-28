/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Mmap
/-!
# `munmap(addr, len)` (arm64 nr 215)

mm/mmap.c:1075 -> mm/vma.c:3259 `__vm_munmap` -> :1611 `do_vmi_munmap`. Success requires page-aligned `addr`,
nonzero `len` and no `specialSplitAt` at either end; errors may be any listed errno. On success (0) every page of
`[addr, addr + pageRound len)` leaves the record, its stored bytes and `userMap`; a range holding no mapping may
also succeed (:1630). Stack growth pages (`stackReserve`) keep `regions` and `stored`, though `userMap` there is
unconstrained. Nothing outside the range changes. Errors change nothing.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrMunmap : Nat := 215

/-- EINVAL (alignment, zero or overflowing length), ENOMEM (VMA split over the map count
limit), EINTR (killable mmap lock, mm/vma.c:3267), EPERM (a sealed page, mm/vma.c:1424). -/
def munmapErrnos : List Nat := [EINTR, EINVAL, ENOMEM, EPERM]

def munmapRow : CallRow LinuxK Nat := fun i r =>
  let addr := i.args 0
  let len := (i.args 1).toNat
  let rng : Buffer := ⟨addr, pageRound len⟩
  ∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧ e.writes = [] ∧
    match e.ret with
    | .ok v => v = 0#64 ∧ addr.toNat % pageSize = 0 ∧ 0 < len ∧ e.mapEdits = [rng] ∧
        ¬ specialSplitAt i.k addr ∧ ¬ specialSplitAt i.k (addr + BitVec.ofNat 64 (pageRound len)) ∧
        ∃ rg st, e.k' = { i.k with regions := rg, stored := st } ∧
          ∀ va, (rng.ContainsT va → ¬ i.k.stackReserve va →
              rg va = none ∧ st va = none ∧ u'.map va = none) ∧
            (rng.ContainsT va → i.k.stackReserve va →
              rg va = i.k.regions va ∧ st va = i.k.stored va) ∧
            (¬ rng.ContainsT va → rg va = i.k.regions va ∧ st va = i.k.stored va)
    | .err errno => errno ∈ munmapErrnos ∧ e.mapEdits = [] ∧ e.k' = i.k

end OSWitness.Linux
end
