/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Mmap
/-!
# `brk(addr)` (arm64 nr 214)

mm/mmap.c:116. The call never returns an errno except EINTR (killable mmap lock, :126-127). On success it returns
`addr` itself and sets the break to it (:157, :173, :198, :208); on refusal (below the start of the heap,
above `RLIMIT_DATA`, or on a collision with another mapping) it returns the old break and changes nothing (:210-211).
The rule doesn't look at `RLIMIT_DATA`; it always allows the refusal.
`brk(0)` is the usual query. Growing records the pages from the old to the new page-rounded break as private
anonymous read-write memory (arm64 `VM_DATA_DEFAULT_FLAGS`, arch/arm64/include/asm/page.h:49; no exec without
READ_IMPLIES_EXEC) over a range the record did not hold; they read as zero. Shrinking removes the pages above the
new page-rounded break.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrBrk : Nat := 214

/-- Permissions of heap pages: read and write, no exec. -/
def dataPerms : Perms := ⟨true, true, false⟩

/-- The pages between the old and the new page-rounded break. -/
def brkRange (old new : Nat) : Buffer :=
  if pageRound old ≤ pageRound new then ⟨BitVec.ofNat 64 (pageRound old), pageRound new - pageRound old⟩
  else ⟨BitVec.ofNat 64 (pageRound new), pageRound old - pageRound new⟩

def brkRow : CallRow LinuxK Nat := fun i r =>
  let req := (i.args 0).toNat
  let rng := brkRange i.k.brk req
  ∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧ e.writes = e.mapEdits ∧
    match e.ret with
    | .ok v =>
        (v = BitVec.ofNat 64 i.k.brk ∧ e.mapEdits = [] ∧ e.k' = i.k) ∨
        (v = i.args 0 ∧ i.k.startBrk ≤ req ∧ e.mapEdits = [rng] ∧
          ∃ rg st, e.k' = { i.k with regions := rg, stored := st, brk := req } ∧
            ∀ va, (¬ rng.ContainsT va → rg va = i.k.regions va ∧ st va = i.k.stored va) ∧
              (rng.ContainsT va → pageRound i.k.brk ≤ pageRound req →
                i.k.regions va = none ∧ rg va = some ⟨dataPerms, .anon⟩ ∧
                space.content e.k' u' va = some 0#8) ∧
              (rng.ContainsT va → pageRound req < pageRound i.k.brk →
                rg va = none ∧ st va = none ∧ u'.map va = none))
    | .err errno => errno = EINTR ∧ e.mapEdits = [] ∧ e.k' = i.k

end OSWitness.Linux
end
