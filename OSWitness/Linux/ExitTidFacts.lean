/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.ExitTid
/-!
# `set_robust_list`: non-vacuity (A-F11). No `K` admits success with a length other than 24.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem setRobustListRow_len (i : CallInput LinuxK Nat) (k' : LinuxK) (u' : UserSide)
    (bad : (i.args 1).toNat ≠ robustListHeadSize) :
    ¬ setRobustListRow i (plainDone (.ok 0#64) k' u') := by
  rintro ⟨u'', ⟨good, -⟩ | ⟨-, hr, -⟩⟩
  · exact bad good
  · cases hr

/-- Reviewer-3 B5-M5: the futex word of the first robust-list entry is declared at exit (the
kernel's `handle_futex_death(entry + futex_offset)`, kernel/futex/core.c:1193). -/
theorem exitWords_firstEntry (mem : VA → Option (BitVec 8)) (k : LinuxK) (tid : Nat) (h : VA)
    (nx off pend : Nat) (hh : k.robustList tid = some h) (r0 : readLE mem h 8 = some nx)
    (r8 : readLE mem (h + 8#64) 8 = some off) (r16 : readLE mem (h + 16#64) 8 = some pend)
    (ne : (BitVec.ofNat 64 nx &&& ~~~1#64) ≠ h) :
    (⟨(BitVec.ofNat 64 nx &&& ~~~1#64) + BitVec.ofNat 64 off, 4⟩ : Buffer) ∈ exitWords mem k tid := by
  unfold exitWords
  rw [hh]
  apply List.mem_append_right
  show _ ∈ robustWords mem h
  unfold robustWords
  rw [r0, r8, r16]
  apply List.mem_append_left
  apply List.mem_map_of_mem (f := fun e => (⟨e + BitVec.ofNat 64 off, 4⟩ : Buffer))
  show _ ∈ robustEntries mem h (2047 + 1) _
  unfold robustEntries
  rw [if_neg ne]
  cases hr : readLE mem (BitVec.ofNat 64 nx &&& ~~~1#64) 8 with
  | none => exact List.mem_singleton_self _
  | some _ => exact List.mem_cons_self

end OSWitness.Linux
end
