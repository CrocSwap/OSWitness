/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Rseq
/-!
# `set_tid_address` (arm64 nr 96) and `set_robust_list` (nr 99): the addresses of the exit-time
kernel writes (ledger F8)

kernel/fork.c:1788 `set_tid_address(tidptr)` records `clear_child_tid` and returns the caller's
thread id. kernel/futex/syscalls.c:28 `set_robust_list(head, len)` records the robust-list head;
a length other than `sizeof(struct robust_list_head)` (24 on arm64) is EINVAL. Neither writes user
memory. At thread exit the kernel writes 0 to `clear_child_tid` and futex-wakes it when other users
of the mm remain, and walks the robust list (kernel/fork.c `mm_release`, kernel/futex/core.c
`exit_robust_list`): these words are futex synchronization words.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrSetTidAddress : Nat := 96
def nrSetRobustList : Nat := 99

/-- `sizeof(struct robust_list_head)` on arm64 (include/uapi/linux/futex.h: list, futex_offset,
list_op_pending: 3 x 8 bytes). -/
def robustListHeadSize : Nat := 24

def setTidAddressRow : CallRow LinuxK Nat := fun i r =>
  ∃ u', r = plainDone (.ok (BitVec.ofNat 64 i.tid))
      { i.k with clearChildTid := fun t => if t = i.tid then some (i.args 0) else i.k.clearChildTid t } u' ∧
    (CallEffect.Framed ⟨.ok (BitVec.ofNat 64 i.tid), [], [], i.k, none⟩ i.user u')

def setRobustListRow : CallRow LinuxK Nat := fun i r =>
  ∃ u', (((i.args 1).toNat = robustListHeadSize ∧
      r = plainDone (.ok 0#64)
        { i.k with robustList := fun t => if t = i.tid then some (i.args 0) else i.k.robustList t } u' ∧
      CallEffect.Framed ⟨.ok 0#64, [], [], i.k, none⟩ i.user u') ∨
    ((i.args 1).toNat ≠ robustListHeadSize ∧ r = plainDone (.err EINVAL) i.k u' ∧
      CallEffect.Framed ⟨.err EINVAL, [], [], i.k, none⟩ i.user u'))

/-- `ROBUST_LIST_LIMIT` (include/uapi/linux/futex.h:178). -/
def robustListLimit : Nat := 2048

/-- The robust-list entries `exit_robust_list` visits from `e` (kernel/futex/core.c:1183-1206): it
stops at the head, after `n` entries, or after an entry whose `next` it cannot read (that entry is
still handled). `fetch_robust_entry` clears bit 0 (the PI flag). -/
def robustEntries (mem : VA → Option (BitVec 8)) (head : VA) : Nat → VA → List VA
  | 0, _ => []
  | n + 1, e =>
    if e = head then [] else
      match readLE mem e 8 with
      | some nx => e :: robustEntries mem head n (BitVec.ofNat 64 nx &&& ~~~1#64)
      | none => [e]

/-- The futex words `exit_robust_list` may write for the list at `head` (kernel/futex/core.c:1154):
each entry's word at `entry + futex_offset` and the pending entry's (`handle_futex_death`, a cmpxchg
at :1098), 4 bytes each. Nothing when the head cannot be read (:1167-1180). A superset: the walk's
early returns are not modelled. Reviewer-3 B5-M5. -/
def robustWords (mem : VA → Option (BitVec 8)) (head : VA) : List Buffer :=
  match readLE mem head 8, readLE mem (head + 8#64) 8, readLE mem (head + 16#64) 8 with
  | some nx, some off, some pend =>
    (robustEntries mem head robustListLimit (BitVec.ofNat 64 nx &&& ~~~1#64)).map
        (fun e => ⟨e + BitVec.ofNat 64 off, 4⟩) ++
      (if (BitVec.ofNat 64 pend &&& ~~~1#64) = 0#64 then []
       else [⟨(BitVec.ofNat 64 pend &&& ~~~1#64) + BitVec.ofNat 64 off, 4⟩])
  | _, _, _ => []

/-- The words the kernel may write when thread `tid` exits (F8), as futex sync words: the 4-byte
`clear_child_tid`, the robust-list head, and the list's futex words read through `mem` (the
address-space content). -/
def exitWords (mem : VA → Option (BitVec 8)) (k : LinuxK) (tid : Nat) : List Buffer :=
  ((k.clearChildTid tid).toList.map fun a => ⟨a, 4⟩) ++
    ((k.robustList tid).toList.map fun a => ⟨a, robustListHeadSize⟩) ++
    ((k.robustList tid).map (robustWords mem)).getD []

end OSWitness.Linux
end
