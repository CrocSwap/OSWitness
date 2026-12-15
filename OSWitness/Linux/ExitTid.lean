/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.State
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
    (CallEffect.Framed ⟨.ok (BitVec.ofNat 64 i.tid), [], [], i.k⟩ i.user u')

def setRobustListRow : CallRow LinuxK Nat := fun i r =>
  ∃ u', (((i.args 1).toNat = robustListHeadSize ∧
      r = plainDone (.ok 0#64)
        { i.k with robustList := fun t => if t = i.tid then some (i.args 0) else i.k.robustList t } u' ∧
      CallEffect.Framed ⟨.ok 0#64, [], [], i.k⟩ i.user u') ∨
    ((i.args 1).toNat ≠ robustListHeadSize ∧ r = plainDone (.err EINVAL) i.k u' ∧
      CallEffect.Framed ⟨.err EINVAL, [], [], i.k⟩ i.user u'))

/-- The words the kernel writes when thread `tid` exits (F8): `clear_child_tid` and the robust-list
head's pending and listed entries start at the recorded head (4-byte futex words). -/
def exitWords (k : LinuxK) (tid : Nat) : List Buffer :=
  ((k.clearChildTid tid).toList.map fun a => ⟨a, 4⟩) ++
    ((k.robustList tid).toList.map fun a => ⟨a, robustListHeadSize⟩)

end OSWitness.Linux
end
