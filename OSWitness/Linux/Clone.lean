/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Rseq
/-!
# `clone` (arm64 nr 220) and `clone3` (nr 435): thread creation (C6, D1540 item 1)

kernel/fork.c:2771 (arm64 selects `CLONE_BACKWARDS`, arch/arm64/Kconfig:136):
`clone(flags, newsp, parent_tid, tls, child_tid)`; :2943 `clone3(cl_args, size)` reads
`struct clone_args` (include/uapi/linux/sched.h:92: flags @0, pidfd @8, child_tid @16,
parent_tid @24, ...). Both go to `kernel_clone`.

In the caller (the parent) a successful call returns the new task's id, which is no current
thread of the process. With `CLONE_THREAD` (0x10000) the new task is a thread of this process;
otherwise it is a new process: the thread list is kept and the child is recorded (unless
`CLONE_PARENT` makes it a sibling). The parent-side kernel writes are
`CLONE_PARENT_SETTID` (`put_user(nr, parent_tid)`, :2678) and `CLONE_PIDFD` (the pidfd number
to `pidfd`, which for `clone` is `parent_tid`, :2631), 4 bytes each; `CLONE_PIDFD` installs one
new descriptor. Mappings, regions, stored bytes and output are kept. An interrupted call restarts
(`-ERESTARTNOINTR`, kernel/fork.c `copy_process`). The child's own first return (X0 = 0) and its
`CLONE_CHILD_SETTID` write happen in the child's events, not in this row. Errors keep `K`, but the
pidfd word may already be written (:2276, before later failures).
In the standard deployment seccomp kills any clone (A-F12b); the row is the truthful kernel
behaviour (D1592).
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrClone : Nat := 220
def nrClone3 : Nat := 435

/-- copy_process / kernel_clone / clone3 argument checks (E2BIG: oversized clone_args). -/
def cloneErrnos : List Nat := [E2BIG, EAGAIN, EBADF, EBUSY, EEXIST, EFAULT, EINTR, EINVAL, EMFILE,
  ENFILE, ENOMEM, ENOSPC, EPERM, EUSERS]

/-- The parent side of a clone with flags `flags`, whose kernel writes may go only to `pw`. -/
def cloneEffect (i : CallInput LinuxK Nat) (flags : BitVec 64) (pw : List Buffer)
    (r : CallResult LinuxK) : Prop :=
  (∃ u', r = .restart .restartNoIntr [] u') ∨
  ∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧ e.mapEdits = [] ∧
    match e.ret with
    | .ok v => 0 < v.toNat ∧ v.toNat ∉ i.k.threads ∧ (∀ b ∈ e.writes, b ∈ pw) ∧
        ∃ th ch fds, e.k' = { i.k with threads := th, children := ch, fds := fds } ∧
          (flags.getLsbD 16 = true → th = v.toNat :: i.k.threads ∧ ch = i.k.children) ∧
          (flags.getLsbD 16 = false → th = i.k.threads ∧
            (ch = v.toNat :: i.k.children ∨ ch = i.k.children)) ∧
          (∀ fd, fds fd ≠ i.k.fds fd → flags.getLsbD 12 = true ∧ i.k.fds fd = none)
    | .err n => n ∈ cloneErrnos ∧ (∀ b ∈ e.writes, b ∈ pw) ∧ e.k' = i.k

def cloneRow : CallRow LinuxK Nat := fun i r => cloneEffect i (i.args 0) [⟨i.args 2, 4⟩] r

def clone3Row : CallRow LinuxK Nat := fun i r =>
  (∃ fl pf pt, readLE (space.content i.k i.user) (i.args 0) 8 = some fl ∧
    readLE (space.content i.k i.user) (i.args 0 + 8#64) 8 = some pf ∧
    readLE (space.content i.k i.user) (i.args 0 + 24#64) 8 = some pt ∧
    cloneEffect i (BitVec.ofNat 64 fl) [⟨BitVec.ofNat 64 pt, 4⟩, ⟨BitVec.ofNat 64 pf, 4⟩] r) ∨
  ∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧ e.writes = [] ∧ e.mapEdits = [] ∧ e.k' = i.k ∧
    ∃ n, e.ret = .err n ∧ n ∈ [E2BIG, EFAULT, EINVAL]

end OSWitness.Linux
end
