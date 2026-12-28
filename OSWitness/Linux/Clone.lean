/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Rseq
public import OSWitness.Linux.Calls.Sigaltstack
/-!
# `clone` (arm64 nr 220) and `clone3` (nr 435): thread creation (C6, D1540 item 1)

kernel/fork.c:2771 (arm64 selects `CLONE_BACKWARDS`, arch/arm64/Kconfig:136):
`clone(flags, newsp, parent_tid, tls, child_tid)`; :2943 `clone3(cl_args, size)` reads
`struct clone_args` (include/uapi/linux/sched.h:92: flags @0, pidfd @8, child_tid @16,
parent_tid @24, ...). Both go to `kernel_clone`.

In the caller (the parent) a successful call returns the new task's id, which is no current thread of the process.
With `CLONE_THREAD` (0x10000) the new task is a thread of this process; otherwise it is a new process: the thread
list is kept and the child is recorded, or not (with `CLONE_PARENT` it is a sibling; the row doesn't look at this
flag). In the parent Linux writes `CLONE_PARENT_SETTID` (`put_user(nr, parent_tid)`, :2678) and `CLONE_PIDFD` (the
number of the pidfd to `pidfd`, which for `clone` is `parent_tid`, :2631), 4 bytes each. The row allows these writes
without looking at the two flags. With `CLONE_PIDFD` Linux installs one new descriptor; the row allows any number in
free slots. Mappings, regions, stored bytes and output are kept. An interrupted call restarts (`-ERESTARTNOINTR`,
kernel/fork.c `copy_process`). With `CLONE_THREAD` the row also sets the new thread's state in `K`
(`cloneNewThread`: saved registers with X0 = 0, from which the thread first runs); its `CLONE_CHILD_SETTID` write
happens in the child's events, not in this row. Errors keep `K`, but these words may already be written (:2276,
before later failures). In the standard deployment seccomp kills any clone (A-F12b); the row is the truthful kernel
behaviour (D1592).

`vfork`, `posix_spawn` and `system` call it with `CLONE_VM` and `CLONE_VFORK` (measured on GB10, D4701). With these
two (and without `CLONE_THREAD`, `CLONE_FILES` or `CLONE_SIGHAND`) the call may change any memory that the caller
may write; the caller waits until the child has called `execve` or ended (kernel/fork.c:1478-1496, :2700). Not
covered: a child that changes the mappings or the program break, that makes a second child with `CLONE_PARENT`, or
that leaves a process behind that shares the memory. Not covered: `CLONE_VM` without `CLONE_THREAD` and without
`CLONE_VFORK`, or with `CLONE_FILES` or `CLONE_SIGHAND`.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrClone : Nat := 220
def nrClone3 : Nat := 435

/-- copy_process / kernel_clone / clone3 argument checks (E2BIG: oversized clone_args), and the
cgroup of `CLONE_INTO_CGROUP` (EACCES, ENODEV, ENOENT, EOPNOTSUPP: kernel/cgroup/cgroup.c). -/
def cloneErrnos : List Nat := [E2BIG, EACCES, EAGAIN, EBADF, EBUSY, EEXIST, EFAULT, EINTR, EINVAL, EMFILE,
  ENFILE, ENODEV, ENOENT, ENOMEM, EOPNOTSUPP, ENOSPC, EPERM, EUSERS]

/-- The new thread's saved registers (arch/arm64/kernel/process.c `copy_thread`): the caller's
registers at the call (PC already past the `SVC`) with X0 = 0, SP = the new stack when one is
given, and TPIDR_EL0 = `tls` under `CLONE_SETTLS` (0x80000). -/
def cloneChildRegs (r : UserRegs) (flags sp tls : BitVec 64) : UserRegs :=
  { r with gpr := fun j => if j.val = 0 then 0#64 else r.gpr j,
           sp := if sp = 0#64 then r.sp else sp,
           tlsRW := if flags.getLsbD 19 = true then tls else r.tlsRW }

/-- The new thread's alternate stack: `sas_ss_reset` whenever `CLONE_VFORK` is clear (`CLONE_VM` is not checked). -/
def cloneAltStack (k : LinuxK) (tid : Nat) (flags : BitVec 64) : AltStack :=
  if flags.getLsbD 14 = true then k.sig.altStack tid else ⟨0#64, 0, ssDisable⟩

/-- `K` after `CLONE_THREAD` creates thread `v` from thread `tid` (kernel/fork.c `copy_process`;
reviewer-3 B5-M2): `v` joins the thread list with saved registers `r`; no rseq area (`rseq_fork`
under `CLONE_VM`), no robust list, `clear_child_tid` = `ctid`, the PAC keys and tagged-address
control of `tid` (the thread struct is copied), the user and group ids of `tid`, no wait, an empty pending set, the blocked set of
`tid`, and the alternate stack reset unless `CLONE_VFORK` (0x4000). -/
def cloneNewThread (k : LinuxK) (tid v : Nat) (flags : BitVec 64) (r : UserRegs)
    (ctid : Option VA) : LinuxK :=
  { k with
    threads := v :: k.threads
    saved := fun t => if t = v then some r else k.saved t
    rseqReg := fun t => if t = v then none else k.rseqReg t
    clearChildTid := fun t => if t = v then ctid else k.clearChildTid t
    robustList := fun t => if t = v then none else k.robustList t
    pacKeys := fun t => if t = v then k.pacKeys tid else k.pacKeys t
    taggedAddrCtrl := fun t => if t = v then k.taggedAddrCtrl tid else k.taggedAddrCtrl t
    ids := fun t => if t = v then k.ids tid else k.ids t
    waiting := fun t => if t = v then none else k.waiting t
    sig := { k.sig with
      pending := fun t => if t = v then 0#64 else k.sig.pending t
      blocked := fun t => if t = v then k.sig.blocked tid else k.sig.blocked t
      altStack := fun t => if t = v then cloneAltStack k tid flags else k.sig.altStack t } }

/-- The parent side of a clone with flags `flags`, whose kernel writes go to `pw` (or writable memory under
`vfork`); `sp`, `tls` and `ctid` are the new stack, TLS and `child_tid` arguments. -/
def cloneEffect (i : CallInput LinuxK Nat) (flags : BitVec 64) (pw : List Buffer)
    (sp tls ctid : BitVec 64) (r : CallResult LinuxK) : Prop :=
  (∃ u', r = .restart .restartNoIntr [] u') ∨
  ∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧ e.mapEdits = [] ∧
    match e.ret with
    | .ok v => 0 < v.toNat ∧ v.toNat ∉ i.k.threads ∧
        -- or: the child has written it, while the caller waited (`vfork`, see the head of this file)
        (∀ b ∈ e.writes, b ∈ pw ∨ (flags.getLsbD 8 = true ∧ flags.getLsbD 14 = true ∧ flags.getLsbD 16 = false ∧
          flags.getLsbD 10 = false ∧ flags.getLsbD 11 = false ∧
          ∀ va, b.Contains va → space.Allows i.k va .write)) ∧
        ∃ fds, (∀ fd, fds fd ≠ i.k.fds fd → flags.getLsbD 12 = true ∧ i.k.fds fd = none) ∧
          (flags.getLsbD 16 = true → e.k' = { cloneNewThread i.k i.tid v.toNat flags
            (cloneChildRegs i.user.regs flags sp tls)
            (if flags.getLsbD 21 = true then some ctid else none) with fds := fds }) ∧
          (flags.getLsbD 16 = false → ∃ ch, e.k' = { i.k with children := ch, fds := fds } ∧
            (ch = v.toNat :: i.k.children ∨ ch = i.k.children))
    | .err n => n ∈ cloneErrnos ∧ (∀ b ∈ e.writes, b ∈ pw) ∧ e.k' = i.k

def cloneRow : CallRow LinuxK Nat := fun i r =>
  cloneEffect i (i.args 0) [⟨i.args 2, 4⟩] (i.args 1) (i.args 3) (i.args 4) r

def clone3Row : CallRow LinuxK Nat := fun i r =>
  (∃ fl pf ct pt st ss tl, readLE (space.content i.k i.user) (i.args 0) 8 = some fl ∧
    readLE (space.content i.k i.user) (i.args 0 + 8#64) 8 = some pf ∧
    readLE (space.content i.k i.user) (i.args 0 + 16#64) 8 = some ct ∧
    readLE (space.content i.k i.user) (i.args 0 + 24#64) 8 = some pt ∧
    readLE (space.content i.k i.user) (i.args 0 + 40#64) 8 = some st ∧
    readLE (space.content i.k i.user) (i.args 0 + 48#64) 8 = some ss ∧
    readLE (space.content i.k i.user) (i.args 0 + 56#64) 8 = some tl ∧
    cloneEffect i (BitVec.ofNat 64 fl) [⟨BitVec.ofNat 64 pt, 4⟩, ⟨BitVec.ofNat 64 pf, 4⟩]
      (if st = 0 then 0#64 else BitVec.ofNat 64 (st + ss)) (BitVec.ofNat 64 tl)
      (BitVec.ofNat 64 ct) r) ∨
  ∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧ e.writes = [] ∧ e.mapEdits = [] ∧ e.k' = i.k ∧
    ∃ n, e.ret = .err n ∧ n ∈ [E2BIG, EFAULT, EINVAL]

end OSWitness.Linux
end
