/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Clone
public import OSWitness.Linux.Calls.Query
/-!
# `wait4` (arm64 nr 260) and `waitid` (nr 95): waiting for children (B5, boss D1592 follow-up)

kernel/exit.c:1907 `wait4(upid, stat_addr, options, ru)` -> :1848 `kernel_wait4`: options other
than `WNOHANG|WUNTRACED|WCONTINUED|__WNOTHREAD|__WCLONE|__WALL` are EINVAL; `upid = INT_MIN` is
ESRCH; then `do_wait`, which starts from `notask_error = -ECHILD` (:1675). :1815 `waitid(which,
upid, infop, options, ru)` -> :1737 `kernel_waitid_prepare`: options outside
`WNOHANG|WNOWAIT|WEXITED|WSTOPPED|WCONTINUED|__W*`, none of `WEXITED|WSTOPPED|WCONTINUED`, or a bad
`which` are EINVAL; a bad pidfd is EBADF.

With no child (`LinuxK.children = []`) neither call succeeds nor waits: the result is an error in `waitErrnos` (on
Linux, ECHILD when the arguments pass their checks). With children the call may wait on the child-exit queue
(`signal->wait_chldexit`, not a user address: `waitChildKey`), be interrupted (`-ERESTARTSYS`), return 0 (`WNOHANG`
and nothing ready; `waitid` success), or return a child's id (both rows allow either), writing only the status word
(`stat_addr`, 4 bytes), the `siginfo` (128 bytes) and the `rusage` (144 bytes on arm64). A call may remove children,
and no call adds a new id; the row doesn't say which ones go. The launch record has no children. A child that the
process made before `exec` (a shell doing `job & exec prog`) is still its child afterwards, and `wait4` returns it;
so is a child made by a child with `CLONE_PARENT`, or an orphan it adopts as subreaper or as the first process of a
PID namespace (kernel/exit.c:668). The rows leave these out.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrWaitid : Nat := 95
def nrWait4 : Nat := 260

/-- The child-exit wait queue: all ones, which is no user address. -/
def waitChildKey : BitVec 64 := ~~~0#64

/-- The errors of `wait4` and `waitid`; on Linux `EAGAIN` is only from `waitid` on a nonblocking pidfd
(kernel/exit.c:1808), though both rows use `waitErrnos`. -/
def waitErrnos : List Nat := [EAGAIN, EBADF, ECHILD, EFAULT, EINVAL, ESRCH]

/-- `sizeof(siginfo_t)`. -/
def siginfoSize : Nat := 128

/-- The common shape; `outs` are the buffers the call may write, `errOuts` those it may write when
it fails or restarts (waitid's `infop`: exit.c:1829-1840 writes the siginfo after a negative
`kernel_waitid`, EFAULT aside; reviewer-3 B5-H1, measured on GB10). -/
def WaitShape (i : CallInput LinuxK Nat) (outs errOuts : List Buffer) (r : CallResult LinuxK) :
    Prop :=
  (i.k.children ≠ [] ∧ (r = .block waitChildKey ∨
    ∃ ws u', r = .restart .restartSys ws u' ∧ ∀ b ∈ ws, b ∈ errOuts)) ∨
  ∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧ e.mapEdits = [] ∧ (∀ b ∈ e.writes, b ∈ outs) ∧
    ∃ ch, e.k' = { i.k with children := ch } ∧ (∀ c ∈ ch, c ∈ i.k.children) ∧
    match e.ret with
    | .ok v => i.k.children ≠ [] ∧ (v = 0#64 ∨ v.toNat ∈ i.k.children)
    | .err n => n ∈ waitErrnos ∧ (n ≠ EFAULT → ch = i.k.children ∧ ∀ b ∈ e.writes, b ∈ errOuts)

def optBuf (a : BitVec 64) (n : Nat) : List Buffer := if a = 0#64 then [] else [⟨a, n⟩]

def wait4Row : CallRow LinuxK Nat := fun i r =>
  WaitShape i (optBuf (i.args 1) 4 ++ optBuf (i.args 3) rusageSize) [] r

def waitidRow : CallRow LinuxK Nat := fun i r =>
  WaitShape i (optBuf (i.args 2) siginfoSize ++ optBuf (i.args 4) rusageSize)
    (optBuf (i.args 2) siginfoSize) r

end OSWitness.Linux
end
