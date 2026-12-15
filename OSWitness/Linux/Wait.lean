/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Clone
/-!
# `wait4` (arm64 nr 260) and `waitid` (nr 95): waiting for children (B5, boss D1592 follow-up)

kernel/exit.c:1907 `wait4(upid, stat_addr, options, ru)` -> :1848 `kernel_wait4`: options other
than `WNOHANG|WUNTRACED|WCONTINUED|__WNOTHREAD|__WCLONE|__WALL` are EINVAL; `upid = INT_MIN` is
ESRCH; then `do_wait`, which starts from `notask_error = -ECHILD` (:1675). :1815 `waitid(which,
upid, infop, options, ru)` -> :1737 `kernel_waitid_prepare`: options outside
`WNOHANG|WNOWAIT|WEXITED|WSTOPPED|WCONTINUED|__W*`, none of `WEXITED|WSTOPPED|WCONTINUED`, or a bad
`which` are EINVAL; a bad pidfd is EBADF.

With no child (`LinuxK.children = []`) neither call succeeds nor waits: the result is an error,
ECHILD when the arguments pass their checks. With children the call may wait on the child-exit
queue (`signal->wait_chldexit`, not a user address: `waitChildKey`), be interrupted
(`-ERESTARTSYS`), return 0 (`WNOHANG` and nothing ready; `waitid` success), or return a child's id,
writing only the status word (`stat_addr`, 4 bytes), the `siginfo` (128 bytes) and the `rusage`
(144 bytes on arm64). Reaping removes children; no call adds one.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrWaitid : Nat := 95
def nrWait4 : Nat := 260

/-- The child-exit wait queue: all ones, which is no user address. -/
def waitChildKey : BitVec 64 := ~~~0#64

def waitErrnos : List Nat := [EBADF, ECHILD, EFAULT, EINVAL, ESRCH]

/-- `sizeof(struct rusage)` on arm64: two `timeval`s and 14 `long`s. -/
def rusageSize : Nat := 144
/-- `sizeof(siginfo_t)`. -/
def siginfoSize : Nat := 128

/-- The common shape; `outs` are the buffers the call may write. -/
def WaitShape (i : CallInput LinuxK Nat) (outs : List Buffer) (r : CallResult LinuxK) : Prop :=
  (i.k.children ≠ [] ∧ (r = .block waitChildKey ∨ r = .restart .restartSys)) ∨
  ∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧ e.mapEdits = [] ∧ (∀ b ∈ e.writes, b ∈ outs) ∧
    ∃ ch, e.k' = { i.k with children := ch } ∧ (∀ c ∈ ch, c ∈ i.k.children) ∧
    match e.ret with
    | .ok v => i.k.children ≠ [] ∧ (v = 0#64 ∨ v.toNat ∈ i.k.children)
    | .err n => n ∈ waitErrnos ∧ (n ≠ EFAULT → ch = i.k.children ∧ e.writes = [])

def optBuf (a : BitVec 64) (n : Nat) : List Buffer := if a = 0#64 then [] else [⟨a, n⟩]

def wait4Row : CallRow LinuxK Nat := fun i r =>
  WaitShape i (optBuf (i.args 1) 4 ++ optBuf (i.args 3) rusageSize) r

def waitidRow : CallRow LinuxK Nat := fun i r =>
  WaitShape i (optBuf (i.args 2) siginfoSize ++ optBuf (i.args 4) rusageSize) r

end OSWitness.Linux
end
