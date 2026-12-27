/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.ExecMemory
public import OSWitness.Linux.Kill
/-!
# `execve`: the program is replaced by another one

`execve(path, argv, envp)` (221; fs/exec.c).

* Success ends the record (`Termination.replaced`) with the path, the arguments and the environment that the caller gives.
  The user and group ids are those of the kernel record at the call.
* After an error nothing has changed, except that `SIGIO` may be pending: Linux reads the first bytes of the file (:1603), and
  the program can have asked for notices about its directory (fs/read_write.c:536). Which errors there are is left open;
  `EAGAIN` is one, if an earlier `setuid` went over the limit of processes (:1791-1793). The call may also wait or restart.
* An error after Linux has given up the old program ends it by SIGSEGV (:1112, :1768-1769), or by a fatal signal that is
  already there, which is an external kill (`externalKill`).
* Before Linux gives up the old memory, it marks the robust futexes that the thread still holds, and sets the word
  `clear_child_tid` to 0 if somebody else uses this memory (:846, kernel/fork.c:1478-1508). `TerminalLaw` in the premise
  allows these words, as at the end of a thread.
* Success ends all threads, not only the caller. They run on until Linux stops them (:1115), so their last calls and
  writes belong to the old program. The record puts them before the call.

Not said: which file Linux finds under the path, whether the file is a script, and what the new program does or prints. If
the caller gives no arguments, Linux gives the new program one empty text.
Linux reads the texts during the call (:1803-1828). With several threads another one can change them meanwhile, so then
they are left open. Not covered: another process changes them meanwhile, through shared memory or a mapped file.
`execveat` (281) stands in `uncoveredCalls`.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrExecve : Nat := 221

/-- The texts `ts` stand in memory as `argv` and `envp` do: at `a` a list of pointers to them, which are not 0, and then 0.
Linux takes the address 0 for an empty list. -/
def TextsAt (M : Exec.Bytes) (a : VA) (ts : List (List (BitVec 8))) : Prop :=
  (a = 0#64 ∧ ts = []) ∨
    (a ≠ 0#64 ∧ ∃ ps : List (BitVec 64), ps.length = ts.length ∧ (∀ p ∈ ps, p ≠ 0#64) ∧ Exec.WordsAt M a (ps ++ [0#64]) ∧
      ∀ (j : Nat) (h : j < ps.length) (h' : j < ts.length), Exec.TextAt M ps[j] ts[j])

/-- What the caller asks for. If the record doesn't know the bytes, anything is possible. -/
def Asked (M : Exec.Bytes) (args : Fin 6 → BitVec 64) (path : List (BitVec 8)) (argv envp : List (List (BitVec 8))) : Prop :=
  (∀ t, Exec.TextAt M (args 0) t → path = t) ∧ (∀ ts, TextsAt M (args 1) ts → argv = ts) ∧
    ∀ ts, TextsAt M (args 2) ts → envp = ts

def execveRow : CallRow LinuxK Nat := CallRow.andThen (fun i r =>
  (∃ path argv envp, r = .terminal (.replaced path argv envp) ∧
    (i.k.threads = [i.tid] → Asked (space.content i.k i.user) i.args path argv envp)) ∨
  (∃ e u', r = .done e u' ∧ e.k' = i.k ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧ e.writes = [] ∧ ∃ n, e.ret = .err n) ∨
  (∃ key, r = .block key) ∨ (∃ kind u', r = .restart kind [] u') ∨ r = .terminal (.killed ⟨11⟩ true))
  -- `SIGIO`, if the program has asked for notices about the directory of the file
  (fun i k k' => ∃ k₁, SentThr k k₁ i.tid 29 ∧ SentProc k₁ k' 29)

end OSWitness.Linux
end
