/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Resume
/-!
# What a seccomp filter decides

A small classic-BPF evaluator for seccomp filters (definitions only):
the decision a filter program takes on a syscall, so a launcher's filter is pinned by its words
rather than by a hand-chosen decision function.

* A program is a list of words, one per `struct sock_filter`, little-endian:
  `word = code | jt << 16 | jf << 24 | k << 32`.
* `loadAbs`: `struct seccomp_data` 32-bit loads: `nr` (offset 0), `arch` (4), each argument's low
  (16 + 8i) and high (20 + 8i) half. `instruction_pointer` (8, 12) is not an input of OSW's
  decision (`fa`), so a load of it fails (the program then kills).
* `run`: the instructions the seccomp verifier admits that the evaluator models: `LD|W|ABS`
  (0x20), `JEQ|K` (0x15), `JGT|K` (0x25), `JGE|K` (0x35), `JSET|K` (0x45), `RET|K` (0x06). Any
  other instruction, a jump past the end or fuel exhaustion kills (a loop-free program of length
  `n` needs at most `n` steps).
  Its result is the filter's answer, a 32-bit number.
* `answer`: several filters run on every call and the strictest answer wins (kernel `seccomp_run_filters`). The
  answers are compared as numbers, by their upper half. If two are equal there, the first one stays; the newest
  filter comes first. Without a filter the call is allowed.
* `retAction`: what the answer that won means. It is translated once, at the end, as in Linux.

Faithful only for programs without instruction-pointer loads, `JA`, `RET|A` or ALU/X
instructions: those evaluate to kill here, where the kernel may allow. `nr` is read
mod 2^32 as in `seccomp_data.nr`.

Not covered: a tracer. `SECCOMP_RET_TRACE` gives ENOSYS here, as in Linux when no tracer asked for these stops. Not
covered: `SECCOMP_RET_USER_NOTIF`, where another program chooses the result; it counts as killing the process here.
-/
@[expose] public section
set_option autoImplicit false

namespace OSWitness.Linux.Seccomp
open OSWitness.Contract

/-- `AUDIT_ARCH_AARCH64`. -/
def archAarch64 : Nat := 0xc00000b7

/-- The 32-bit `seccomp_data` word at byte offset `off`. -/
def loadAbs (arch nr : Nat) (args : Fin 6 → BitVec 64) (off : Nat) : Option Nat :=
  if off = 0 then some (nr % 2 ^ 32)
  else if off = 4 then some (arch % 2 ^ 32)
  else if h : 16 ≤ off ∧ off < 64 ∧ off % 4 = 0 then
    let a := (args ⟨(off - 16) / 8, by omega⟩).toNat
    some (if (off - 16) % 8 = 0 then a % 2 ^ 32 else a / 2 ^ 32)
  else none

/-- `SECCOMP_RET_KILL_PROCESS`. -/
def killWord : Nat := 0x80000000

/-- `SECCOMP_RET_ALLOW`. -/
def allowWord : Nat := 0x7fff0000

/-- The upper half of an answer, `SECCOMP_RET_ACTION_FULL`. -/
def actionOf (k : Nat) : Nat := k / 2 ^ 16 % 2 ^ 16

/-- What the answer `k` means. An errno above 4095 becomes 4095. `SECCOMP_RET_TRACE` without a tracer gives ENOSYS (38).
An answer that Linux doesn't know ends the process. -/
def retAction (k : Nat) : SeccompAction :=
  let a := actionOf k
  if a = 0x7fff then .allow
  else if a = 0x8000 then .killProcess
  else if a = 0 then .killThread
  else if a = 0x0003 then .trap
  else if a = 0x0005 then .errno (min (k % 2 ^ 16) 4095)
  else if a = 0x7ff0 then .errno 38
  else if a = 0x7ffc then .log
  else .killProcess

/-- Run `prog` from `pc` with accumulator `acc`, at most `fuel` steps. The result is the filter's answer. -/
def run (prog : List Nat) (arch nr : Nat) (args : Fin 6 → BitVec 64) :
    Nat → Nat → Nat → Nat
  | 0, _, _ => killWord
  | fuel + 1, pc, acc =>
    match prog[pc]? with
    | none => killWord
    | some w =>
      let code := w % 2 ^ 16
      let jt := w / 2 ^ 16 % 2 ^ 8
      let jf := w / 2 ^ 24 % 2 ^ 8
      let k := w / 2 ^ 32
      if code = 0x20 then
        match loadAbs arch nr args k with
        | some v => run prog arch nr args fuel (pc + 1) v
        | none => killWord
      else if code = 0x15 then
        if acc = k then run prog arch nr args fuel (pc + 1 + jt) acc
        else run prog arch nr args fuel (pc + 1 + jf) acc
      else if code = 0x25 then
        if acc > k then run prog arch nr args fuel (pc + 1 + jt) acc
        else run prog arch nr args fuel (pc + 1 + jf) acc
      else if code = 0x35 then
        if acc ≥ k then run prog arch nr args fuel (pc + 1 + jt) acc
        else run prog arch nr args fuel (pc + 1 + jf) acc
      else if code = 0x45 then
        if acc &&& k ≠ 0 then run prog arch nr args fuel (pc + 1 + jt) acc
        else run prog arch nr args fuel (pc + 1 + jf) acc
      else if code = 0x06 then k % 2 ^ 32
      else killWord

/-- The decision of one filter program. -/
def eval (prog : List Nat) (arch nr : Nat) (args : Fin 6 → BitVec 64) : SeccompAction :=
  retAction (run prog arch nr args prog.length 0 0)

/-- The place of an answer in the order of strictness, the strictest first. Linux compares the upper halves as numbers
with a sign (`ACTION_ONLY`), so 0x8000 comes first, then 0. -/
def order (k : Nat) : Nat := (actionOf k + 2 ^ 15) % 2 ^ 16

/-- The stricter of two answers. If they have the same place, the first one stays. -/
def stricter (a b : Nat) : Nat := if order b < order a then b else a

/-- The answer that wins: every filter runs, and the strictest answer stays. Without a filter it is `allowWord`. -/
def answer (fs : List (List Nat)) (nr : Nat) (args : Fin 6 → BitVec 64) : Nat :=
  fs.foldl (fun a f => stricter a (run f archAarch64 nr args f.length 0 0)) allowWord

/-- OSW's seccomp decision for an aarch64 process with filter list `fs`. -/
def seccompFa (fs : List (List Nat)) (nr : Nat) (args : Fin 6 → BitVec 64) : SeccompAction :=
  retAction (answer fs nr args)

/-- One filter alone decides by its own answer. -/
theorem seccompFa_one (f : List Nat) (nr : Nat) (args : Fin 6 → BitVec 64) :
    seccompFa [f] nr args = eval f archAarch64 nr args := by
  have last : order allowWord = 65535 := by decide
  have own : retAction allowWord = .allow := by simp [retAction, actionOf, allowWord]
  have small (k : Nat) : actionOf k < 65536 := Nat.mod_lt _ (by decide)
  simp only [seccompFa, answer, eval, List.foldl, stricter, last]
  generalize run f archAarch64 nr args f.length 0 0 = k
  split
  · rfl
  · rename_i h
    have allow : actionOf k = 0x7fff := by
      have := small k
      simp only [order] at h
      omega
    rw [own]
    simp [retAction, allow]

/-! The order and the meaning, tried on the cases in which a comparison of meanings would be wrong. -/

/-- `SECCOMP_RET_ERRNO` wins over an answer that Linux doesn't know, over USER_NOTIF and over TRACE. -/
theorem errno_wins : ∀ k ∈ [0x00060000, 0x7fc00000, 0x7ff00000], stricter k 0x00050001 = 0x00050001 ∧
    stricter 0x00050001 k = 0x00050001 := by decide

/-- Killing the process comes first, then killing the thread, TRAP, ERRNO, USER_NOTIF, TRACE, LOG and ALLOW. -/
theorem in_order : ([0x80000000, 0, 0x00030000, 0x00050000, 0x7fc00000, 0x7ff00000, 0x7ffc0000, 0x7fff0000].map order).Pairwise
    (· < ·) := by decide

/-- Of two errnos the first one stays, that is the one of the newest filter. -/
theorem first_errno_stays : stricter 0x00050001 0x00050002 = 0x00050001 := by decide

theorem errno_cut : retAction 0x0005ffff = .errno 4095 ∧ retAction 0x0005000d = .errno 13 := by
  simp [retAction, actionOf]

theorem trace_enosys : retAction 0x7ff00001 = .errno 38 := by simp [retAction, actionOf]

end OSWitness.Linux.Seccomp
