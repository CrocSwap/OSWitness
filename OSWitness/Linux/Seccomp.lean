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
* `retAction`: `SECCOMP_RET_ACTION_FULL` (`k & 0xffff0000`) to OSW's `SeccompAction`.
* `seccompFa`: several filters run on every call and the most restrictive action wins (kernel
  `seccomp_run_filters`); no filter allows. On equal rank the earlier list element wins (the
  kernel keeps the first evaluated, newest first); this matters only for `errno` data and not
  while `SealedK` pins one filter.

Faithful only for programs without instruction-pointer loads, `JA`, `RET|A` or ALU/X
instructions: those evaluate to kill here, where the kernel may allow. `nr` is read
mod 2^32 as in `seccomp_data.nr`.

Not covered: `SECCOMP_RET_TRACE` and `SECCOMP_RET_USER_NOTIF`, which count as killing the process here; an errno
above 4095, which Linux cuts to 4095; and an answer that Linux doesn't know. Such an answer ends the process, but
beside another filter's answer it has the place of its number, so for example `ERRNO` (5) wins over 6. Here it always
wins. The same holds for `SECCOMP_RET_USER_NOTIF` and `SECCOMP_RET_TRACE`: beside a stricter answer, such as `ERRNO`,
Linux takes the stricter one. This needs two filters or more.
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

/-- `SECCOMP_RET_ACTION_FULL` of a return value. -/
def retAction (k : Nat) : SeccompAction :=
  let a := k / 2 ^ 16
  if a = 0x7fff then .allow
  else if a = 0x8000 then .killProcess
  else if a = 0 then .killThread
  else if a = 0x0003 then .trap
  else if a = 0x0005 then .errno (k % 2 ^ 16)
  else if a = 0x7ffc then .log
  else .killProcess

/-- Run `prog` from `pc` with accumulator `acc`, at most `fuel` steps. -/
def run (prog : List Nat) (arch nr : Nat) (args : Fin 6 → BitVec 64) :
    Nat → Nat → Nat → SeccompAction
  | 0, _, _ => .killProcess
  | fuel + 1, pc, acc =>
    match prog[pc]? with
    | none => .killProcess
    | some w =>
      let code := w % 2 ^ 16
      let jt := w / 2 ^ 16 % 2 ^ 8
      let jf := w / 2 ^ 24 % 2 ^ 8
      let k := w / 2 ^ 32
      if code = 0x20 then
        match loadAbs arch nr args k with
        | some v => run prog arch nr args fuel (pc + 1) v
        | none => .killProcess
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
      else if code = 0x06 then retAction k
      else .killProcess

/-- The decision of one filter program. -/
def eval (prog : List Nat) (arch nr : Nat) (args : Fin 6 → BitVec 64) : SeccompAction :=
  run prog arch nr args prog.length 0 0

/-- Precedence of an action (kernel `seccomp_run_filters`: the lowest wins). -/
def rank : SeccompAction → Nat
  | .killProcess => 0
  | .killThread => 1
  | .killBySignal _ => 0
  | .trap => 2
  | .errno _ => 3
  | .log => 5
  | .allow => 6

/-- The more restrictive of two actions. -/
def worse (a b : SeccompAction) : SeccompAction := if rank b < rank a then b else a

/-- OSW's seccomp decision for an aarch64 process with filter list `fs`: every filter runs, the
most restrictive action wins; with no filter, allow. -/
def seccompFa (fs : List (List Nat)) (nr : Nat) (args : Fin 6 → BitVec 64) : SeccompAction :=
  fs.foldl (fun a f => worse a (eval f archAarch64 nr args)) .allow

end OSWitness.Linux.Seccomp
