/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Futex
public import OSWitness.Linux.RseqRow
public import OSWitness.Linux.ExitTid
public import OSWitness.Linux.Exit
public import OSWitness.Linux.Wait
/-!
# B5 Lifecycle: positive (satisfiability) witnesses (boss family-freeze requirement)

Each row on the v1 startup path admits the kernel's real outcome:
- `futex(U, FUTEX_WAKE_PRIVATE, V)` with no waiter returns 0 (and exercises F7: op 129 is WAKE);
- `rseq(R, 32, 0, SIG)` on a thread without a registration returns 0 and registers `R`;
- `set_tid_address(T)` returns the caller's id and records `T`;
- `set_robust_list(H, 24)` returns 0 and records `H`;
- `exit_group(n)` ends the process with `n & 0xff`;
- `wait4` with no child fails with ECHILD.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- Arguments `a, b, c, d` (the rest 0). -/
def args4 (a b c d : BitVec 64) : Fin 6 → BitVec 64 := fun j =>
  if j = 0 then a else if j = 1 then b else if j = 2 then c else if j = 3 then d else 0#64

theorem args4_0 (a b c d : BitVec 64) : args4 a b c d 0 = a := rfl
theorem args4_1 (a b c d : BitVec 64) : args4 a b c d 1 = b := rfl
theorem args4_2 (a b c d : BitVec 64) : args4 a b c d 2 = c := rfl
theorem args4_3 (a b c d : BitVec 64) : args4 a b c d 3 = d := rfl

/-! B5 witness helpers and theorems live in `B5Witness` (boss: no shared public helper names). -/
namespace B5Witness

private def keepU (u : UserSide) (ret : Ret) : UserSide := ⟨ret.regs u.regs, u.map, u.mem⟩

private theorem keepU_framed {K : Type} (u : UserSide) (ret : Ret) (ws ms : List Buffer) (k' : K) :
    CallEffect.Framed ⟨ret, ws, ms, k'⟩ u (keepU u ret) := by
  refine ⟨rfl, fun va _ => Or.inl rfl, fun va _ => ?_⟩
  simp only [keepU]
  cases h : u.map va with
  | none => left; rfl
  | some m => right; right; exact ⟨m, m, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem futexCmd_wakePrivate (U V : BitVec 64) : futexCmd (args4 U 129#64 V 0#64) = 1 := by
  unfold futexCmd; rw [args4_1]; decide

theorem futex_wakePrivate_dispatched (U V : BitVec 64) : futexDispatched (args4 U 129#64 V 0#64) := by
  refine ⟨by rw [futexCmd_wakePrivate]; decide, fun h => ?_⟩
  unfold futexClockRt at h; rw [args4_1] at h; exact absurd h (by decide)

/-- `futex(U, FUTEX_WAKE_PRIVATE, V)` with nobody woken returns 0. -/
theorem futexRow_wakePrivate_admits (u : UserSide) (k : LinuxK) (tid : Nat) (U V : BitVec 64) :
    ∃ e u', futexRow ⟨args4 U 129#64 V 0#64, u, k, tid⟩ (.done e u') ∧ e.ret = .ok 0#64 := by
  refine ⟨⟨.ok 0#64, [], [], { k with waiting := k.waiting }⟩, keepU u (.ok 0#64), ?_, rfl⟩
  unfold futexRow
  dsimp only
  rw [if_neg (fun h => h (futex_wakePrivate_dispatched U V)), futexCmd_wakePrivate,
    if_neg (by decide), if_pos (Or.inl rfl)]
  exact ⟨_, _, rfl, rfl, rfl, keepU_framed u _ _ _ _, ⟨_, rfl, fun t h => absurd rfl h⟩,
    Or.inl ⟨0#64, rfl, Nat.zero_le _⟩⟩

open Classical in
private def regK (k : LinuxK) (tid : Nat) (R : VA) (SIG : BitVec 64) : LinuxK :=
  { k with rseqReg := fun t => if t = tid then some (R, 32, SIG.setWidth 32) else k.rseqReg t }

/-- `rseq(R, 32, 0, SIG)` on a thread without a registration returns 0 and registers `R`. -/
theorem rseqRow_register_admits (u : UserSide) (k : LinuxK) (tid : Nat) (R SIG : BitVec 64)
    (hnone : k.rseqReg tid = none) :
    ∃ e u', rseqRow ⟨args4 R 32#64 0#64 SIG, u, k, tid⟩ (.done e u') ∧ e.ret = .ok 0#64 := by
  have h32 : (32#64).toNat % 2 ^ 32 = 32 := by decide
  have hu : (0#64).getLsbD 0 = false := by decide
  refine ⟨⟨.ok 0#64, [⟨R, 32⟩], [], regK k tid R SIG⟩, keepU u (.ok 0#64), ?_, rfl⟩
  unfold rseqRow
  dsimp only
  simp only [args4_0, args4_1, args4_2, args4_3, h32, hu]
  refine ⟨_, _, rfl, keepU_framed u _ _ _ _, rfl, fun b hb => by simpa using hb, rfl, _, rfl,
    fun t ht => by simp [ht], fun h => absurd h (by decide), fun _ => ⟨hnone, by simp⟩⟩

/-- `set_tid_address(T)` returns the caller's id. -/
theorem setTidAddressRow_admits (u : UserSide) (k : LinuxK) (tid : Nat) (T : BitVec 64) :
    ∃ r, setTidAddressRow ⟨args4 T 0#64 0#64 0#64, u, k, tid⟩ r :=
  ⟨_, keepU u (.ok (BitVec.ofNat 64 tid)), rfl, keepU_framed u _ _ _ _⟩

/-- `set_robust_list(H, 24)` returns 0. -/
theorem setRobustListRow_admits (u : UserSide) (k : LinuxK) (tid : Nat) (H : BitVec 64) :
    ∃ r, setRobustListRow ⟨args4 H 24#64 0#64 0#64, u, k, tid⟩ r :=
  ⟨_, keepU u (.ok 0#64), Or.inl ⟨show (24#64).toNat = 24 by decide, rfl, keepU_framed u _ _ _ _⟩⟩

/-- `exit_group(n)` ends the process with `n & 0xff`. -/
theorem exitGroupRow_admits (i : CallInput LinuxK Nat) :
    exitGroupRow i (.terminal (.exited (exitStatus i.args))) := rfl

/-- `wait4(-1, S, 0, 0)` with no child fails with ECHILD. -/
theorem wait4Row_noChild_admits (u : UserSide) (k : LinuxK) (tid : Nat) (S : BitVec 64)
    (_hnone : k.children = []) :
    ∃ e u', wait4Row ⟨args4 (~~~0#64) S 0#64 0#64, u, k, tid⟩ (.done e u') ∧
      e.ret = .err ECHILD :=
  ⟨⟨.err ECHILD, [], [], { k with children := k.children }⟩, keepU u (.err ECHILD), Or.inr ⟨_, _, rfl,
    keepU_framed u _ _ _ _, rfl, fun _ h => absurd h (List.not_mem_nil), _, rfl, fun _ h => h,
    by decide, fun _ => ⟨rfl, fun _ h => h⟩⟩, rfl⟩

end B5Witness
end OSWitness.Linux
end
