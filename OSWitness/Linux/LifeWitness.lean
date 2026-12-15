/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Futex
public import OSWitness.Linux.RseqRow
public import OSWitness.Linux.ExitTid
public import OSWitness.Linux.Exit
public import OSWitness.Linux.Wait
public import OSWitness.Linux.Kill
/-!
# B5 Lifecycle: positive (satisfiability) witnesses (boss family-freeze requirement)

Each row on the v1 startup path admits the kernel's real outcome:
- `futex(U, FUTEX_WAKE_PRIVATE, V)` with no waiter returns 0 (and exercises F7: op 129 is WAKE);
- `rseq(R, 32, 0, SIG)` on a thread without a registration returns 0 and registers `R`;
- `set_tid_address(T)` returns the caller's id and records `T`;
- `set_robust_list(H, 24)` returns 0 and records `H`;
- `exit_group(n)` ends the process with `n & 0xff`;
- `wait4` with no child fails with ECHILD.

Reviewer-3 B5 (H1-H3, M3) adds:
- `waitid` with no child fails with ECHILD and writes the siginfo (H1);
- `futex(U, FUTEX_WAIT_PRIVATE, V)` blocks when the word's content equals `V`, resident or not (H2a);
- `clone3` with the signer's startup flags 0x3d0f00 succeeds, its arguments read from the content
  (H3a), and creates the thread (M2);
- `tgkill(pid, tid, SIGABRT)` (the signer's abort path) and `kill(pid, sig)` on the own process queue
  the signal;
- `rseq` unregister returns 0 and clears the registration.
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
    CallEffect.Framed ⟨ret, ws, ms, k', none⟩ u (keepU u ret) := by
  refine ⟨rfl, rfl, fun va _ => Or.inl rfl, fun va _ => ?_⟩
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
  refine ⟨⟨.ok 0#64, [], [], { k with waiting := k.waiting }, none⟩, keepU u (.ok 0#64), ?_, rfl⟩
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
  refine ⟨⟨.ok 0#64, [⟨R, 32⟩], [], regK k tid R SIG, none⟩, keepU u (.ok 0#64), ?_, rfl⟩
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
  ⟨⟨.err ECHILD, [], [], { k with children := k.children }, none⟩, keepU u (.err ECHILD), Or.inr ⟨_, _, rfl,
    keepU_framed u _ _ _ _, rfl, fun _ h => absurd h (List.not_mem_nil), _, rfl, fun _ h => h,
    by decide, fun _ => ⟨rfl, fun _ h => h⟩⟩, rfl⟩

/-- `waitid(P_ALL, 0, S, WEXITED, 0)` with no child fails with ECHILD and writes the siginfo
(reviewer-3 B5-H1; exit.c:1829-1840, measured on GB10). -/
theorem waitidRow_noChild_infop_admits (u : UserSide) (k : LinuxK) (tid : Nat) (S : BitVec 64)
    (hS : S ≠ 0#64) :
    ∃ e u', waitidRow ⟨args4 0#64 0#64 S 4#64, u, k, tid⟩ (.done e u') ∧ e.ret = .err ECHILD ∧
      e.writes = [⟨S, siginfoSize⟩] := by
  have hb : optBuf S siginfoSize = [⟨S, siginfoSize⟩] := by simp [optBuf, hS]
  refine ⟨⟨.err ECHILD, [⟨S, siginfoSize⟩], [], { k with children := k.children }, none⟩,
    keepU u (.err ECHILD), Or.inr ⟨_, _, rfl, keepU_framed u _ _ _ _, rfl, fun b h => ?_, _, rfl,
    fun _ h => h, by decide, fun _ => ⟨rfl, fun b h => ?_⟩⟩, rfl, rfl⟩
  · show b ∈ optBuf S siginfoSize ++ _
    rw [hb]; exact List.mem_append_left _ h
  · show b ∈ optBuf S siginfoSize
    rw [hb]; exact h

theorem futexCmd_waitPrivate (U V : BitVec 64) : futexCmd (args4 U 128#64 V 0#64) = 0 := by
  unfold futexCmd; rw [args4_1]; decide

/-- `futex(U, FUTEX_WAIT_PRIVATE, V)` blocks on `U` when the word's content (resident or not) equals
`V` (reviewer-3 B5-H2a). -/
theorem futexRow_waitPrivate_block_admits (u : UserSide) (k : LinuxK) (tid : Nat) (U V : BitVec 64)
    (hw : readLE (space.content k u) U 4 = some (V.toNat % 2 ^ 32)) :
    futexRow ⟨args4 U 128#64 V 0#64, u, k, tid⟩ (.block U) := by
  have hd : futexDispatched (args4 U 128#64 V 0#64) := by
    refine ⟨by rw [futexCmd_waitPrivate]; decide, fun h => ?_⟩
    unfold futexClockRt at h; rw [args4_1] at h; exact absurd h (by decide)
  unfold futexRow
  dsimp only
  rw [if_neg (fun h => h hd), futexCmd_waitPrivate, if_pos (Or.inl rfl)]
  exact Or.inl ⟨rfl, hw⟩

/-- The signer's startup `clone3` flags (census): VM, FS, FILES, SIGHAND, THREAD, SYSVSEM, SETTLS,
PARENT_SETTID, CHILD_CLEARTID. -/
def signerCloneFlags : BitVec 64 := BitVec.ofNat 64 0x3d0f00

open Classical in
/-- `clone3(A, 88)` with the signer's flags returns a fresh id `v` and creates thread `v`, the
`clone_args` read from the content (reviewer-3 B5-H3a, M3; M2's new-thread state). -/
theorem clone3Row_signer_admits (u : UserSide) (k : LinuxK) (tid : Nat) (A : VA)
    (pf ct pt st ss tl : Nat) (v : BitVec 64)
    (h0 : readLE (space.content k u) A 8 = some 0x3d0f00)
    (h8 : readLE (space.content k u) (A + 8#64) 8 = some pf)
    (h16 : readLE (space.content k u) (A + 16#64) 8 = some ct)
    (h24 : readLE (space.content k u) (A + 24#64) 8 = some pt)
    (h40 : readLE (space.content k u) (A + 40#64) 8 = some st)
    (h48 : readLE (space.content k u) (A + 48#64) 8 = some ss)
    (h56 : readLE (space.content k u) (A + 56#64) 8 = some tl)
    (hv0 : 0 < v.toNat) (hvt : v.toNat ∉ k.threads) :
    ∃ e u', clone3Row ⟨args4 A 88#64 0#64 0#64, u, k, tid⟩ (.done e u') ∧ e.ret = .ok v ∧
      e.k'.threads = v.toNat :: k.threads := by
  let sp : BitVec 64 := if st = 0 then 0#64 else BitVec.ofNat 64 (st + ss)
  let k' : LinuxK := { cloneNewThread k tid v.toNat signerCloneFlags
    (cloneChildRegs u.regs signerCloneFlags sp (BitVec.ofNat 64 tl))
    (if signerCloneFlags.getLsbD 21 = true then some (BitVec.ofNat 64 ct) else none) with fds := k.fds }
  refine ⟨⟨.ok v, [⟨BitVec.ofNat 64 pt, 4⟩], [], k', none⟩, keepU u (.ok v),
    Or.inl ⟨0x3d0f00, pf, ct, pt, st, ss, tl, h0, h8, h16, h24, h40, h48, h56,
      Or.inr ⟨_, _, rfl, keepU_framed u _ _ _ _, rfl, hv0, hvt, fun b hb => ?_, k.fds,
        fun _ h => absurd rfl h, fun _ => rfl, fun h => absurd h (by decide)⟩⟩, rfl, rfl⟩
  simp only [List.mem_singleton] at hb
  simp [hb]

/-- `tgkill(P, T, SIGABRT)` to a thread of the own process queues SIGABRT on it (the signer's abort
path). -/
theorem tgkillRow_abort_admits (u : UserSide) (k : LinuxK) (tid : Nat) (P T : BitVec 64)
    (hP : 0 < sintArg P) (hPk : sintArg P = (k.pid : Int)) (hT : 0 < sintArg T)
    (hTk : (sintArg T).toNat ∈ k.threads) :
    ∃ e u', tgkillRow ⟨args4 P T 6#64 0#64, u, k, tid⟩ (.done e u') ∧ e.ret = .ok 0#64 ∧
      e.k' = withSig k { k.sig with pending := fun t =>
        if t = (sintArg T).toNat then k.sig.pending t ||| sigBit 6 else k.sig.pending t } := by
  have h6 : (sintArg (6#64)).toNat = 6 := by decide
  have hok : killSigOk (6#64) := by unfold killSigOk; decide
  have h60 : ¬ sintArg (6#64) = 0 := by decide
  refine ⟨⟨.ok 0#64, [], [], _, none⟩, keepU u (.ok 0#64),
    Or.inl ⟨hP, _, _, rfl, keepU_framed u _ _ _ _, rfl, rfl, rfl, hok, hT, ?_⟩, rfl, rfl⟩
  rw [if_neg]
  · show SentThr k _ (sintArg T).toNat (sintArg (6#64)).toNat
    rw [h6]; exact Or.inr rfl
  · rintro (h | h | ⟨g, hg, hne⟩)
    · exact h60 h
    · exact h hTk
    · exact hne ((Option.some.inj hg).symm.trans hPk)

/-- `kill(P, sig)` with `P` the own process id queues `sig` on the process. -/
theorem killRow_self_admits (u : UserSide) (k : LinuxK) (tid : Nat) (P S : BitVec 64)
    (hPk : sintArg P = (k.pid : Int)) (hS : killSigOk S) (hS0 : sintArg S ≠ 0) :
    ∃ e u', killRow ⟨args4 P S 0#64 0#64, u, k, tid⟩ (.done e u') ∧ e.ret = .ok 0#64 ∧
      e.k' = withSig k { k.sig with sharedPending := k.sig.sharedPending ||| sigBit (sintArg S).toNat } := by
  refine ⟨⟨.ok 0#64, [], [], _, none⟩, keepU u (.ok 0#64), ⟨_, _, rfl, keepU_framed u _ _ _ _, rfl, rfl, rfl,
    hS, ?_⟩, rfl, rfl⟩
  show (if sintArg S = 0 ∨ sintArg P = -1 ∨ (0 < sintArg P ∧ sintArg P ≠ (k.pid : Int) ∧
    (sintArg P).toNat ∉ k.threads) then _ = k else SentProc k _ (sintArg S).toNat)
  rw [if_neg]
  · exact Or.inr rfl
  · rintro (h | h | ⟨-, hne, -⟩)
    · exact hS0 h
    · rw [hPk] at h; omega
    · exact hne hPk

open Classical in
/-- `rseq(R, 32, RSEQ_FLAG_UNREGISTER, SIG)` with the matching registration returns 0 and clears it. -/
theorem rseqRow_unregister_admits (u : UserSide) (k : LinuxK) (tid : Nat) (R SIG : BitVec 64)
    (hreg : k.rseqReg tid = some (R, 32, SIG.setWidth 32)) :
    ∃ e u', rseqRow ⟨args4 R 32#64 1#64 SIG, u, k, tid⟩ (.done e u') ∧ e.ret = .ok 0#64 := by
  have h32 : (32#64).toNat % 2 ^ 32 = 32 := by decide
  have hu : (1#64).getLsbD 0 = true := by decide
  refine ⟨⟨.ok 0#64, [⟨R, 32⟩], [],
    { k with rseqReg := fun t => if t = tid then none else k.rseqReg t }, none⟩, keepU u (.ok 0#64), ?_, rfl⟩
  unfold rseqRow
  dsimp only
  simp only [args4_0, args4_1, args4_2, args4_3, h32, hu]
  refine ⟨_, _, rfl, keepU_framed u _ _ _ _, rfl, fun b hb => by simpa using hb, rfl, _, rfl,
    fun t ht => by simp [ht], fun _ => ⟨hreg, by simp⟩, fun h => absurd h (by decide)⟩

end B5Witness
end OSWitness.Linux
end
