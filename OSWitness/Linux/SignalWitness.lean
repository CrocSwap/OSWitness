/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Sigaction
public import OSWitness.Linux.Calls.Sigprocmask
public import OSWitness.Linux.Calls.Sigaltstack
public import OSWitness.Linux.Emulated
public import OSWitness.Linux.FaultsFacts
/-!
# B3/B4: positive (satisfiability) witnesses on the v1 census paths (boss freeze requirement)

Each theorem: for the census input, the row (or relation) admits the kernel's actual outcome.
- signer `rt_sigprocmask(SIG_SETMASK, &full, NULL, 8)` (census §4): returns 0, mask
  0xfffffffffffbfeff;
- signer `rt_sigaction(sig, &act, NULL, 8)` installs (census §2: SIGSEGV/SIGBUS `segv_handler`,
  SIGPIPE `SIG_IGN`): returns 0 with `installAction`;
- signer `sigaltstack(&ss, NULL)` (census §3): returns what `do_sigaltstack` returns;
- C3: a data abort on a PROT_NONE page (E2 guard page) is SIGSEGV; an emulated `MRS MIDR_EL1` (E2)
  is classified emulated with a value; a resolved fault and a silent step exist.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- The user side after a call that returns `ret` and writes nothing. -/
private def retOnly (u : UserSide) (ret : Ret) : UserSide := ⟨ret.regs u.regs, u.map, u.mem⟩

private theorem retOnly_framed {K : Type} (u : UserSide) (ret : Ret) (k' : K) :
    CallEffect.Framed ⟨ret, [], [], k'⟩ u (retOnly u ret) := by
  refine ⟨rfl, fun va _ => Or.inl rfl, fun va _ => ?_⟩
  cases h : u.map va with
  | none => exact Or.inl rfl
  | some m => exact Or.inr (Or.inr ⟨m, m, rfl, h, rfl, rfl, rfl, rfl⟩)

/-- Arguments `a0 .. a3`, rest 0. -/
def args4 (a0 a1 a2 a3 : BitVec 64) : Fin 6 → BitVec 64 := fun j =>
  if j = 0 then a0 else if j = 1 then a1 else if j = 2 then a2 else if j = 3 then a3 else 0#64

theorem args4_0 (a0 a1 a2 a3 : BitVec 64) : args4 a0 a1 a2 a3 0 = a0 := rfl
theorem args4_1 (a0 a1 a2 a3 : BitVec 64) : args4 a0 a1 a2 a3 1 = a1 := rfl
theorem args4_2 (a0 a1 a2 a3 : BitVec 64) : args4 a0 a1 a2 a3 2 = a2 := rfl
theorem args4_3 (a0 a1 a2 a3 : BitVec 64) : args4 a0 a1 a2 a3 3 = a3 := rfl

/-- Census §4: `rt_sigprocmask(SIG_SETMASK, set, NULL, 8)` with a readable `set` returns 0 and
installs the new mask. -/
theorem sigprocmask_setmask_admits (u : UserSide) (k : LinuxK) (tid : Nat) (set : VA) (v : Nat)
    (_hset : set ≠ 0#64) (rd : readLE (space.content k u) set 8 = some v) :
    ∃ e u', sigprocmaskRow ⟨args4 2#64 set 0#64 8#64, u, k, tid⟩ (.done e u') ∧
      e.k'.sig.blocked tid = BitVec.ofNat 64 v &&& ~~~unblockable := by
  refine ⟨⟨.ok 0#64, [], [], setBlocked k tid (BitVec.ofNat 64 v &&& ~~~unblockable)⟩,
    retOnly u (.ok 0#64), ⟨_, _, rfl, rfl, retOnly_framed _ _ _, ?_⟩, by simp [setBlocked, withSig]⟩
  right; right; right
  refine ⟨rfl, Or.inr ⟨v, _, rd, ?_, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
  simp [newMask, intArg, args4]

/-- Census §2: `rt_sigaction(n, act, NULL, 8)` for a valid, not kernel-only signal with a readable
`act` returns 0 and installs the action. -/
theorem sigaction_install_admits (u : UserSide) (k : LinuxK) (tid : Nat) (n : Nat) (act : VA)
    (h f r m : Nat) (valid : validSig n = true) (notKO : kernelOnly n = false)
    (hmut : (k.sig.action n).flags &&& saImmutable = 0#64) (hact : act ≠ 0#64)
    (r32 : readLE (space.content k u) act 32 ≠ none)
    (rh : readLE (space.content k u) act 8 = some h)
    (rf : readLE (space.content k u) (act + 8#64) 8 = some f)
    (rr : readLE (space.content k u) (act + 16#64) 8 = some r)
    (rm : readLE (space.content k u) (act + 24#64) 8 = some m) (small : n < 2 ^ 32) :
    ∃ e u', sigactionRow ⟨args4 (BitVec.ofNat 64 n) act 0#64 8#64, u, k, tid⟩ (.done e u') ∧
      e.k' = installAction k n (dispOf h f r m) := by
  have hn : intArg (BitVec.ofNat 64 n) = n := by
    simp only [intArg, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.shiftRight_zero, Nat.mod_eq_of_lt small]
  refine ⟨⟨.ok 0#64, [], [], installAction k n (dispOf h f r m)⟩, retOnly u (.ok 0#64),
    ⟨_, _, rfl, rfl, retOnly_framed _ _ _, ?_⟩, rfl⟩
  right; right; right
  simp only [args4_0, args4_1, args4_2, args4_3, hn]
  exact ⟨rfl, valid, by simp [notKO], hmut, Or.inr ⟨h, f, r, m, rh, rf, rr, rm, rfl⟩,
    Or.inl ⟨trivial, trivial, trivial⟩⟩

/-- Census §3: `sigaltstack(ss, NULL)` with a readable `ss` returns `do_sigaltstack`'s result. -/
theorem sigaltstack_admits (u : UserSide) (k : LinuxK) (tid : Nat) (ss : VA) (sp fl sz : Nat)
    (hss : ss ≠ 0#64) (r24 : readLE (space.content k u) ss 24 ≠ none)
    (rsp : readLE (space.content k u) ss 8 = some sp)
    (rfl' : readLE (space.content k u) (ss + 8#64) 4 = some fl)
    (rsz : readLE (space.content k u) (ss + 16#64) 8 = some sz) :
    ∃ e u', sigaltstackRow ⟨args4 ss 0#64 0#64 0#64, u, k, tid⟩ (.done e u') := by
  cases hu : altStackUpdate (k.sig.altStack tid) u.regs.sp (BitVec.ofNat 64 sp) (BitVec.ofNat 32 fl) sz with
  | inl err =>
    refine ⟨⟨.err err, [], [], k⟩, retOnly u (.err err), ⟨_, _, rfl, rfl, retOnly_framed _ _ _, ?_⟩⟩
    right; left
    exact ⟨hss, r24, sp, fl, sz, err, rsp, rfl', rsz, hu, rfl, rfl, rfl⟩
  | inr a =>
    refine ⟨⟨.ok 0#64, [], [], setAltStack k tid a⟩, retOnly u (.ok 0#64),
      ⟨_, _, rfl, rfl, retOnly_framed _ _ _, ?_⟩⟩
    right; right
    exact ⟨a, Or.inr ⟨hss, r24, sp, fl, sz, rsp, rfl', rsz, hu⟩, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩

/-! ## C3 (B3) -/

/-- E2 guard page: an abort at an address the region set does not allow is classified SIGSEGV. -/
theorem guard_fault_segv (emulates : Entry → Prop) {ent : Entry} {k : LinuxK} {tid : Nat}
    {va : VA} {acc : AccessKind} (fa : faultAccess ent = some (va, acc))
    (nal : ¬ space.Allows k va acc) : classifyWith emulates ent k tid (.unresolved SIGSEGV) := by
  simp only [classifyWith, fa, faultAccess_sync fa, ite_true]
  exact .inr ⟨nal, trivial⟩

/-- E2 `MRS MIDR_EL1`: a trapped read of an emulated register is classified emulated, with a value. -/
theorem midr_emulated (midrs : List (BitVec 64)) (idValue : SysRegId → BitVec 64) (ctr : BitVec 64)
    {ent : Entry} {k : LinuxK} {tid : Nat} (ne : midrs ≠ []) (sy : ent.kind = .sync)
    (fa : faultAccess ent = none)
    (ec : ent.ec = 0x18#6) (em : emulates ent) :
    classifyWith emulates ent k tid .emulated ∧ ∃ v, emulatedValueWith midrs idValue ctr ent k v := by
  refine ⟨?_, ?_⟩
  · simp only [classifyWith, sy, fa, ec, ite_true]; exact .inl ⟨em, trivial⟩
  · unfold emulatedValueWith
    split
    · cases midrs with
      | nil => exact absurd rfl ne
      | cons m _ => exact ⟨m, List.mem_cons_self⟩
    · exact ⟨_, rfl⟩

/-- A resolved fault (page faulted in) exists: residency only. -/
theorem resolve_admits (ent : Entry) (k : LinuxK) (tid : Nat) : ∃ k', resolve ent k tid k' :=
  ⟨_, k.stored, k.lazyFree, k.stackReserve, fun _ h => h, rfl⟩

/-- A silent step (interrupt with no rseq critical section) exists. -/
theorem silent_admits (rseqOf : LinuxK → Nat → Option RseqReg) (u : UserSide) (k : LinuxK)
    (tid : Nat) (none' : rseqOf k tid = none) : ∃ u' k', silentWith rseqOf u k tid u' k' :=
  ⟨u, _, by simp [RseqUpdate, none'], k.stored, k.lazyFree, rfl⟩

end OSWitness.Linux
end
