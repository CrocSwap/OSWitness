/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Faults
public import OSWitness.Linux.Calls.Sigaction
public import OSWitness.Linux.Calls.Sigprocmask
public import OSWitness.Linux.Calls.Sigaltstack
public import OSWitness.Linux.LifeWitness
public import OSWitness.Linux.Emulated
public import OSWitness.Linux.FaultsFacts
/-!
# Signal and fault witnesses

The signal rows admit mask updates, handler installation and alternate stacks.
- C3: a data abort on a PROT_NONE page (E2 guard page) is SIGSEGV; an emulated `MRS MIDR_EL1` (E2)
  is classified emulated with a value; a resolved fault and a silent step exist.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
namespace B4Witness
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- The user side after a call that returns `ret` and writes nothing. -/
private def retOnly (u : UserSide) (ret : Ret) : UserSide := ⟨ret.regs u.regs, u.map, u.mem⟩

private theorem retOnly_framed {K : Type} (u : UserSide) (ret : Ret) (k' : K) :
    CallEffect.Framed ⟨ret, [], [], k', none⟩ u (retOnly u ret) := by
  refine ⟨rfl, rfl, fun va _ => Or.inl rfl, fun va _ => ?_⟩
  cases h : u.map va with
  | none => exact Or.inl rfl
  | some m => exact Or.inr (Or.inr ⟨m, m, rfl, h, rfl, rfl, rfl, rfl⟩)

-- `args4` and `args4_0..3`: from `Linux.LifeWitness` (one definition; integrator, sve-v).

/-- `rt_sigprocmask(SIG_SETMASK, set, NULL, 8)` with a readable `set` returns 0 and
installs the new mask. -/
theorem sigprocmask_setmask_admits (u : UserSide) (k : LinuxK) (tid : Nat) (set : VA) (v : Nat)
    (_hset : set ≠ 0#64) (rd : readLE (space.content k u) set 8 = some v) :
    ∃ e u', sigprocmaskRow ⟨args4 2#64 set 0#64 8#64, u, k, tid⟩ (.done e u') ∧
      e.k'.sig.blocked tid = BitVec.ofNat 64 v &&& ~~~unblockable := by
  refine ⟨⟨.ok 0#64, [], [], setBlocked k tid (BitVec.ofNat 64 v &&& ~~~unblockable), none⟩,
    retOnly u (.ok 0#64), ⟨_, _, rfl, rfl, retOnly_framed _ _ _, ?_⟩, by simp [setBlocked, withSig]⟩
  right; right; right
  refine ⟨rfl, Or.inr ⟨v, _, rd, ?_, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
  simp [newMask, intArg, args4]

/-- `rt_sigaction(n, act, NULL, 8)` for a valid, not kernel-only signal with a readable
`act` returns 0 and installs the action. -/
theorem sigaction_install_admits (u : UserSide) (k : LinuxK) (tid : Nat) (n : Nat) (act : VA)
    (h f r m : Nat) (valid : validSig n = true) (notKO : kernelOnly n = false)
    (hmut : (k.sig.action n).flags &&& saImmutable = 0#64) (_hact : act ≠ 0#64)
    (_r32 : readLE (space.content k u) act 32 ≠ none)
    (rh : readLE (space.content k u) act 8 = some h)
    (rf : readLE (space.content k u) (act + 8#64) 8 = some f)
    (rr : readLE (space.content k u) (act + 16#64) 8 = some r)
    (rm : readLE (space.content k u) (act + 24#64) 8 = some m) (small : n < 2 ^ 32) :
    ∃ e u', sigactionRow ⟨args4 (BitVec.ofNat 64 n) act 0#64 8#64, u, k, tid⟩ (.done e u') ∧
      e.k' = installAction k n (dispOf h f r m) := by
  have hn : intArg (BitVec.ofNat 64 n) = n := by
    simp only [intArg, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.shiftRight_zero, Nat.mod_eq_of_lt small]
  refine ⟨⟨.ok 0#64, [], [], installAction k n (dispOf h f r m), none⟩, retOnly u (.ok 0#64),
    ⟨_, _, rfl, rfl, retOnly_framed _ _ _, ?_⟩, rfl⟩
  right; right; right
  simp only [args4_0, args4_1, args4_2, args4_3, hn]
  exact ⟨rfl, valid, by simp [notKO], hmut, Or.inr ⟨h, f, r, m, rh, rf, rr, rm, rfl⟩,
    Or.inl ⟨trivial, trivial, trivial⟩⟩

/-- `sigaltstack(ss, NULL)` with a readable `ss` returns `do_sigaltstack`'s result. -/
theorem sigaltstack_admits (u : UserSide) (k : LinuxK) (tid : Nat) (ss : VA) (sp fl sz : Nat)
    (hss : ss ≠ 0#64) (r24 : readLE (space.content k u) ss 24 ≠ none)
    (rsp : readLE (space.content k u) ss 8 = some sp)
    (rfl' : readLE (space.content k u) (ss + 8#64) 4 = some fl)
    (rsz : readLE (space.content k u) (ss + 16#64) 8 = some sz) :
    ∃ e u', sigaltstackRow ⟨args4 ss 0#64 0#64 0#64, u, k, tid⟩ (.done e u') := by
  cases hu : altStackUpdate (k.sig.altStack tid) u.regs.sp (BitVec.ofNat 64 sp) (BitVec.ofNat 32 fl) sz with
  | inl err =>
    refine ⟨⟨.err err, [], [], k, none⟩, retOnly u (.err err), ⟨_, _, rfl, rfl, retOnly_framed _ _ _, ?_⟩⟩
    right; left
    exact ⟨hss, r24, sp, fl, sz, err, rsp, rfl', rsz, hu, rfl, rfl, rfl⟩
  | inr a =>
    refine ⟨⟨.ok 0#64, [], [], setAltStack k tid a, none⟩, retOnly u (.ok 0#64),
      ⟨_, _, rfl, rfl, retOnly_framed _ _ _, ?_⟩⟩
    right; right
    exact ⟨a, Or.inr ⟨hss, r24, sp, fl, sz, rsp, rfl', rsz, hu⟩, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩

/-! ## A buffer that the program can read keeps the exact answer (D4701) -/

private theorem readable_ok {k : LinuxK} {m : VA → Option (BitVec 8)} {p : VA} {n w : Nat}
    (hv : readLE m p n = some w) (low : p.toNat + n ≤ 2 ^ 48)
    (rd : ∀ j < n, space.Allows k (p + BitVec.ofNat 64 j) .read) :
    ¬ (readLE m p n = none ∨ 2 ^ 48 < p.toNat + n ∨ ∃ j < n, ¬ space.Allows k (p + BitVec.ofNat 64 j) .read) := by
  rintro (h | h | ⟨j, hj, h⟩)
  · cases hv.symm.trans h
  · omega
  · exact h (rd j hj)

/-- `rt_sigprocmask` with a readable `set` and a valid `how` installs exactly the new mask.
Not covered: input on a page that Linux can't bring in although our record has its bytes, for example a stack page
when the stack can't grow, or a mapped file that was cut short. The call then returns `EFAULT`. -/
theorem sigprocmaskRow_exact {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u' : UserSide} {w : Nat}
    {b : BitVec 64} (h8 : (i.args 3).toNat = 8) (hs : i.args 1 ≠ 0#64)
    (low : (i.args 1).toNat + 8 ≤ 2 ^ 48)
    (rd : ∀ j < 8, space.Allows i.k (i.args 1 + BitVec.ofNat 64 j) .read)
    (hv : readLE (space.content i.k i.user) (i.args 1) 8 = some w)
    (hb : newMask (intArg (i.args 0)) (i.k.sig.blocked i.tid) (BitVec.ofNat 64 w) = some b)
    (h : sigprocmaskRow i (.done e u')) :
    e.k' = setBlocked i.k i.tid b ∧ (i.args 2 = 0#64 → e.ret = .ok 0#64) := by
  obtain ⟨e', u'', hd, -, -, h⟩ := h
  cases hd
  rcases h with ⟨n, -⟩ | ⟨-, -, bad, -⟩ | ⟨-, -, ⟨x, hx, hn⟩, -⟩ | ⟨-, hk, ho⟩
  · exact absurd h8 n
  · exact (readable_ok hv low rd bad).elim
  · cases Option.some.inj (hv.symm.trans hx)
    cases hb.symm.trans hn
  · refine ⟨?_, fun z => ?_⟩
    · rcases hk with ⟨z, -⟩ | ⟨x, c, hx, hn, hk⟩
      · exact absurd z hs
      · cases Option.some.inj (hv.symm.trans hx)
        cases Option.some.inj (hb.symm.trans hn)
        exact hk
    · rcases ho with ⟨-, -, hr⟩ | ⟨nz, -⟩
      · exact hr
      · exact absurd z nz

/-- `rt_sigaction` with a readable `act`, for a signal whose action may be changed, installs exactly that action.
Not covered: input on a page that Linux can't bring in although our record has its bytes, for example a stack page
when the stack can't grow, or a mapped file that was cut short. The call then returns `EFAULT`. -/
theorem sigactionRow_exact {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u' : UserSide} {w h f r m : Nat}
    (h8 : (i.args 3).toNat = 8) (hs : i.args 1 ≠ 0#64) (low : (i.args 1).toNat + 32 ≤ 2 ^ 48)
    (rd : ∀ j < 32, space.Allows i.k (i.args 1 + BitVec.ofNat 64 j) .read)
    (hv : readLE (space.content i.k i.user) (i.args 1) 32 = some w)
    (rh : readLE (space.content i.k i.user) (i.args 1) 8 = some h)
    (rf : readLE (space.content i.k i.user) (i.args 1 + 8#64) 8 = some f)
    (rr : readLE (space.content i.k i.user) (i.args 1 + 16#64) 8 = some r)
    (rm : readLE (space.content i.k i.user) (i.args 1 + 24#64) 8 = some m)
    (valid : validSig (intArg (i.args 0)) = true) (notKO : kernelOnly (intArg (i.args 0)) = false)
    (hmut : (i.k.sig.action (intArg (i.args 0))).flags &&& saImmutable = 0#64)
    (hr : sigactionRow i (.done e u')) :
    e.k' = installAction i.k (intArg (i.args 0)) (dispOf h f r m) ∧ (i.args 2 = 0#64 → e.ret = .ok 0#64) := by
  obtain ⟨e', u'', hd, -, -, hr⟩ := hr
  cases hd
  rcases hr with ⟨n, -⟩ | ⟨-, -, bad, -⟩ | ⟨-, -, bad, -⟩ | ⟨-, -, -, -, hk, ho⟩
  · exact absurd h8 n
  · exact (readable_ok hv low rd bad).elim
  · rcases bad with b | ⟨-, b⟩ | b
    · cases valid.symm.trans b
    · cases notKO.symm.trans b
    · exact absurd hmut b
  · refine ⟨?_, fun z => ?_⟩
    · rcases hk with ⟨z, -⟩ | ⟨h', f', r', m', a, b, c, d, hk⟩
      · exact absurd z hs
      · cases Option.some.inj (rh.symm.trans a)
        cases Option.some.inj (rf.symm.trans b)
        cases Option.some.inj (rr.symm.trans c)
        cases Option.some.inj (rm.symm.trans d)
        exact hk
    · rcases ho with ⟨-, -, ho⟩ | ⟨nz, -⟩
      · exact ho
      · exact absurd z nz

/-- `sigaltstack` with a readable `ss` that `do_sigaltstack` accepts sets exactly that stack.
Not covered: input on a page that Linux can't bring in although our record has its bytes, for example a stack page
when the stack can't grow, or a mapped file that was cut short. The call then returns `EFAULT`. -/
theorem sigaltstackRow_exact {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u' : UserSide}
    {w sp fl sz : Nat} {new : AltStack} (hs : i.args 0 ≠ 0#64) (low : (i.args 0).toNat + 24 ≤ 2 ^ 48)
    (rd : ∀ j < 24, space.Allows i.k (i.args 0 + BitVec.ofNat 64 j) .read)
    (hv : readLE (space.content i.k i.user) (i.args 0) 24 = some w)
    (rsp : readLE (space.content i.k i.user) (i.args 0) 8 = some sp)
    (rfl' : readLE (space.content i.k i.user) (i.args 0 + 8#64) 4 = some fl)
    (rsz : readLE (space.content i.k i.user) (i.args 0 + 16#64) 8 = some sz)
    (hu : altStackUpdate (i.k.sig.altStack i.tid) i.user.regs.sp (BitVec.ofNat 64 sp) (BitVec.ofNat 32 fl) sz =
      .inr new) (h : sigaltstackRow i (.done e u')) :
    e.k' = setAltStack i.k i.tid new ∧ (i.args 1 = 0#64 → e.ret = .ok 0#64) := by
  obtain ⟨e', u'', hd, -, -, h⟩ := h
  cases hd
  rcases h with ⟨-, bad, -⟩ | ⟨-, -, a, b, c, err, ha, hb, hc, hn, -⟩ | ⟨n, hn, hk, ho⟩
  · exact (readable_ok hv low rd bad).elim
  · cases Option.some.inj (rsp.symm.trans ha)
    cases Option.some.inj (rfl'.symm.trans hb)
    cases Option.some.inj (rsz.symm.trans hc)
    cases hu.symm.trans hn
  · refine ⟨?_, fun z => ?_⟩
    · rcases hn with ⟨z, -⟩ | ⟨-, -, a, b, c, ha, hb, hc, hn⟩
      · exact absurd z hs
      · cases Option.some.inj (rsp.symm.trans ha)
        cases Option.some.inj (rfl'.symm.trans hb)
        cases Option.some.inj (rsz.symm.trans hc)
        cases Sum.inr.inj (hu.symm.trans hn)
        exact hk
    · rcases ho with ⟨-, -, hr⟩ | ⟨nz, -⟩
      · exact hr
      · exact absurd z nz

/-! ## C3 (B3) -/

/-- E2 guard page: an abort at an address the region set does not allow is classified SIGSEGV. -/
theorem guard_fault_segv (emulates : Entry → Prop) {ent : Entry} {k : LinuxK} {tid : Nat}
    {va : VA} {acc : AccessKind} (fa : faultAccess ent = some (va, acc))
    (nal : ¬ space.Allows k va acc) : classifyWith emulates ent k tid (.unresolved SIGSEGV) := by
  simp only [classifyWith, fa, faultAccess_sync fa, ite_true]
  exact .inr ⟨nal, .inl trivial⟩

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
  ⟨_, k.stored, k.lazyFree, k.stackReserve, fun _ h => h, fun _ h => h, rfl⟩

/-- A silent step (interrupt with no rseq critical section) exists. -/
theorem silent_admits (rseqOf : LinuxK → Nat → Option RseqReg) (u : UserSide) (k : LinuxK)
    (tid : Nat) (none' : rseqOf k tid = none) : ∃ u' k', silentWith rseqOf u k tid u' k' :=
  ⟨u, space.setResidency k k.stored k.lazyFree, by simp [RseqUpdate, none'], ⟨k.stored, k.lazyFree,
    silentK_of_writable _ (by rw [none']; trivial) (by rw [none']; trivial)⟩,
    fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ h => h⟩

end B4Witness
end OSWitness.Linux
end
