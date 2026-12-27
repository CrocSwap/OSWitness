/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.TaggedPage
public import OSWitness.Linux.Calls.SpaceWitness
public import OSWitness.Linux.SigFrameWitness
public import OSWitness.Linux.LawsC4Facts
public import OSWitness.Linux.OSDefs
/-!
# `mmap` and a signal handler between real machine states (D4701)

The user memory and the page tables of the ARM model hold a mapped byte under all 256 top bytes, because
Linux sets top-byte ignore for EL0. A rule that calls every address outside a literal range unchanged can
therefore not hold when the range changes. The two theorems show that the rules here can hold, with states of
the ARM model on both sides and not with any function as memory:

* `mmap_present`: a fresh 2 MB `mmap` whose page is present right after the call, inside the region record
  (`MapWithin`, which `linuxResumeInv` asks for at every return to the program);
* `handler_started`: SIGUSR1 is delivered to its handler, with the frame written on that page. It shows the
  delivery, not a handler that runs: the page may not be executed, so the first instruction would fault.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard.TaggedPage
open OSWitness.Machine OSWitness.Contract OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
open ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Step.Export.UserMappedPage (start)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

instance (v : VA) : Decidable (In v) := inferInstanceAs (Decidable (_ = _))

/-- The mapping's range. -/
def rng : Buffer := ⟨0x200000#64, 0x200000⟩

theorem contains_low {w : VA} (h : rng.Contains w) : 0x200000 ≤ w.toNat ∧ w.toNat < 0x400000 := by
  obtain ⟨i, hi, rfl⟩ := h
  simp only [rng] at hi ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem block_bounds {x : Nat} (h : x / 0x200000 = 1) : 0x200000 ≤ x ∧ x < 0x400000 := by omega

theorem block_of_bounds {x : Nat} (lo : 0x200000 ≤ x) (hi : x < 0x400000) : x / 0x200000 = 1 := by omega

theorem containsT_iff (v : VA) : rng.ContainsT v ↔ In v := by
  constructor
  · rintro ⟨w, h, a⟩
    have b := contains_low h
    have e : untag v = w.toNat := (show untag v = w.toNat % 2 ^ 56 from a.symm).trans (Nat.mod_eq_of_lt (by omega))
    exact block_of_bounds (e ▸ b.1) (e ▸ b.2)
  · intro h
    obtain ⟨lo, hi⟩ := block_bounds h
    have t : (BitVec.ofNat 64 (untag v)).toNat = untag v := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨BitVec.ofNat 64 (untag v), ⟨untag v - 0x200000, ?_, ?_⟩, ?_⟩
    · show untag v - 0x200000 < 0x200000
      omega
    · apply BitVec.eq_of_toNat_eq
      rw [t, BitVec.toNat_add, BitVec.toNat_ofNat]
      show untag v = (0x200000 + (untag v - 0x200000) % 2 ^ 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (a := untag v - 0x200000) (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · show (BitVec.ofNat 64 (untag v)).toNat % 2 ^ 56 = untag v
      rw [t]; exact Nat.mod_eq_of_lt (by omega)

theorem in_alias {v w : VA} (a : TagAlias w v) : In w ↔ In v := by
  unfold TagAlias at a; unfold In untag; rw [a]

/-! ## Registers -/

/-- SP is the top of the range. -/
def regs0 : Regs := { start.regs with SP_EL0 := 0x400000#64 }
/-- After the call: X0 is the address. -/
def regs1 : Regs := { regs0 with gpr := regs0.gpr.set 0 0x200000#64 }

theorem good0 : Good regs0 := ⟨by decide +kernel, by decide +kernel⟩
theorem good1 : Good regs1 := ⟨by decide +kernel, by decide +kernel⟩

/-- Nothing is mapped. -/
def before : State := mach regs0 (fun _ => 0) false
/-- The page is present and zero. -/
def after : State := mach regs1 (fun _ => 0) true

/-! ## `mmap` -/

/-- `mmap(NULL, 2 MB, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0)`. -/
def args : Fin 6 → BitVec 64
  | 0 => 0#64 | 1 => 0x200000#64 | 2 => 3#64 | 3 => 0x22#64 | 4 => 0xffffffffffffffff#64 | 5 => 0#64

/-- A kernel state that records the page, under every top byte. -/
def mapped (k : LinuxK) : LinuxK :=
  { k with regions := fun va => if In va then some ⟨protPerms 3#64, .anon⟩ else none
           stored := fun _ => none, stackReserve := fun _ => False }

theorem regs_ret : userRegs after = (Ret.ok 0x200000#64).regs (userRegs before) := by
  have g (j : Fin 31) : regs1.gpr[j] = if j = 0 then 0x200000#64 else regs0.gpr[j] := by
    revert j; decide +kernel
  have h : (userRegs after).gpr = fun j => if j = 0 then 0x200000#64 else (userRegs before).gpr j := funext g
  show ({ userRegs before with gpr := (userRegs after).gpr } : UserRegs) = _
  rw [h]; rfl

theorem mapWithin_mapped (k : LinuxK) {r : Regs} (g : Good r) (d : Nat → BitVec 8) :
    MapWithin (space.region (mapped k)) (mach r d true) := by
  intro va m hm
  by_cases h : In va
  · rw [map_in g h] at hm; cases hm
    refine ⟨⟨protPerms 3#64, .anon⟩, ite_eq_left h, ?_, ?_, ?_⟩ <;> simp [entry] <;> decide
  · rw [map_out g fun x => h x.1] at hm; cases hm

/-- **A new page, present after the call.** From a state of the ARM model with no user mapping, `mmap` of
2 MB returns 0x200000. The state after it has the page present, zero, at 0x200000 and at its tagged address
0xab00000000200000, and it is within the regions the kernel records. The regions change only in `mapEdits`. -/
theorem mmap_present (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) :
    ∃ k tid e, (∀ va, k.regions va = none) ∧
      (linuxOS vvar vdso fa).calls.row nrMmap = some mmapRow ∧
      mmapRow ⟨args, userSide before, k, tid⟩ (.done e (userSide after)) ∧ e.ret = .ok 0x200000#64 ∧
      space.RegionsConfined k e ∧ MapWithin (space.region e.k') after ∧
      userMap before 0x200000#64 = none ∧ (userMap after 0x200000#64).isSome = true ∧
      userMem after 0x200000#64 = some 0#8 ∧ userMem after 0xab00000000200000#64 = some 0#8 := by
  obtain ⟨-, k0, tid, -⟩ := B5Witness.linuxLaunch_init_admits
  let k : LinuxK := { k0 with regions := fun _ => none, stored := fun _ => none, stackReserve := fun _ => False }
  have out {va : VA} (h : ¬ InBuffersT [rng] va) : ¬ In va :=
    fun x => h ((inBuffersT_single _ _).2 ((containsT_iff va).2 x))
  have mb (va : VA) : userMem before va = none := mem_out good0 (by simp)
  have pb (va : VA) : userMap before va = none := map_out good0 (by simp)
  have ma {va : VA} (h : In va) : userMem after va = some 0#8 := mem_in good1 h
  have i1 : In 0x200000#64 := by decide
  have i2 : In 0xab00000000200000#64 := by decide
  refine ⟨k, tid, ⟨.ok 0x200000#64, [rng], [rng], mapped k, none⟩, fun _ => rfl, rfl,
    ⟨_, _, rfl, ⟨rfl, regs_ret, fun va _ => .inr (.inl (mb va)), fun va _ => .inl (pb va)⟩, rfl, ?_⟩, rfl, ?_,
    mapWithin_mapped k good1 _, pb _, ?_, ma i1, ma i2⟩
  · have l : (args 1).toNat = 0x200000 := by decide
    have pr : pageRound 0x200000 = 0x200000 := by decide
    have f4 : (args 3).getLsbD 4 = false := by decide
    have f20 : (args 3).getLsbD mapFixedNoReplaceBit = false := by decide
    have f5 : (args 3).getLsbD 5 = true := by decide
    simp only [l, pr, f4, f20, f5]
    refine ⟨by decide, by decide, by simp, by simp, rfl, fun _ va _ => .inl rfl, by simp, fun _ _ h => h,
      fun va hc => ?_, fun _ va hc => ?_, ⟨_, _, _, rfl⟩⟩
    · have n : ¬ In va := fun h => hc ((containsT_iff va).2 h)
      exact ⟨ite_eq_right n, rfl, Iff.rfl⟩
    · have h : In va := (containsT_iff va).1 hc
      refine ⟨⟨.anon, rfl, ite_eq_left h⟩, fun _ => ?_, .inr ?_⟩
      · show (userMem after va <|> none) = some 0#8
        rw [ma h]; rfl
      · exact ⟨entry va, map_in good1 h, fun _ => by decide, fun _ => by decide, fun x => by cases x⟩
  · intro va h
    exact ite_eq_right (out h)
  · show (userMap (mach regs1 _ true) _).isSome = true
    rw [map_in good1 i1]; rfl

/-! ## The handler -/

/-- `sigaction(SIGUSR1)`: handler at 0x201000, `SA_SIGINFO | SA_RESTORER`. -/
def act : Disposition := ⟨0x201000#64, 0x04000004#64, 0#64, 0x202000#64⟩

/-- The signal is pending for every thread, nothing is blocked and there is no alternate stack. -/
def sig : SigState := ⟨fun _ => act, fun _ => 0#64, fun _ => sigBit 10, 0#64, fun _ => ⟨0#64, 0, 0#32⟩⟩

def frame : VA := frameAt 0x400000#64
def next : VA := nextFrameAt 0x400000#64

/-- The registers at the handler's first instruction. -/
def regs2 : Regs := { regs1 with
  gpr := (((((regs1.gpr.set 0 10#64).set 1 frame).set 2 (frame + BitVec.ofNat 64 ucOff)).set 29 next).set 30
    act.restorer)
  SP_EL0 := frame, _PC := act.handler, PSTATE := { regs1.PSTATE with BTYPE := 0b10#2 } }

theorem good2 : Good regs2 := ⟨by decide +kernel, by decide +kernel⟩

theorem frame_nat : frame.toNat = 0x3feda0 := by decide
theorem next_nat : next.toNat = 0x3ffff0 := by decide

theorem regs_entry (vdso : VA) {d : Nat → BitVec 8} : userRegs (mach regs2 d true) = { userRegs after with
    gpr := fun j => if j.val = 0 then BitVec.ofNat 64 10
      else if j.val = 1 ∧ hasFlag act saSiginfo then frame
      else if j.val = 2 ∧ hasFlag act saSiginfo then frame + BitVec.ofNat 64 ucOff
      else if j.val = 29 then next
      else if j.val = 30 then (if hasFlag act saRestorer then act.restorer else vdso + BitVec.ofNat 64 sigtrampOff)
      else (userRegs after).gpr j
    sp := frame, pc := act.handler, btype := 0b10#2 } := by
  have g (j : Fin 31) : regs2.gpr[j] = if j.val = 0 then BitVec.ofNat 64 10
      else if j.val = 1 ∧ hasFlag act saSiginfo then frame
      else if j.val = 2 ∧ hasFlag act saSiginfo then frame + BitVec.ofNat 64 ucOff
      else if j.val = 29 then next
      else if j.val = 30 then (if hasFlag act saRestorer then act.restorer else vdso + BitVec.ofNat 64 sigtrampOff)
      else regs1.gpr[j] := by
    simp only [show hasFlag act saRestorer = true by decide, ↓reduceIte]
    revert j; decide +kernel
  have h := funext g
  show ({ userRegs after with gpr := fun j => regs2.gpr[j], sp := frame, pc := act.handler, btype := 0b10#2 } :
    UserRegs) = _
  rw [h]; rfl

theorem fields_small (n : Nat) (d : Disposition) (r : UserRegs) (a : AltStack) (m : BitVec 64)
    (e v : Bool) : ∀ f ∈ frameFields n d r a m e v, f.off + f.width ≤ 4704 := by
  intro f hf
  simp only [frameFields, frameBytes, sveLiveSize, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hf
  rcases hf with ((((((hf | hf) | hf) | hf) | hf) | hf) | hf) | hf
  · split at hf <;> simp at hf
    rcases hf with rfl | rfl <;> simp
  · simp at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · obtain ⟨j, rfl⟩ := hf; have := j.isLt; simp only; omega
  · simp at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · obtain ⟨j, rfl⟩ := hf; have := j.isLt; simp only; omega
  · split at hf <;> simp at hf
    rcases hf with rfl | rfl | rfl <;> simp
  · have hs : (if e = true then 1136 else 1120) ≤ 1136 := by split <;> omega
    generalize (if e = true then 1136 else 1120) = s at hf hs
    split at hf
    · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hf
      rcases hf with (hf | hf) | hf
      · simp at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
      · obtain ⟨j, rfl⟩ := hf; have := j.isLt; simp only; omega
      · simp at hf
        rcases hf with rfl | rfl | rfl <;> simp <;> omega
    · simp at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  · simp at hf
    rcases hf with rfl | rfl <;> simp

theorem readLE_congr {m m' : VA → Option (BitVec 8)} : ∀ (n : Nat) (va : VA),
    (∀ j, j < n → m (va + BitVec.ofNat 64 j) = m' (va + BitVec.ofNat 64 j)) → readLE m va n = readLE m' va n
  | 0, _, _ => rfl
  | n + 1, va, h => by
    have h0 := h 0 (by omega)
    rw [BitVec.add_zero] at h0
    have t : readLE m (va + 1#64) n = readLE m' (va + 1#64) n := readLE_congr n (va + 1#64) fun j hj => by
      have s : va + BitVec.ofNat 64 (j + 1) = va + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (1#64)]
      exact s ▸ h (j + 1) (by omega)
    simp only [readLE, h0, t]

/-- **A delivered signal.** SIGUSR1 is delivered to a thread whose stack is the page. Both sides are states
of the ARM model. The handler's frame is on the page: the FPSIMD magic word, which was 0, is there at its
address and at its tagged address. Neither the default kill nor a failed frame applies (`DefaultKills`,
`frameFails`), so this is the arm of `DeliverCore` with a handler. Not shown: its `resumeInv`. -/
theorem handler_started (vdso : VA) : ∃ (k : LinuxK) (tid : Nat) (d : Nat → BitVec 8) (k' : LinuxK),
    let s' := mach regs2 d true
    (linuxSignals vdso).deliver (userSide after) k tid ⟨10⟩ (userSide s') k' ∧
    (∀ vvar fa forced, ¬ (linuxOS vvar vdso fa).DefaultKills k tid ⟨10⟩ forced) ∧
    ¬ (linuxSignals vdso).frameFails (userSide after) k tid ⟨10⟩ ∧
    MapWithin (space.region k) after ∧ MapWithin (space.region k') s' ∧
    (userRegs s').pc = 0x201000#64 ∧ (userRegs s').sp = frame ∧
    userMem after (frame + 592#64) = some 0#8 ∧ userMem s' (frame + 592#64) = some 0x01#8 ∧
    userMem s' (0xab00000000000000#64 + (frame + 592#64)) = some 0x01#8 := by
  obtain ⟨-, k0, tid, -⟩ := B5Witness.linuxLaunch_init_admits
  let k : LinuxK := withSig (mapped k0) sig
  obtain ⟨u', k', he⟩ := B4Witness.handlerEntry_admits vdso (userSide after) k tid 10 false false
  let d : Nat → BitVec 8 := fun x => (u'.mem (BitVec.ofNat 64 x)).getD 0
  have top : sigStackTop (k.sig.altStack tid) (k.sig.action 10) (userSide after).regs.sp = 0x400000#64 := by
    show sigStackTop ⟨0#64, 0, 0#32⟩ act (userRegs after).sp = _
    simp [sigStackTop]; rfl
  simp only [HandlerEntry] at he
  rw [top] at he
  obtain ⟨e, sv, fp, ⟨f1, f2, f3⟩, w1, w2, ps, -, -, so, dq, rest⟩ := he
  have small := fields_small 10 (k.sig.action 10) (frameRegs (userSide after).regs fp) (k.sig.altStack tid) (k.sig.blocked tid) e sv
  generalize hfs : frameFields 10 (k.sig.action 10) (frameRegs (userSide after).regs fp) (k.sig.altStack tid)
    (k.sig.blocked tid) e sv = fs at f1 f2 f3 small
  change ∀ f ∈ fs, ∀ v, f.val = some v → WritesLE u'.mem (frame + BitVec.ofNat 64 f.off) f.width v at f1
  change ∀ f ∈ fs, ∀ j, j < f.width → u'.mem (frame + BitVec.ofNat 64 (f.off + j)) ≠ none at f2
  change ∀ va, (∀ f ∈ fs, ∀ w, TagAlias w va → ¬ ∃ j, j < f.width ∧ w = frame + BitVec.ofNat 64 (f.off + j)) → u'.mem va = userMem after va at f3
  have at_ {o : Nat} (h : o < 4704) : (frame + BitVec.ofNat 64 o).toNat = 0x3feda0 + o := by
    rw [BitVec.toNat_add, frame_nat, BitVec.toNat_ofNat]; omega
  -- the new state's memory is the delivery's, at every address of the page
  have agree (x : VA) (h : x.toNat / 0x200000 = 1) : userMem (mach regs2 d true) x = u'.mem x := by
    have i : In x := by unfold In untag; omega
    have t : untag x = x.toNat := by unfold untag; omega
    have pres : u'.mem x ≠ none := by
      by_cases c : ∀ f ∈ fs, ∀ w, TagAlias w x → ¬ ∃ j, j < f.width ∧ w = frame + BitVec.ofNat 64 (f.off + j)
      · rw [f3 x c, show userMem after x = some 0#8 from mem_in good1 i]; simp
      · simp only [Classical.not_forall, Classical.not_not] at c
        obtain ⟨f, hf, w, a, j, hj, rfl⟩ := c
        have b := small f hf
        have e : frame + BitVec.ofNat 64 (f.off + j) = x := by
          apply BitVec.eq_of_toNat_eq
          have v := at_ (o := f.off + j) (by omega)
          unfold TagAlias at a
          rw [v] at a ⊢; omega
        rw [← e]; exact f2 f hf j hj
    rw [mem_in good2 i, t]
    show some ((u'.mem (BitVec.ofNat 64 x.toNat)).getD 0) = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    cases h : u'.mem x with
    | none => exact absurd h pres
    | some b => rfl
  have low {o : Nat} (h : o < 4704) : (frame + BitVec.ofNat 64 o).toNat / 0x200000 = 1 := by rw [at_ h]; omega
  have shift (a b : Nat) : frame + BitVec.ofNat 64 a + BitVec.ofNat 64 b = frame + BitVec.ofNat 64 (a + b) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have nx : next = frame + BitVec.ofNat 64 4688 := by decide
  have ag {o : Nat} (h : o < 4704) := agree _ (low h)
  have g1 : ∀ f ∈ fs, ∀ v, f.val = some v →
      WritesLE (userMem (mach regs2 d true)) (frame + BitVec.ofNat 64 f.off) f.width v := by
    intro f hf v hv j hj
    have b := small f hf
    rw [shift, ag (by omega), ← shift]; exact f1 f hf v hv j hj
  have magic : ∀ j, j < 4 → userMem (mach regs2 d true) (frame + 592#64 + BitVec.ofNat 64 j) =
      some (BitVec.ofNat 8 (fpsimdMagic / 256 ^ j)) :=
    g1 ⟨592, 4, some fpsimdMagic⟩ (by rw [← hfs]; simp [frameFields]) _ rfl
  have m0 : userMem (mach regs2 d true) (frame + 592#64) = some 0x01#8 := by
    have h := magic 0 (by decide)
    rw [BitVec.add_zero] at h
    exact h.trans (by decide)
  have i592 : In (frame + 592#64) := by decide
  have i592' : In (0xab00000000000000#64 + (frame + 592#64)) := by decide
  have reg : space.region k' = space.region (mapped k0) := by obtain ⟨s, rfl⟩ := so; rfl
  have noKill (vvar : VA) (fa) (forced : Bool) : ¬ (linuxOS vvar vdso fa).DefaultKills k tid ⟨10⟩ forced := by
    rintro ⟨h | ⟨-, h | h⟩, -⟩
    · exact absurd (show act.handler = 0#64 from h) (by decide)
    · simp [linuxOS, linuxSignals, k, withSig, sig] at h
    · exact absurd (show act.handler = 1#64 from h) (by decide)
  have fits : ¬ (linuxSignals vdso).frameFails (userSide after) k tid ⟨10⟩ := by
    intro h
    change frameFailsWith (userSide after) k tid ⟨10⟩ at h
    simp only [frameFailsWith] at h
    rw [top] at h
    obtain ⟨-, -, j, hj, -, ha⟩ := h
    have hj : j < 4704 := Nat.lt_of_lt_of_eq hj (by decide)
    have i : In (frame + BitVec.ofNat 64 j) := by
      have v := at_ hj
      unfold In untag; omega
    exact ha ⟨⟨protPerms 3#64, .anon⟩, ite_eq_left i, by decide⟩
  refine ⟨k, tid, d, k', ?_, noKill, fits, mapWithin_mapped k0 good1 _, reg ▸ mapWithin_mapped k0 good2 _, rfl, rfl,
    mem_in good1 i592, m0, ?_⟩
  · show deliverWith vdso (userSide after) k tid _ _ _
    unfold deliverWith
    rw [ite_eq_right (by show ¬ (act.handler = sigDfl ∨ act.handler = sigIgn); decide)]
    simp only [HandlerEntry]
    rw [top]
    refine ⟨e, sv, fp, ⟨by rw [hfs]; exact g1, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, so, dq, rest⟩
    · rw [hfs]
      intro f hf j hj
      have b := small f hf
      show userMem (mach regs2 d true) (frame + BitVec.ofNat 64 (f.off + j)) ≠ none
      rw [ag (by omega)]; exact f2 f hf j hj
    · rw [hfs]
      intro va c
      show userMem (mach regs2 d true) va = userMem after va
      by_cases i : In va
      · have lt : untag va < 2 ^ 56 := Nat.mod_lt _ (by decide)
        have tn : (BitVec.ofNat 64 (untag va)).toNat = untag va := by rw [BitVec.toNat_ofNat]; omega
        have al : TagAlias (BitVec.ofNat 64 (untag va)) va := by
          unfold TagAlias; rw [tn]; unfold untag; omega
        have hw := agree (BitVec.ofNat 64 (untag va)) (by rw [tn]; exact i)
        have iw := (in_alias al).2 i
        have uw : untag (BitVec.ofNat 64 (untag va)) = untag va := al
        rw [f3 _ fun f hf w a => c f hf w (a.trans al), show userMem after _ = some 0#8 from mem_in good1 iw,
          mem_in good2 iw, uw] at hw
        rw [mem_in good2 i, hw]; exact (show userMem after va = some 0#8 from mem_in good1 i).symm
      · rw [mem_out good2 fun x => i x.1]; exact (mem_out good1 fun x => i x.1).symm
    · intro j hj
      show userMem (mach regs2 d true) (next + BitVec.ofNat 64 j) = _
      rw [nx, shift, ag (by omega), ← shift, ← nx]; exact w1 j hj
    · intro j hj
      show userMem (mach regs2 d true) (next + BitVec.ofNat 64 8 + BitVec.ofNat 64 j) = _
      rw [nx, shift, shift, ag (by omega), ← shift, ← shift, ← nx]; exact w2 j hj
    · obtain ⟨p, hp, q⟩ := ps
      refine ⟨p, Eq.trans (readLE_congr 8 _ fun j hj => ?_) hp, q⟩
      show userMem (mach regs2 d true) (frame + BitVec.ofNat 64 576 + BitVec.ofNat 64 j) =
        u'.mem (frame + BitVec.ofNat 64 576 + BitVec.ofNat 64 j)
      rw [shift]; exact ag (by omega)
    · funext va
      show userMap (mach regs2 d true) va = userMap after va
      by_cases i : In va
      · exact (map_in good2 i).trans (map_in good1 i).symm
      · rw [map_out good2 fun x => i x.1]; exact (map_out good1 fun x => i x.1).symm
    · exact regs_entry vdso
  · have al : TagAlias (frame + 592#64) (0xab00000000000000#64 + (frame + 592#64)) := by unfold TagAlias; decide
    have u : untag (0xab00000000000000#64 + (frame + 592#64)) = untag (frame + 592#64) := by decide
    rw [mem_in good2 i592', u, ← mem_in good2 i592]; exact m0

end OSWitness.Standard.TaggedPage
end
