/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1EntryYProof
public import IsaWitness.ModelIface.Step.Export.UserMappedPage

/-! Local controls for the quiet profile. These exercise the predicates
and proof interface. No synthetic observation is claimed as a machine run. -/
@[expose] public noncomputable section
namespace OSWitness.Standard.EntryY.Controls
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.V1ProcessFrame (Source)
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Export.UserMappedPage (start start_mem start_get)
set_option autoImplicit false

variable {F : VA → Prop} {controls : State → Prop} {k l : LinuxK} {s t : State}
  {st : RunStep} {o : Source} {tid : Nat}

private def parkedState : State :=
  { (default : State) with regs :=
    { (default : ArmFull.Regs) with PSTATE := { (default : ArmFull.Regs).PSTATE with EL := 1#2 } } }

private def slot : LinuxK :=
  { v1QuietK 0 0 with saved := fun _ => some (userRegs parkedState), rseqReg := fun _ => none }

private def hold : RunStep :=
  ⟨0, false, .atomic (fun _ => False) (fun _ => False) (fun _ => False) none,
    parkedState, parkedState⟩

private theorem quiet : LinuxQuiet 0 (fun _ => True) slot (userSide parkedState) := by
  have h := linuxQuiet_nonvacuous 0 0 (userRegs parkedState) (userMap parkedState)
    (by
      intro i hi
      have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  exact ⟨h.handled, rfl, (fun _ he => nomatch he), (fun _ he => nomatch he), fun _ _ h => h⟩

/-- A genuine repark passes all the clauses even with an everywhere-false
EL0 control predicate. The work set here contains every address. -/
theorem repark {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    (real : Type) [SailReal real] (D : DeploymentConstraints (linuxOS vvar vdso fa)) :
    ∃ k st, Atomic vvar vdso fa real D id 0 (fun _ => True) (fun _ => False) k st .repark k := by
  have level : parkedState.regs.PSTATE.EL ≠ 0#2 := by change 1#2 ≠ 0#2; decide
  have rp : ReparkStep (linuxOS vvar vdso fa) id slot slot hold :=
    ⟨rfl, _, _, _, rfl, level, List.mem_singleton_self _, ⟨_, rfl⟩, rfl, rfl,
      fun _ h => h, fun _ h => h, fun _ h => h⟩
  refine ⟨slot, hold, establish (fun _ _ _ _ => trivial)
    ⟨rfl, .inr (.inr (.inr rp)), ?_⟩ rp trivial ?_ ?_ ?_ quiet ?_ trivial ?_⟩
  · intro _ _ _ _ e
    cases e
    rfl
  · unfold Config
    rw [ite_eq_right (show hold.pre.regs.PSTATE.EL ≠ 0#2 from level)]
    rfl
  · intro _ _ e
    cases e
  · intro _ e
    cases e
  · rintro _ _ _ ⟨_, e, _⟩
    cases e
  · exact fun h => (level h).elim

/-- The broader OS relation allows a different return value at a wake.
The interruption profile rejects that same source label. -/
theorem changed_wake (a : UserRegs) (v : VA) (ne : v ≠ a.gpr 0)
    (F : VA → Prop) (C : LinuxK → State → Prop) (k : LinuxK) (st : RunStep) (l : LinuxK) :
    ∃ b, WakeRegs a b ∧ ¬ Restores F C k st (.wake a b) l := by
  refine ⟨_, .inr (.inl ⟨v, rfl⟩), ?_⟩
  intro h
  exact ne (congrArg (fun r : UserRegs => r.gpr 0) (h.wake _ _ rfl).1.symm)

theorem stale_slot (ne : s.regs.PSTATE.EL ≠ 0#2) (bad : k.saved tid ≠ some (userRegs s)) :
    ¬ Config F tid controls k s := fun h => bad (parked_of_config h ne)

theorem lost_backing {v : VA} (hv : F v) (absent : userMem t v = none)
    (bad : k.stored v ≠ l.stored v) : ¬ Same F k t l t := by
  intro h
  have eq := h.bytes v hv
  change (userMem t v <|> k.stored v) = (userMem t v <|> l.stored v) at eq
  rw [absent] at eq
  exact bad eq

theorem bad_controls (level : st.post.regs.PSTATE.EL = 0#2) (bad : ¬ controls st.post) :
    ¬ Restores F (Config F tid controls) k st o l := by
  intro h
  have c := h.config
  rw [Config, ite_eq_left level] at c
  exact bad c.1

theorem foreign_alias {v w : VA} {p : Nat} (target : F v ∨ F w)
    (wr : IsaWitness.Std.Leak.el0WritePA? s v = some p)
    (low : w.getLsbD 55 = false) (observed : translated s w p) (foreign : ¬ TagAlias v w) :
    ¬ AccessOK F k s := fun h => foreign (h.aliases v w p target wr low observed)

theorem stale_fetch {v : VA} {p : Nat} (target : F v) (fetch : el0FetchPA? s v = some p)
    (bad : logicalByte k s v ≠ s.mem.get? p) :
    ¬ AccessOK F k s := fun h => bad (h.ram v p target (.inr (.inr fetch))).2.1

def changed : State := { start with mem := start.mem.insert 0x20000 1 }

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem observed : translated start 0 0x20000 := by
  left
  unfold el0ReadPA?
  rw [start_mem]
  decide +kernel

/-- A transient change at the actual handoff is charged even if later
undone. Moving that change to the OS part alone incurs no charge. -/
theorem observation_cut :
    let a : RunStep := ⟨0, false, .atomic (fun _ => False) (fun _ => False)
      (fun _ => False) none, start, start⟩
    delta a (.entry changed) 0 ∧ ¬ delta { a with post := changed } (.entry start) 0 ∧
      ¬ delta { a with post := changed } .environment 0 := by
  refine ⟨⟨rfl, 0x20000, observed, ?_⟩, ?_, fun h => h.2⟩
  · change start.mem.get? 0x20000 ≠ changed.mem.get? 0x20000
    rw [start_get]
    simp only [changed, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert,
      beq_self_eq_true, ite_true]
    decide +kernel
  · rintro ⟨_, p, _, ne⟩
    exact ne rfl

end OSWitness.Standard.EntryY.Controls
end
