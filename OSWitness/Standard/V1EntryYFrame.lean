/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1EntryY
public import OSWitness.Standard.V1CallLinuxA
public import OSWitness.Standard.V1RseqIso
public import OSWitness.Linux.VdsoFacts

/-! Preservation from the Linux quiet laws at the actual source. No
post-state view equality is required as an input. In the block case the
post-state really is the entry state. The intermediate user side in
QuietOutcome' need not be this view. -/
@[expose] public noncomputable section
namespace OSWitness.Standard.EntryY
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.V1ProcessFrame (Source Local)
open OSWitness.Standard.V1RseqIso
open IsaWitness.Std (State)
set_option autoImplicit false

variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {real : Type} [SailReal real] {D : DeploymentConstraints (linuxOS vvar vdso fa)}
  {tidOf : Nat → Nat} {tid : Nat} {F : VA → Prop} {s t : State}
  {k l : LinuxK} {st : RunStep} {o : Source}

def Away (F : VA → Prop) (k : LinuxK) : Prop :=
  ∀ v, F v → ∀ w, VvarByte k w → ¬ TagAlias w v

theorem same_of_view (h : ViewKept (linuxOS vvar vdso fa) F k (userSide s) l (userSide t)) :
    Same F k s l t :=
  ⟨h.1.symm, fun v hv => (h.2.2 v hv).symm⟩

theorem same_refl (F : VA → Prop) (k : LinuxK) (s : State) : Same F k s k s :=
  ⟨rfl, fun _ _ => rfl⟩

theorem same_env (env : EnvStepSC (linuxOS vvar vdso fa) k tid (userSide s) l (userSide t))
    (regs : t.regs = s.regs) (q : LinuxQuiet tid F k (userSide s)) (away : Away F k) :
    Same F k s l t := by
  have lift : ∀ v, (userSide t).mem v = (userSide s).mem v → logicalByte k s v = logicalByte k t v := by
    intro v e
    change ((userSide s).mem v <|> k.stored v) = ((userSide t).mem v <|> k.stored v)
    rw [e]
  constructor
  · simp only [userRegs, IsaWitness.Std.UserView.projRegs, regs]
  intro v hv
  rcases env with ⟨eq, h⟩ | ⟨eq, h⟩ | h | h | ⟨eq, h⟩ | ⟨⟨_, _, _, _, _, _, eq⟩, h⟩
  rotate_right
  · subst eq
    exact lift v (congrFun (congrArg UserSide.mem h) v)
  · subst l
    have frame := h.2.2.1
    change MemConfinedT ((provided vvar).kernelRegions k) (userSide s).mem (userSide t).mem at frame
    rw [provided_kernelRegions] at frame
    apply lift
    exact frame v fun ⟨w, hw, eq⟩ => away v hv w ((inBuffers_vvarBytes k w).mp hw) eq
  · subst l
    exact lift v (congrFun h.2.1 v)
  · exact (h.2.2.2.1 v).symm
  · exact ((h.2.2.2.2 v).resolve_right fun hz => q.lazy v hv hz.1).symm
  · subst l
    apply lift
    change RseqUpdate (linuxRseqOf k tid) _ _ at h
    cases reg : k.rseqReg tid with
    | none =>
      simp only [linuxRseqOf, reg, Option.map_none, RseqUpdate] at h
      rw [h]
    | some r =>
      simp only [linuxRseqOf, reg, Option.map_some] at h
      exact h.1 v ((q.rseq r reg).2 v hv)

theorem iso_env (env : EnvStepSC (linuxOS vvar vdso fa) k tid (userSide s) l (userSide t)) :
    IsoFields k l := by
  rcases env with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨⟨_, _, rfl, _⟩, _⟩ |
      ⟨⟨_, _, rfl, _⟩, _⟩ | ⟨rfl, _⟩ | ⟨⟨_, _, _, _, _, _, rfl⟩, _⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Only the fallback for absent bytes is needed at an actual block. -/
def Backing (F : VA → Prop) (k l : LinuxK) (t : State) : Prop :=
  ∀ v, F v → userMem t v = none → l.stored v = k.stored v

theorem same_block (h : Backing F k l t) : Same F k t l t := by
  refine ⟨rfl, fun v hv => ?_⟩
  change (userMem t v <|> k.stored v) = (userMem t v <|> l.stored v)
  cases e : userMem t v with
  | none => rw [h v hv e]
  | some _ => rfl

theorem same_resume (q : LinuxQuiet tid F k (userSide t))
    (svc : ¬ SvcEntry st.pre t)
    (emu : ¬ (linuxOS vvar vdso fa).faults.classify (entryOf st.pre t) k tid .emulated)
    (ev : (linuxOS vvar vdso fa).Event st.pre t k tid (.resume st.post tid l)) :
    Same F k t l st.post ∧ LinuxQuiet tid F l (userSide st.post) := by
  have out := event_quiet (linuxQuietLaws_spine vvar vdso fa tid F) q
    (fun sync ec => svc ⟨sync, ec⟩) emu ev
  rcases out with ⟨_, e⟩ | ⟨_, _, e, _⟩ | ⟨_, _, e, kept, quiet⟩
  · cases e
  · cases e
  cases e
  exact ⟨same_of_view kept, quiet⟩

theorem same_wake (q : LinuxQuiet tid F k (userSide s))
    (ev : (linuxOS vvar vdso fa).ReturnAs (userSide s) k tid (.resume t tid l)) :
    Same F k s l t ∧ LinuxQuiet tid F l (userSide t) := by
  have out := returnAs_quiet (linuxQuietLaws_spine vvar vdso fa tid F) q ev
  rcases out with ⟨_, e⟩ | ⟨_, e, _⟩ | ⟨_, _, e, kept, quiet⟩
  · cases e
  · cases e
  cases e
  exact ⟨same_of_view kept, quiet⟩

end OSWitness.Standard.EntryY
end
