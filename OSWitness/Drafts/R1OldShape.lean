/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Resume
public import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2a
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.Copy.Part1
public import IsaWitness.Release.Export.SveV1.Step
/-!
# R1 test (D1654; not trusted): the pre-D1654 resume shape made `Laws` unsatisfiable

Before D1654, `ReturnAs` and `DeliverCore` admitted any resume state with the right `userSide`. This
file keeps that old shape as `OldReturnAs` and `OldDeliverStep`, and proves that a resume admitted that
way is `FreeResume`, which no contract satisfying `Laws` allows (`not_laws_of_freeResume`). The new
shape requires `O.resumeInv` (Contract/Resume.lean `OSContract.resumesNamed_holds`).

Every resume outcome in the old spine was admitted as `∃ t, userSide t = … ∧ o = .resume t …`, which
fixes only the user view of `t`: ReturnAs at Event.lean:96 and DeliverCore at Event.lean:71. The PAC
key registers are not in the user view. `bumpKey t` (APIAKeyHi_EL1 inverted) has the same user side
as `t` (`userSide_bumpKey`), by IsaWitness C2a: the EL0 translation configuration depends only on
`translationControlLocs`. Its keys still differ (`pacKeys_bumpKey_ne`). `ResumesNamed` puts both
states in `resumeInv`, so `ResumeKeys` makes their keys equal: a contradiction.
-/
open IsaWitness.Std (State)
open IsaWitness.Std IsaWitness.Std.ArchFacts
open IsaWitness.Std.Translate (cfgAt memOf)
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

@[expose] public section
namespace OSWitness.Drafts.R1

/-- IsaWitness's proved Step supplier (C2a needs it). -/
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

/-- The register file with every 64-bit bank register set to the inverted APIAKeyHi_EL1. -/
noncomputable def keyDonor (t : State) : ArmFull.Regs :=
  { t.regs with bank_BitVec_64 := fun _ => ~~~ (t.regs.bank_BitVec_64 .APIAKeyHi_EL1) }

/-- `t` with APIAKeyHi_EL1 inverted; nothing else changes. -/
noncomputable def bumpKey (t : State) : State :=
  { t with regs := (Loc.bBitVec_64 .APIAKeyHi_EL1).copy (keyDonor t) t.regs }

theorem cfgAt_bumpKey (t : State) (va : BitVec 64) : cfgAt (bumpKey t) va = cfgAt t va := by
  apply cfgAtControlLocal
  intro l hl
  have hall : translationControlLocs.all (fun l => (Loc.bBitVec_64 .APIAKeyHi_EL1).overlaps l == false) = true := by
    decide +kernel
  have hov : ∀ l ∈ translationControlLocs, (Loc.bBitVec_64 .APIAKeyHi_EL1).overlaps l = false := by
    intro l hl; simpa using List.all_eq_true.1 hall l hl
  exact Loc.copy_frame_c11 _ l (hov l hl) _ _ l (List.mem_singleton_self l)

theorem userSide_bumpKey (t : State) : userSide (bumpKey t) = userSide t := by
  have hc : ∀ va, cfgAt (bumpKey t) va = cfgAt t va := cfgAt_bumpKey t
  have hm : memOf (bumpKey t) = memOf t := rfl
  have hmem : (bumpKey t).mem = t.mem := rfl
  have hr : Machine.userRegs (bumpKey t) = Machine.userRegs t := by
    simp [Machine.userRegs, UserView.projRegs, UserView.spsrAt, UserView.elrAt, bumpKey, keyDonor,
      Loc.copy, Sail.ConcurrencyInterfaceV1.RegMap.set]
  have hmap : Machine.userMap (bumpKey t) = Machine.userMap t := by
    funext va
    simp only [Machine.userMap, Machine.readTranslation, Machine.fetchTranslation,
      Translate.el0ReadPA?, Translate.el0Write?, Translate.el0FetchPA?, hc, hm]
  have hmem' : Machine.userMem (bumpKey t) = Machine.userMem t := by
    funext va
    simp only [Machine.userMem, Translate.el0ReadByte?, hc, hm, hmem]
  simp only [userSide, hr, hmap, hmem']

theorem pacKeys_bumpKey_ne (t : State) : pacKeysOf (bumpKey t) ≠ pacKeysOf t := by
  intro h
  have h1 := congrArg (fun p => p.apia.getLsbD 64) h
  simp only [pacKeysOf] at h1
  simp only [BitVec.getLsbD_append] at h1
  simp [bumpKey, keyDonor, Loc.copy, Sail.ConcurrencyInterfaceV1.RegMap.set] at h1

variable {O : OSContract}

/-- A resume outcome is *free* when every state with the same user side is also admitted. -/
def FreeResume (O : OSContract) (s t : State) (k : O.K) (tid : O.Tid) (r : State) (tid' : O.Tid)
    (k' : O.K) : Prop :=
  ∀ r', userSide r' = userSide r → O.Event s t k tid (.resume r' tid' k')

/-- R1: `Laws` rules out every free resume. -/
theorem not_laws_of_freeResume {s t : State} {k : O.K} {tid : O.Tid} {r : State} {tid' : O.Tid}
    {k' : O.K} (h : FreeResume O s t k tid r tid' k') : ¬ O.Laws := by
  intro L
  have k1 := L.resumeKeys _ _ _ (L.resumesNamed _ _ _ _ _ _ _ (h r rfl))
  have k2 := L.resumeKeys _ _ _ (L.resumesNamed _ _ _ _ _ _ _ (h (bumpKey r) (userSide_bumpKey r)))
  exact pacKeys_bumpKey_ne r (k2.trans k1.symm)

/-- The pre-D1654 `ReturnAs` resume branch (Event.lean:96 before the re-freeze). -/
def OldReturnAs (O : OSContract) (u : UserSide) (k : O.K) (tid : O.Tid)
    (o : EventOutcome O.K O.Tid) : Prop :=
  (∀ sig, ¬ O.Deliverable k tid sig) ∧ ∃ t, userSide t = u ∧ o = .resume t tid k

/-- The pre-D1654 delivery step of `DeliverCore` (Event.lean:71 before the re-freeze). -/
def OldDeliverStep (O : OSContract) (u : UserSide) (k : O.K) (tid : O.Tid) (sig : Signal)
    (o : EventOutcome O.K O.Tid) : Prop :=
  ∃ t k', O.signals.deliver u k tid sig (userSide t) k' ∧ o = .resume t tid k'

/-- Old shape: an event that admits every `OldReturnAs` outcome has a free resume. -/
theorem freeResume_of_oldReturnAs {s t : State} {k : O.K} {tid : O.Tid} {u : UserSide} {r : State}
    (hE : ∀ o, OldReturnAs O u k tid o → O.Event s t k tid o)
    (hq : ∀ sig, ¬ O.Deliverable k tid sig) (hr : userSide r = u) :
    FreeResume O s t k tid r tid k :=
  fun r' h => hE _ ⟨hq, r', h.trans hr, rfl⟩

/-- Old shape: an event that admits every `OldDeliverStep` outcome has a free resume. -/
theorem freeResume_of_oldDeliverStep {s t : State} {k k' : O.K} {tid : O.Tid} {u : UserSide}
    {sig : Signal} {r : State}
    (hE : ∀ o, OldDeliverStep O u k tid sig o → O.Event s t k tid o)
    (hd : O.signals.deliver u k tid sig (userSide r) k') :
    FreeResume O s t k tid r tid k' :=
  fun r' h => hE _ ⟨r', k', h ▸ hd, rfl⟩

/-- New shape: every resume an event admits satisfies `resumeInv`, so a free resume needs
`resumeInv` at `bumpKey r` too. With `ResumeKeys` that is impossible: under `Laws`, no resume is
free. -/
theorem freeResume_resumeInv_bumpKey {s t : State} {k : O.K} {tid : O.Tid} {r : State}
    {tid' : O.Tid} {k' : O.K} (h : FreeResume O s t k tid r tid' k') :
    O.resumeInv (bumpKey r) k' tid' :=
  O.resumesNamed_holds _ _ _ _ _ _ _ (h _ (userSide_bumpKey r))

end OSWitness.Drafts.R1
end
