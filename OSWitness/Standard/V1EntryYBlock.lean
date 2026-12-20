/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1EntryYFrame

/-! The blocking branch of a quiet interrupt saves the actual user
continuation. This is distinct from restoring it unchanged on wake. -/
public section
namespace OSWitness.Standard.EntryY
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false

variable {O : OSContract} {F : VA → Prop} {i : O.Tid} {Q : O.K → UserSide → Prop}

private theorem noDeliveryBlock {k l : O.K} {u : UserSide} {sig : Signal} {forced : Bool}
    (laws : QuietLaws O i F Q) (q : Q k u)
    (active : forced = true ∨ O.Deliverable k i sig)
    (h : O.Deliver u k i sig forced (.block l)) : False := by
  rcases laws.deliver k u sig forced _ q active h with ⟨_, e⟩ | ⟨_, _, e, _⟩ <;> cases e

private theorem noReturnBlock {k l : O.K} {u : UserSide}
    (laws : QuietLaws O i F Q) (q : Q k u) (h : O.ReturnAs u k i (.block l)) : False := by
  rcases h with ⟨_, _, _, _, e⟩ | ⟨sig, a, d⟩
  · cases e
  · exact noDeliveryBlock laws q (.inr a) d

private theorem saves {k l : O.K} {u : UserSide}
    (laws : QuietLaws O i F Q) (q : Q k u)
    (h : O.ReturnToUser u k i (.block l)) : l = O.threads.save k i u.regs := by
  rcases h with r | e | ⟨j, _, ne, mem, _⟩
  · exact (noReturnBlock laws q r).elim
  · cases e
    rfl
  · exact (ne (laws.noPeer k u _ j q mem)).elim

private theorem eventSave {k l : O.K} {s t : State}
    (laws : QuietLaws O i F Q) (q : Q k (userSide t))
    (svc : ¬ SvcEntry s t) (emu : ¬ O.faults.classify (entryOf s t) k i .emulated)
    (h : O.Event s t k i (.block l)) :
    ∃ m, l = O.threads.save m i (userRegs t) := by
  have silent : ∀ u m, O.faults.silent (userSide t) k i u m →
      O.ReturnToUser u m i (.block l) → ∃ m, l = O.threads.save m i (userRegs t) := by
    intro u m hs hr
    obtain ⟨view, quiet⟩ := laws.silent _ _ _ _ q hs
    exact ⟨m, (saves laws quiet hr).trans (congrArg (O.threads.save m i) view.1)⟩
  rcases h with ⟨_, _, e⟩ | ev
  · cases e
  split at ev
  · rename_i sync
    rw [ite_eq_right (fun ec => svc ⟨sync, ec⟩)] at ev
    obtain ⟨cls, hc, h⟩ := ev
    cases cls with
    | resolved =>
      obtain ⟨m, u, resolve, regs, region, bytes, hr⟩ := h
      have quiet := laws.resolve _ _ _ _ _ q resolve regs region bytes
      exact ⟨m, (saves laws quiet hr).trans (congrArg (O.threads.save m i) regs)⟩
    | emulated => exact (emu hc).elim
    | unresolved sig => exact (noDeliveryBlock laws q (.inl rfl) h).elim
    | silent =>
      obtain ⟨u, m, hs, hr⟩ := h
      exact silent u m hs hr
  · obtain ⟨cls, _, h⟩ := ev
    cases cls with
    | resolved | emulated => exact h.elim
    | unresolved sig => exact (noDeliveryBlock laws q (.inl rfl) h).elim
    | silent =>
      obtain ⟨u, m, hs, hr⟩ := h
      exact silent u m hs hr

theorem saved_entry {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {s t : State} {k l : LinuxK} {tid : Nat} (q : LinuxQuiet tid F k (userSide t))
    (svc : ¬ SvcEntry s t)
    (emu : ¬ (linuxOS vvar vdso fa).faults.classify (entryOf s t) k tid .emulated)
    (ev : (linuxOS vvar vdso fa).Event s t k tid (.block l)) :
    l.saved tid = some (userRegs t) := by
  obtain ⟨m, rfl⟩ := eventSave (linuxQuietLaws_spine vvar vdso fa tid F) q svc emu ev
  change (if tid = tid then some (userRegs t) else m.saved tid) = _
  rw [ite_eq_left rfl]

end OSWitness.Standard.EntryY
end
