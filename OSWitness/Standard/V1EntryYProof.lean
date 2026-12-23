/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.ArrivalView
public import OSWitness.Standard.V1EntryYBlock
public import OSWitness.Contract.Resume

/-! Sufficient conditions for the entry contract, separating the Linux
facts from host and continuation obligations. -/
public section
namespace OSWitness.Standard.EntryY
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.V1ProcessFrame (Source Local)
open OSWitness.Standard.V1RseqIso
open IsaWitness.Std (State)
set_option autoImplicit false

variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {real : Type} [SailReal real] {D : DeploymentConstraints (linuxOS vvar vdso fa)}
  {tidOf : Nat → Nat} {main : Nat} {F : VA → Prop} {controls : State → Prop}
  {k l : LinuxK} {st : RunStep} {o : Source}

@[expose] def Parked (i : Nat) (k : LinuxK) (s : State) : Prop :=
  s.regs.PSTATE.EL ≠ 0#2 → k.saved i = some (userRegs s)

theorem parked_of_config {i : Nat} {s : State} (c : Config F i controls k s) :
    Parked i k s := by
  intro ne
  rw [Config, ite_eq_right ne] at c
  exact c

theorem wake_eq (src : Local vvar vdso fa real D tidOf k l st o)
    (saved : Parked (tidOf st.n) k st.pre)
    (unchanged : ∀ a b, o = .wake a b → a = b) :
    ∀ a b, o = .wake a b → a = b ∧ a = userRegs st.pre := by
  intro a b e
  subst o
  obtain ⟨_, ne, slot, _⟩ := src
  exact ⟨unchanged _ _ rfl, Option.some.inj (slot.symm.trans (saved ne))⟩

theorem frame (src : Local vvar vdso fa real D tidOf k l st o)
    (kind : Interrupt vvar vdso fa tidOf k st o)
    (saved : Parked (tidOf st.n) k st.pre)
    (wake : ∀ a b, o = .wake a b → a = b ∧ a = userRegs st.pre)
    (back : ∀ t, o = .entry t → st.post = t → Backing F k l t)
    (q : LinuxQuiet (tidOf st.n) F k (userSide (handoffState st o)))
    (away : Away F k) :
    Same F k (handoffState st o) l st.post ∧ IsoFields k l ∧ Parked (tidOf st.n) l st.post := by
  cases o with
  | user => exact False.elim kind
  | environment =>
    rcases src with ⟨_, regs, slot, _, env, _⟩ | ⟨_, rfl, arr, _⟩
    · refine ⟨same_env env regs q away, iso_env env, ?_⟩
      intro ne
      rw [slot, saved (by rw [← regs]; exact ne)]
      simp only [userRegs, IsaWitness.Std.UserView.projRegs, regs]
    · refine ⟨⟨arr.userRegs.symm, fun v _ => ?_⟩, isoFields_refl _, fun ne => ?_⟩
      · change OSWitness.Linux.space.content _ (userSide st.pre) v =
          OSWitness.Linux.space.content _ (userSide st.post) v
        rw [arr.userSide]
      · rw [arr.userRegs]
        exact saved (by rw [← arr.el]; exact ne)
  | repark =>
    obtain ⟨_, _, _, _, _, _, _, _, eq, post, _⟩ := src
    subst l
    change Same F k st.pre k st.post ∧ _
    rw [post]
    exact ⟨same_refl _ _ _, isoFields_refl _, saved⟩
  | wake a b =>
    obtain ⟨_, _, _, _, ev, _⟩ := src
    obtain ⟨ab, ar⟩ := wake a b rfl
    rw [← ab, ar] at ev
    have level : st.post.regs.PSTATE.EL = 0#2 := (returnAs_resume ev).1.1
    exact ⟨(same_wake (s := st.pre) q ev).1, linuxOS_returnAs_resume_iso ev,
      fun ne => (ne level).elim⟩
  | entry t =>
    obtain ⟨_, _, ev, _⟩ := src
    obtain ⟨svc, emu⟩ := kind
    have ns : (entryOf st.pre t).kind = .sync → (entryOf st.pre t).ec ≠ 0x15#6 :=
      fun sync ec => svc ⟨sync, ec⟩
    rcases ev with ev | ⟨ev, post⟩
    · have level : st.post.regs.PSTATE.EL = 0#2 := (event_resume ev).1.1
      exact ⟨(same_resume (st := st) q svc emu ev).1, linuxOS_event_resume_iso ns ev,
        fun ne => (ne level).elim⟩
    · have bytes := same_block (back t rfl post)
      have slot := saved_entry q svc emu ev
      change Same F k t l st.post ∧ _
      rw [post]
      exact ⟨bytes, linuxOS_event_block_iso ns ev, fun _ => slot⟩

/-- The only extra post-state machine obligation is at EL0. In particular
a block does not demand EL0 residency, controls or access consistency. -/
theorem establish (closed : Closed F)
    (action : SealStep.AtomicAction vvar vdso fa real D tidOf main k l st)
    (src : Local vvar vdso fa real D tidOf k l st o)
    (kind : Interrupt vvar vdso fa tidOf k st o)
    (before : Config F (tidOf main) controls k st.pre)
    (unchanged : ∀ a b, o = .wake a b → a = b)
    (back : ∀ t, o = .entry t → st.post = t → Backing F k l t)
    (q : LinuxQuiet (tidOf st.n) F k (userSide (handoffState st o)))
    (away : Away F k)
    (returned : ReturnedBy real st o)
    (after : st.post.regs.PSTATE.EL = 0#2 → controls st.post ∧ AccessOK F l st.post) :
    Atomic vvar vdso fa real D tidOf main F controls k st o l := by
  have saved := parked_of_config before
  rw [← action.1] at saved
  have wake := wake_eq src saved unchanged
  obtain ⟨keep, iso, parked⟩ := frame src kind saved wake back q away
  refine ⟨closed, action, src, kind, fun v _ => congrFun iso.2.1 v, returned,
    keep, wake, ?_⟩
  unfold Config
  split
  · exact after (by assumption)
  · rw [← action.1]
    exact parked (by assumption)

/-- The mask-based closure used by the caller is closed under the Linux
top-byte relation, including when the original address is itself tagged. -/
theorem closed_mask (P : VA → Prop) :
    Closed (fun v => ∃ y, P y ∧ v &&& 0x00ffffffffffffff#64 = y &&& 0x00ffffffffffffff#64) := by
  rintro v w ⟨y, hy, eq⟩ alias
  refine ⟨y, hy, Eq.trans ?_ eq⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_and]
  change w.toNat &&& (2 ^ 56 - 1) = v.toNat &&& (2 ^ 56 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  exact Eq.symm alias

variable {G : VA → Prop} {weaker : State → Prop} {s : State}

theorem AccessOK.restrict (a : AccessOK F k s) (sub : ∀ v, G v → F v) :
    AccessOK G k s where
  read v p h := a.read v p (sub v h)
  fetch v p h := a.fetch v p (sub v h)
  write v p h := a.write v p (sub v h)
  ram v p h := a.ram v p (sub v h)
  aliases v w p h := a.aliases v w p (h.imp (sub v) (sub w))
  tags v w p q h := a.tags v w p q (sub v h)
  tables := a.tables

/-- A caller may discharge a different callee contract on the very same
edge by covering its work set and providing the callee's controls. -/
theorem Atomic.restrict (a : Atomic vvar vdso fa real D tidOf main F controls k st o l)
    (closed : Closed G) (sub : ∀ v, G v → F v)
    (provide : st.post.regs.PSTATE.EL = 0#2 → controls st.post → weaker st.post) :
    Atomic vvar vdso fa real D tidOf main G weaker k st o l := by
  have keep := a.restores.kept
  refine ⟨closed, a.action, a.source, a.interrupt, fun v h => a.regions v (sub v h),
    a.returned, ⟨keep.regs, fun v h => keep.bytes v (sub v h)⟩, a.restores.wake, ?_⟩
  have c := a.restores.config
  unfold Config at c ⊢
  split at c <;> rename_i level
  · rw [ite_eq_left level]
    exact ⟨provide level c.1, c.2.restrict sub⟩
  · rw [ite_eq_right level]
    exact c

end OSWitness.Standard.EntryY
end
