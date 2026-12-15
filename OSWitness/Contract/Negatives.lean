/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Output
/-!
# Non-vacuity of the generic clauses (DESIGN §13 A-F11)

Each lemma names a user-visible outcome that no `K` admits under a contract's laws. Shape lemmas
only. The env-effect negative is in `Deploy/Negatives`. Families whose content lives in OS rows (C4 signals, C6 threads, C8 exits) get their negatives
with those rows: `Linux/Calls/*Facts`.
-/
@[expose] public section
namespace OSWitness.Contract
open Sail ArmFull OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

variable {O : OSContract}

/-- C0: no resume lands outside EL0. -/
theorem resume_not_el1 (h : O.ResumeShape) {s : State} {k : O.K} {tid : O.Tid}
    (r : O.resumeInv s k tid) : s.regs.PSTATE.EL ≠ 1#2 := by
  rw [(h s k tid r).1.1]; decide

/-- C1/C3: a fault on an address outside every region is never resolved. -/
theorem fault_outside_not_resolved (h : O.FaultsByRegion) {ent : Entry} {k : O.K} {tid : O.Tid}
    {va : VA} {acc : AccessKind} (fa : faultAccess ent = some (va, acc))
    (none : O.space.region k va = none) : ¬ O.faults.classify ent k tid .resolved := by
  intro res
  have hal := (h ent k tid va acc fa).1 res
  cases acc <;> obtain ⟨r, hr, -⟩ := hal <;> simp [none] at hr

/-- C2 frame: no framed call changes X1. -/
theorem framed_keeps_x1 {K : Type} {e : CallEffect K} {u u' : UserSide} (h : e.Framed u u') :
    u'.regs.gpr 1 = u.regs.gpr 1 := by
  rw [h.1]; simp [Ret.regs]

/-- C2 template: `opaqueRead` never reports more bytes than the length argument. -/
theorem opaqueRead_not_over {K Tid : Type} {buf len : Fin 6} {fd : K → K → Prop}
    {i : CallInput K Tid} {e : CallEffect K} {u' : UserSide} {n : BitVec 64}
    (h : e.ret = .ok n) (over : (i.args len).toNat < n.toNat) :
    ¬ opaqueRead buf len fd i (.done e u') := by
  intro hr
  obtain ⟨e', u'', heq, -, -, -, hm⟩ := hr
  cases heq
  rw [h] at hm
  omega

/-- A-F4: an rseq update never changes X0. -/
theorem rseq_keeps_x0 {reg : Option RseqReg} {u u' : UserSide} (h : RseqUpdate reg u u') :
    u'.regs.gpr 0 = u.regs.gpr 0 := by
  unfold RseqUpdate at h
  split at h
  · rw [h]
  · obtain ⟨-, -, hr⟩ := h
    split at hr
    · split at hr <;> rw [hr]
    · rw [hr]

/-- R2: a blocked call that is not an output call never changes the output. -/
theorem block_keeps_output (h : O.StepsKeepOutput) {u : UserSide} {k : O.K} {tid : O.Tid}
    {key : BitVec 64} {o : EventOutcome O.K O.Tid} (c : O.CallOutcome u k tid (.block key) o) :
    O.KeepsOutput k o :=
  callOutcome_keeps h (by intro e u' he; cases he) c

/-- C2/R1: a seccomp kill never resumes. -/
theorem seccompKill_no_resume {u : UserSide} {k : O.K} {tid : O.Tid} {t : State} {tid' : O.Tid}
    {k' : O.K} (hk : O.calls.seccomp k (callNr u) (callArgs u) = .killProcess) :
    ¬ O.SvcEvent u k tid (.resume t tid' k') := by
  unfold OSContract.SvcEvent; rw [hk]; intro h; cases h

/-- A-F7 rely from guarantee: one EL0 cycle of a peer `tid' ≠ tid` that meets its guarantee is a
`PeerWrite` for `tid` (same registers and mappings for `tid`, memory as the peer left it). -/
theorem peerWrite_of_guarantee {real : Type} [SailReal real] {k : O.K} {tid tid' : O.Tid}
    (hne : tid' ≠ tid) (g : O.Guarantee real k tid') {s s' : State} (c : SailCycleV42 real s s')
    {u : UserSide} (hu : u.mem = userMem s) :
    O.PeerWrite k tid u { u with mem := userMem s' } := by
  refine ⟨rfl, rfl, fun va ne => ?_⟩
  rw [hu] at ne
  rcases g s s' c va ne with h | h
  · exact Or.inr ⟨tid', hne, h⟩
  · exact Or.inl h

/-- C5/E-2: a vvar update never writes a user-writable byte. -/
theorem vvar_not_writable (h : O.KernelRegionsVvar) {k : O.K} {va : VA}
    (hin : InBuffers (O.provided.kernelRegions k) va) :
    ∃ r, O.space.region k va = some r ∧ r.perms.write = false := by
  obtain ⟨r, hr, -, hw⟩ := (h k va).1 hin
  exact ⟨r, hr, hw⟩

/-- A-F7c: a thread never declares a location in another thread's footprint. -/
theorem declare_not_peer (h : O.FootprintsDisjoint) {k : O.K} {tid tid' : O.Tid}
    {bs : List Buffer} (own : ∀ va, InBuffers bs va → O.threads.footprint k tid va)
    (hne : tid' ≠ tid) {va : VA} (hin : InBuffers bs va) : ¬ O.threads.footprint k tid' va :=
  h.1 k tid tid' va (Ne.symm hne) (own va hin)

/-- C7: no launch state has BTYPE set. -/
theorem launch_btype (h : O.LaunchShape) {s : State} {k : O.K} {tid : O.Tid}
    (l : O.launch.init s k tid) : s.regs.PSTATE.BTYPE ≠ 1#2 := by
  rw [(h s k tid l).2.1]; decide

end OSWitness.Contract
end
