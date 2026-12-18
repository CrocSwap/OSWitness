/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Laws
public import OSWitness.Contract.Event
/-!
# Clause family B7. Observation: what the OS contributes to constant-time observations (D1622)

Additive. Design: `docs/B7-OBSERVATION-DESIGN.md`. Every theorem here follows from the spine's existing
laws and the event definition; nothing adds a premise.

* `ObsEqResult`: two call results look the same to a CT observer at the user boundary. They have the same
  return, write set, map edits and kernel state, and the same bytes in the written buffers; or the same
  block key; or the same restart kind, restart writes and bytes; or the same termination. Interrupt timing,
  residency and scheduling are outside the view (12-04 layer model).
* Kernel noninterference (`rows_noninterference`): if two call inputs agree on everything except user memory
  outside the row's declared reads, the outcome sets are equal under `ObsEqResult`. Secret bytes the row
  does not read cannot influence what the kernel does. This is possibilistic, derived from `RowReadsDeclared`.
* DIT/SSBS (`callOutcome_done_keeps_dit_ssbs`, `callOutcome_restart_keeps_dit_ssbs`): a completed or
  interrupted call returns with the thread's PSTATE.DIT and PSTATE.SSBS. The frame keeps every register
  except X0.
* CT2, the OS half (`callOutcome_done_mem_confined`, `row_writes_declared`): the kernel writes user memory
  only in the result's writes (up to residency), and those lie in the call's declared writes, a function of
  the arguments only.
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
set_option autoImplicit false

/-! ## The observer -/

/-- Two call results are indistinguishable at the user boundary. -/
def ObsEqResult {K : Type} : CallResult K → CallResult K → Prop
  | .done e u, .done e' u' => e = e' ∧ ∀ va, InBuffers e.writes va → u'.mem va = u.mem va
  | .block key, .block key' => key = key'
  | .restart kind ws u, .restart kind' ws' u' =>
      kind = kind' ∧ ws = ws' ∧ ∀ va, InBuffers ws va → u'.mem va = u.mem va
  | .terminal t, .terminal t' => t = t'
  | _, _ => False

theorem ObsEqResult.symm {K : Type} {r r' : CallResult K} (h : ObsEqResult r r') :
    ObsEqResult r' r := by
  cases r <;> cases r' <;> simp only [ObsEqResult] at h ⊢
  · obtain ⟨rfl, hb⟩ := h
    exact ⟨rfl, fun va hva => (hb va hva).symm⟩
  · exact h.symm
  · obtain ⟨rfl, rfl, hb⟩ := h
    exact ⟨rfl, rfl, fun va hva => (hb va hva).symm⟩
  · exact h.symm

/-- `SameOutside` is symmetric: the declared reads are a function of the (equal) arguments. -/
theorem SameOutside.symm {K Tid : Type} {bs : List Buffer} {i i' : CallInput K Tid}
    (h : SameOutside bs i i') : SameOutside bs i' i :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm,
    fun va hva => (h.2.2.2.2.2 va hva).symm⟩

/-! ## Kernel noninterference -/

variable (O : OSContract)

/-- Every result of a row on `i` has an observably equal result on any `i'` that differs from `i`
only in user memory outside the row's declared reads. -/
theorem rows_noninterference (L : O.Laws) (n : Nat) (row : CallRow O.K O.Tid)
    (hrow : O.calls.row n = some row) (i i' : CallInput O.K O.Tid)
    (hs : SameOutside (O.calls.readsOf n i.args) i i') (r : CallResult O.K) (hr : row i r) :
    ∃ r', row i' r' ∧ ObsEqResult r r' := by
  have L' := L.rowReadsDeclared n row hrow i i' hs
  cases r with
  | done e u =>
    obtain ⟨u'', h, hb⟩ := L'.1 e u hr
    exact ⟨.done e u'', h, rfl, hb⟩
  | block key => exact ⟨.block key, L'.2.1 key hr, rfl⟩
  | restart kind ws u =>
    obtain ⟨u'', h, hb⟩ := L'.2.2.1 kind ws u hr
    exact ⟨.restart kind ws u'', h, rfl, rfl, hb⟩
  | terminal t => exact ⟨.terminal t, L'.2.2.2 t hr, rfl⟩

/-- The two-sided form: the result sets of `i` and `i'` match observably in both directions. -/
theorem rows_noninterference_iff (L : O.Laws) (n : Nat) (row : CallRow O.K O.Tid)
    (hrow : O.calls.row n = some row) (i i' : CallInput O.K O.Tid)
    (hs : SameOutside (O.calls.readsOf n i.args) i i') :
    (∀ r, row i r → ∃ r', row i' r' ∧ ObsEqResult r r') ∧
      (∀ r', row i' r' → ∃ r, row i r ∧ ObsEqResult r' r) := by
  refine ⟨rows_noninterference O L n row hrow i i' hs, fun r' hr' => ?_⟩
  have hs' : SameOutside (O.calls.readsOf n i'.args) i' i := by
    rw [hs.1]; exact hs.symm
  exact rows_noninterference O L n row hrow i' i hs' r' hr'

/-! ## DIT and SSBS -/

theorem Ret.regs_dit (r : Ret) (u : UserRegs) : (r.regs u).dit = u.dit := rfl
theorem Ret.regs_ssbs (r : Ret) (u : UserRegs) : (r.regs u).ssbs = u.ssbs := rfl

/-- A strictly framed completed call keeps PSTATE.DIT and PSTATE.SSBS. -/
theorem framed_keeps_dit_ssbs {K : Type} {e : CallEffect K} {u u' : UserSide}
    (h : e.Framed u u') : u'.regs.dit = u.regs.dit ∧ u'.regs.ssbs = u.regs.ssbs := by
  rw [CallEffect.framed_regs h]; exact ⟨rfl, rfl⟩

/-- The permissive frame (F-B7-1, D1654): DIT is always kept; SSBS is the effect's `ssbs` if it
sets one, else kept. -/
theorem framedSsbs_dit_ssbs {K : Type} {e : CallEffect K} {u u' : UserSide}
    (h : e.FramedSsbs u u') :
    u'.regs.dit = u.regs.dit ∧ u'.regs.ssbs = e.ssbs.getD u.regs.ssbs := by
  rw [h.1]; exact ⟨rfl, rfl⟩

/-- A completed call keeps DIT, whatever its row (no call edits DIT). -/
theorem callOutcome_done_keeps_dit {u : UserSide} {k : O.K} {tid : O.Tid}
    {e : CallEffect O.K} {u' : UserSide} {o : EventOutcome O.K O.Tid}
    (c : O.CallOutcome u k tid (.done e u') o) : u'.regs.dit = u.regs.dit :=
  (framedSsbs_dit_ssbs c.1).1

/-- A completed call's SSBS is its effect's `ssbs` edit, else kept. -/
theorem callOutcome_done_ssbs {u : UserSide} {k : O.K} {tid : O.Tid}
    {e : CallEffect O.K} {u' : UserSide} {o : EventOutcome O.K O.Tid}
    (c : O.CallOutcome u k tid (.done e u') o) : u'.regs.ssbs = e.ssbs.getD u.regs.ssbs :=
  (framedSsbs_dit_ssbs c.1).2

/-- A completed call whose effect sets no SSBS keeps DIT and SSBS. Every row that says the strict
`Framed` gives `e.ssbs = none` (on Linux: all but the `prctl` option-53 branch). -/
theorem callOutcome_done_keeps_dit_ssbs {u : UserSide} {k : O.K} {tid : O.Tid}
    {e : CallEffect O.K} {u' : UserSide} {o : EventOutcome O.K O.Tid}
    (c : O.CallOutcome u k tid (.done e u') o) (hs : e.ssbs = none) :
    u'.regs.dit = u.regs.dit ∧ u'.regs.ssbs = u.regs.ssbs := by
  have h := framedSsbs_dit_ssbs c.1
  rw [hs] at h
  exact h

theorem callOutcome_restart_keeps_dit_ssbs {u : UserSide} {k : O.K} {tid : O.Tid}
    {kind : RestartKind} {ws : List Buffer} {u' : UserSide} {o : EventOutcome O.K O.Tid}
    (c : O.CallOutcome u k tid (.restart kind ws u') o) :
    u'.regs.dit = u.regs.dit ∧ u'.regs.ssbs = u.regs.ssbs := by
  rw [c.1]; exact ⟨rfl, rfl⟩

/-- Negative: no completed call, even one that edits SSBS, changes DIT. -/
theorem framedSsbs_rejects_dit_change {K : Type} {e : CallEffect K} {u u' : UserSide}
    (hne : u'.regs.dit ≠ u.regs.dit) : ¬ e.FramedSsbs u u' :=
  fun h => hne (framedSsbs_dit_ssbs h).1

/-- Negative: no framed completed call changes DIT. -/
theorem framed_rejects_dit_change {K : Type} {e : CallEffect K} {u u' : UserSide}
    (hne : u'.regs.dit ≠ u.regs.dit) : ¬ e.Framed u u' :=
  fun h => hne (framed_keeps_dit_ssbs h).1

/-! ## CT2, the OS half -/

/-- A completed call changes user memory only in its writes (up to residency). -/
theorem callOutcome_done_mem_confined {u : UserSide} {k : O.K} {tid : O.Tid}
    {e : CallEffect O.K} {u' : UserSide} {o : EventOutcome O.K O.Tid}
    (c : O.CallOutcome u k tid (.done e u') o) : MemConfinedRes e.writes u.mem u'.mem :=
  c.1.2.1

/-- An interrupted call changes user memory only in its restart writes (up to residency). -/
theorem callOutcome_restart_mem_confined {u : UserSide} {k : O.K} {tid : O.Tid}
    {kind : RestartKind} {ws : List Buffer} {u' : UserSide} {o : EventOutcome O.K O.Tid}
    (c : O.CallOutcome u k tid (.restart kind ws u') o) : MemConfinedRes ws u.mem u'.mem :=
  c.2.1

/-- A completed row's writes lie in the call's declared writes, a function of the arguments. -/
theorem row_writes_declared (L : O.Laws) (n : Nat) (row : CallRow O.K O.Tid)
    (hrow : O.calls.row n = some row) (i : CallInput O.K O.Tid) (e : CallEffect O.K)
    (u' : UserSide) (hr : row i (.done e u')) (va : VA) (hva : InBuffers e.writes va) :
    InBuffers (O.calls.writesOf n i.args) va :=
  L.rowWritesDeclared n row hrow i e u' hr va hva

/-- The same over top-byte closures: every byte a completed row may change (`InBuffersT e.writes`)
is a top-byte alias of a declared write (D2476). -/
theorem rowWritesDeclaredT (L : O.Laws) (n : Nat) (row : CallRow O.K O.Tid)
    (hrow : O.calls.row n = some row) (i : CallInput O.K O.Tid) (e : CallEffect O.K)
    (u' : UserSide) (hr : row i (.done e u')) (va : VA) (hva : InBuffersT e.writes va) :
    InBuffersT (O.calls.writesOf n i.args) va :=
  let ⟨w, hw, ht⟩ := hva
  ⟨w, L.rowWritesDeclared n row hrow i e u' hr w hw, ht⟩

/-! ## Noninterference up to residency (design §2, gap (a))

`SameOutside` fixes `K`. A secret on a page that is non-resident at the call lives in the
residency part of `K` (`space.stored`), so two secret-differing runs need a weaker relation.
`SameOutsideRes` lets `K` differ in residency only (`setResidency`) and requires equal *content*
(resident or stored) only inside the declared reads. `RowNIRes` says a row's outcomes then match
observably, with the post-states again differing in residency only. Linux instances:
`Linux/ObservationNI.lean`. -/

/-- Two call inputs that agree except in residency and in content outside `bs`. -/
def SameOutsideRes {K Tid : Type} (sp : AddrSpaceSpec K) (bs : List Buffer)
    (i i' : CallInput K Tid) : Prop :=
  i'.args = i.args ∧ i'.tid = i.tid ∧ i'.user.regs = i.user.regs ∧ i'.user.map = i.user.map ∧
    (∃ st lz, i'.k = sp.setResidency i.k st lz) ∧
    ∀ va, InBuffers bs va → sp.content i'.k i'.user va = sp.content i.k i.user va

/-- Observably equal results whose post-states may differ in residency. -/
def ObsEqRes {K : Type} (sp : AddrSpaceSpec K) : CallResult K → CallResult K → Prop
  | .done e u, .done e' u' => e'.ret = e.ret ∧ e'.writes = e.writes ∧ e'.mapEdits = e.mapEdits ∧
      e'.ssbs = e.ssbs ∧ (∃ st lz, e'.k' = sp.setResidency e.k' st lz) ∧
      ∀ va, InBuffers e.writes va → u'.mem va = u.mem va
  | .block key, .block key' => key = key'
  | .restart kind ws u, .restart kind' ws' u' =>
      kind = kind' ∧ ws = ws' ∧ ∀ va, InBuffers ws va → u'.mem va = u.mem va
  | .terminal t, .terminal t' => t = t'
  | _, _ => False

/-- A row is noninterfering up to residency, relative to its declared reads. -/
def RowNIRes {K Tid : Type} (sp : AddrSpaceSpec K) (row : CallRow K Tid)
    (reads : (Fin 6 → BitVec 64) → List Buffer) : Prop :=
  ∀ i i', SameOutsideRes sp (reads i.args) i i' → ∀ r, row i r → ∃ r', row i' r' ∧ ObsEqRes sp r r'

open Classical in
/-- The user side for the second run: `u'`'s bytes in `ws`, the second run's elsewhere. -/
def transplant (base : UserSide) (regs : UserRegs) (ws : List Buffer) (u' : UserSide) : UserSide :=
  { regs := regs, map := base.map, mem := fun va => if InBuffers ws va then u'.mem va else base.mem va }

theorem transplant_mem_in {base : UserSide} {regs : UserRegs} {ws : List Buffer} {u' : UserSide}
    {va : VA} (h : InBuffers ws va) : (transplant base regs ws u').mem va = u'.mem va := by
  simp [transplant, h]

theorem transplant_framed {K : Type} (base : UserSide) (e : CallEffect K) (u' : UserSide)
    (hs : e.ssbs = none := by rfl) :
    e.Framed base (transplant base (e.ret.regs base.regs) e.writes u') := by
  refine ⟨hs, by rw [hs]; rfl, fun va hva => Or.inl ?_, fun va _ => ?_⟩
  · have h' : ¬ InBuffers e.writes va := fun h => hva (inBuffersT_of_inBuffers h)
    simp [transplant, h']
  show base.map va = none ∨ base.map va = none ∨
    ∃ x y, base.map va = some x ∧ base.map va = some y ∧ SameUpToHW x y
  cases h : base.map va with
  | none => exact Or.inl rfl
  | some x => exact Or.inr (Or.inr ⟨x, x, rfl, rfl, rfl, rfl, rfl, rfl⟩)

end OSWitness.Contract
end
