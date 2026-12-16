/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.TableLaws
public import OSWitness.Linux.OS
public import OSWitness.Linux.Calls.B2Witness
/-!
# `linuxOS` laws from per-row facts: CallsFramed, RegionsFramed, RowsKeepOutput (B2, sve-v B6)

The hypothesis `hl`: every `linuxRowList` entry is `RowGood`, as an output call exactly when its number is in
`linuxOutputCalls`. From it, every row `linuxRow` returns is `RowGood` (`linuxRow_good`): listed rows
via `lookup`, census-unmodelled rows via `unmodelledRow_good` and `unmodelled_output_listed`. The
three `linuxOS` laws, and owner/syncSet kept for every call (for B5 `FootprintsByCalls`), follow.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
namespace TableLaws
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem lookup_mem {α : Type} : ∀ (l : List (Nat × α)) (n : Nat) (a : α),
    l.lookup n = some a → (n, a) ∈ l
  | [], _, _, h => nomatch h
  | (m, b) :: l, n, a, h => by
    unfold List.lookup at h
    split at h
    · rename_i hb
      cases h
      have : n = m := by simpa using hb
      subst this
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem l n a h)

/-- An output-call row: good with `out` true when its number is listed. -/
theorem good_out {row : CallRow LinuxK Nat} {n : Nat} (h : RowGood true row)
    (hn : n ∈ linuxOutputCalls) : RowGood (decide (n ∈ linuxOutputCalls)) row := by
  simp only [hn, decide_true]; exact h

theorem linuxRow_good (hl : ∀ p ∈ linuxRowList, RowGood (decide (p.1 ∈ linuxOutputCalls)) p.2) (n : Nat) (row : CallRow LinuxK Nat)
    (h : linuxRow n = some row) : RowGood (decide (n ∈ linuxOutputCalls)) row := by
  unfold linuxRow at h
  split at h
  · rename_i row' hlk
    cases h
    exact hl _ (lookup_mem _ _ _ hlk)
  · obtain ⟨c, hc, hrow⟩ := Option.map_eq_some_iff.mp h
    subst hrow
    have hmem := List.mem_of_find?_eq_some hc
    have hnr : c.nr = n := by simpa using List.find?_some hc
    cases ho : c.output
    · exact RowGood.mono _ (ho ▸ unmodelledRow_good c.output)
    · have hn : n ∈ linuxOutputCalls := hnr ▸ B2Witness.unmodelled_output_listed c hmem ho
      exact good_out (ho ▸ unmodelledRow_good c.output) hn

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)

theorem linuxOS_callsFramed_of (hl : ∀ p ∈ linuxRowList, RowGood (decide (p.1 ∈ linuxOutputCalls)) p.2) : (linuxOS vvar vdso fa).CallsFramed :=
  fun n row h i e u' hr => (linuxRow_good hl n row h i e u' hr).1

theorem linuxOS_regionsFramed_of (hl : ∀ p ∈ linuxRowList, RowGood (decide (p.1 ∈ linuxOutputCalls)) p.2) : (linuxOS vvar vdso fa).RegionsFramed :=
  fun n row h i e u' hr => (linuxRow_good hl n row h i e u' hr).2.1

theorem linuxOS_rowsKeepOutput_of (hl : ∀ p ∈ linuxRowList, RowGood (decide (p.1 ∈ linuxOutputCalls)) p.2) : (linuxOS vvar vdso fa).RowsKeepOutput := by
  intro n row h hn i e u' hr
  have hd : decide (n ∈ linuxOutputCalls) = false := decide_eq_false hn
  obtain ⟨hw, hso, hse⟩ := (linuxRow_good hl n row h i e u' hr).2.2.1 hd
  show (e.k'.written e.k'.stdoutObj, e.k'.written e.k'.stderrObj) =
    (i.k.written i.k.stdoutObj, i.k.written i.k.stderrObj)
  rw [hw, hso, hse]

/-- No call changes the footprint registry (for B5 `FootprintsByCalls`). -/
theorem linuxRow_ownerKept (hl : ∀ p ∈ linuxRowList, RowGood (decide (p.1 ∈ linuxOutputCalls)) p.2) (n : Nat) (row : CallRow LinuxK Nat)
    (h : linuxRow n = some row) (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (hr : row i (.done e u')) : OwnerKept i.k e.k' :=
  (linuxRow_good hl n row h i e u' hr).2.2.2

end TableLaws
end OSWitness.Linux
end
