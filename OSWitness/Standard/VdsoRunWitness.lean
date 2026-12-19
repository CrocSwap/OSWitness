/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.VdsoRunTranslation

public section
namespace OSWitness.Standard.VdsoRun
open OSWitness.Deploy OSWitness.Deploy.VdsoRun OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

theorem textLive (t : Nat) (p : RunPoint) : TextAt sample t p live := by
  intro off b hb
  change bytes[off]? = some b at hb
  have hlt : off < 12 := (List.getElem?_eq_some_iff.mp hb).choose
  obtain ⟨fetch, rd, mem⟩ := allBytes ⟨off, hlt⟩
  change live.mem[131072 + off]? = bytes[off]? at mem
  change IsaWitness.Std.Translate.el0FetchPA? live (BitVec.ofNat 64 off) = _ at fetch
  change IsaWitness.Std.Translate.el0ReadPA? live (BitVec.ofNat 64 off) = _ at rd
  have addr : sample.base + BitVec.ofNat 64 off = BitVec.ofNat 64 off :=
    BitVec.zero_add _
  dsimp only
  rw [addr]
  simp only [sample, Mapping.observe]
  rw [fetch, rd]
  refine ⟨?_, ?_, ?_⟩
  · have small : off < 2 ^ 64 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    exact hb
  · intro pa eq
    cases eq
    exact mem.trans hb
  · intro pa eq
    cases eq
    exact mem.trans hb

theorem liveEntry : Available history 0 := by
  refine ⟨0, .start, live, rfl, ?_⟩
  intro j
  have h := (allBytes ⟨j.val, by omega⟩).1
  have addr : (0 : VA) + BitVec.ofNat 64 j.val = BitVec.ofNat 64 j.val :=
    BitVec.zero_add _
  rw [addr]
  change (IsaWitness.Std.Translate.el0FetchPA? live (BitVec.ofNat 64 j.val)).isSome = true
  rw [h]
  rfl

theorem pointLive {t : Nat} {p : RunPoint} {s : State}
    (atP : history.atPoint t p = some s) : s = live := by
  cases p with
  | start =>
    simp [RunHistory.atPoint, history] at atP
    exact atP.2.symm
  | boundary n =>
    have h : s ∈ history.run.states t := List.mem_of_getElem? atP
    simp [history] at h
    exact h.2
  | intermediate n j =>
    have h : s ∈ history.between t n := List.mem_of_getElem? atP
    simp [history] at h
    exact h.2

theorem partialSafe : Safe sample 0 partialCall := by
  refine ⟨rfl, ?_, ?_⟩
  · intro first rest eq
    cases eq
    rfl
  · intro step mem
    obtain rfl : step = nop := by simpa [partialCall] using mem
    refine ⟨?_, rfl, by simp [nop], ?_⟩
    · exact ⟨⟨by decide, by decide, by decide⟩, by decide, by decide⟩
    · simp [nop]

theorem returnSafe : Safe sample 0 (returning initial) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro first rest eq
    cases eq
    rfl
  · intro step mem
    simp only [returning, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact partialSafe.2.2 nop (by simp [partialCall])
    refine ⟨?_, rfl, by simp [ret], ?_⟩
    · exact ⟨⟨by decide, by decide, by decide⟩, by decide, by decide⟩
    · intro r hr
      cases hr
      exact ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Both prefix types are supplied at each occurrence, including the
intermediate observation. The return marker denotes an invocation return,
not an internal helper branch. Trace provenance is an external obligation. -/
theorem satisfied : Holds history sample := by
  refine ⟨by decide, ⟨by decide, by decide, by decide⟩, ⟨0, rfl⟩, ?_, ?_, ?_⟩
  · intro entry allowed
    obtain rfl : entry = 0 := allowed
    exact ⟨⟨by decide, by decide, by decide⟩, by decide, liveEntry⟩
  · intro t n hn
    exact ite_eq_right fun eq => Nat.not_lt_zero _ (eq.2 ▸ hn)
  · intro t p s hs
    obtain rfl := pointLive hs
    refine ⟨textLive t p, ?_⟩
    intro entry allowed
    obtain rfl : entry = 0 := allowed
    refine ⟨⟨partialCall, Or.inl rfl, by intro h; cases h⟩, ?_⟩
    intro x hx
    rcases hx with rfl | rfl
    · exact partialSafe
    · exact returnSafe

theorem sat : ∃ h i, Holds h i := ⟨history, sample, satisfied⟩

end OSWitness.Standard.VdsoRun
end
