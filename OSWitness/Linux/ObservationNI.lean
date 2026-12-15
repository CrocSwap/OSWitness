/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.B2Witness
public import OSWitness.Contract.Family.Observation
/-!
# B7 Observation, Linux instance: noninterference up to residency for the B2 rows (D1622)

`RowNIRes space row reads` (Contract/Family/Observation) is noninterference when `K` may differ in
residency: a secret on a non-resident page lives in `LinuxK.stored`, which `SameOutside` would fix.
If two inputs agree except in residency and in content outside the row's declared reads, every
outcome of the row on the first has an observably equal outcome on the second (same return,
writes, map edits and written bytes, with post-states differing in residency only).

Proved for the B2 templates `keepRow`, `queryRow` and `outRead` (which cover fstat/newfstatat,
faccessat, epoll_ctl, mlockall, lseek, shutdown, sched_*, clock_gettime/getres, uname, getrusage,
getcpu, sysinfo, read, getrandom, getdents64, readlinkat and getcwd), and for `write`, whose
success condition reads the buffer's content, which `writeReads` declares.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
namespace Observation
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem keepRow_ni (out : (Fin 6 → BitVec 64) → List Buffer)
    (ok : CallInput LinuxK Nat → BitVec 64 → Prop) (errnos : List Nat)
    (reads : (Fin 6 → BitVec 64) → List Buffer)
    (hok : ∀ (i i' : CallInput LinuxK Nat) v, i'.args = i.args →
      (∃ st lz, i'.k = space.setResidency i.k st lz) → ok i v → ok i' v) :
    RowNIRes space (keepRow out ok errnos) reads := by
  intro i i' hs r hr
  obtain ⟨ha, -, -, -, ⟨st, lz, hk'⟩, -⟩ := hs
  obtain ⟨⟨ret, ws, me, k'⟩, u', rfl, hk, hme, -, hw, hm⟩ := hr
  simp only at hk hme hw hm
  subst hk hme
  refine ⟨.done ⟨ret, ws, [], i'.k⟩ (transplant i'.user (ret.regs i'.user.regs) ws u'),
    ⟨_, _, rfl, rfl, rfl, transplant_framed _ _ _, by rw [ha]; exact hw, ?_⟩,
    rfl, rfl, rfl, ⟨st, lz, hk'⟩, fun va hva => transplant_mem_in hva⟩
  cases ret with
  | ok v => exact ⟨hok i i' v ha ⟨st, lz, hk'⟩ hm.1, by rw [ha]; exact hm.2⟩
  | err n => exact hm

theorem queryRow_ni (out : (Fin 6 → BitVec 64) → List Buffer) (errnos : List Nat)
    (reads : (Fin 6 → BitVec 64) → List Buffer) : RowNIRes space (queryRow out errnos) reads := by
  intro i i' hs r hr
  obtain ⟨ha, -, -, -, ⟨st, lz, hk'⟩, -⟩ := hs
  obtain ⟨⟨ret, ws, me, k'⟩, u', rfl, hk, hme, -, hw, hm⟩ := hr
  simp only at hk hme hw hm
  subst hk hme
  refine ⟨.done ⟨ret, ws, [], i'.k⟩ (transplant i'.user (ret.regs i'.user.regs) ws u'),
    ⟨_, _, rfl, rfl, rfl, transplant_framed _ _ _, by rw [ha]; exact hw, ?_⟩,
    rfl, rfl, rfl, ⟨st, lz, hk'⟩, fun va hva => transplant_mem_in hva⟩
  cases ret with
  | ok v => exact ⟨hm.1, by rw [ha]; exact hm.2⟩
  | err n => exact hm

theorem outRead_ni (buf len : Fin 6) (errnos : List Nat)
    (reads : (Fin 6 → BitVec 64) → List Buffer) : RowNIRes space (outRead buf len errnos) reads := by
  intro i i' hs r hr
  obtain ⟨ha, -, -, -, ⟨st, lz, hk'⟩, -⟩ := hs
  obtain ⟨⟨ret, ws, me, k'⟩, u', rfl, hk, hme, -, hw, hm⟩ := hr
  simp only at hk hme hw hm
  subst hk hme
  refine ⟨.done ⟨ret, ws, [], i'.k⟩ (transplant i'.user (ret.regs i'.user.regs) ws u'),
    ⟨_, _, rfl, rfl, rfl, transplant_framed _ _ _, by rw [ha]; exact hw, ?_⟩,
    rfl, rfl, rfl, ⟨st, lz, hk'⟩, fun va hva => transplant_mem_in hva⟩
  cases ret with
  | ok n => rw [ha]; exact hm
  | err m => exact hm

/-- `write`: the appended bytes are the content of the declared read buffer, so they agree in both
runs, and a residency-only difference in `K` carries through to the post-state. -/
theorem writeRow_ni : RowNIRes space writeRow writeReads := by
  intro i i' hs r hr
  obtain ⟨ha, ht, -, -, ⟨st, lz, hk'⟩, hc⟩ := hs
  rcases hr with ⟨⟨ret, ws, me, k'⟩, u', rfl, hws, hme, -, hm⟩ | ⟨key, rfl⟩ | ⟨kind, u', rfl⟩
  · simp only at hws hme hm
    subst hws hme
    refine ⟨.done ⟨ret, [], [], space.setResidency k' st lz⟩
      (transplant i'.user (ret.regs i'.user.regs) [] u'),
      Or.inl ⟨_, _, rfl, rfl, rfl, transplant_framed _ _ _, ?_⟩,
      rfl, rfl, rfl, ⟨st, lz, rfl⟩, fun va hva => transplant_mem_in hva⟩
    cases ret with
    | ok n =>
      obtain ⟨d, hfd, hw, hn, hpos, hrest⟩ := hm
      refine ⟨d, ?_, hw, ?_, ?_, ?_⟩
      · rw [hk', ha]; exact hfd
      · rw [ha]; exact hn
      · rw [ha]; exact hpos
      show if i'.k.discards d.obj = true then _ else _
      rw [hk']
      show if i.k.discards d.obj = true then _ else _
      by_cases hdis : i.k.discards d.obj = true
      · simp only [hdis, ↓reduceIte] at hrest ⊢
        refine ⟨by rw [ha]; exact hrest.1, ?_⟩
        rw [hrest.2]
      · simp only [hdis, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
        obtain ⟨bytes, hlen, hb, hk⟩ := hrest
        refine ⟨bytes, hlen, fun j hj => ?_, by rw [hk]; rfl⟩
        have hin : InBuffers (writeReads i.args) (i.args 1 + BitVec.ofNat 64 j) :=
          ⟨_, List.mem_singleton_self _, j, by
            show j < (i.args 2).toNat
            have := hlen ▸ hj
            omega, rfl⟩
        rw [ha, ← hk', hc _ hin]
        exact hb j hj
    | err n =>
      obtain ⟨hn, hpost⟩ := hm
      refine ⟨hn, ?_⟩
      rcases hpost with rfl | ⟨he, σ, rfl, hsent⟩
      · exact Or.inl hk'.symm
      · refine Or.inr ⟨he, σ, by rw [hk'] <;> rfl, ?_⟩
        rw [ht]
        rcases hsent with h | h
        · have hσ : σ = i.k.sig := congrArg LinuxK.sig h
          subst hσ
          exact Or.inl (by rw [hk'] <;> rfl)
        · have hσ := congrArg LinuxK.sig h
          simp only [withSig] at hσ
          subst hσ
          exact Or.inr (by rw [hk'] <;> rfl)
  · exact ⟨.block key, Or.inr (Or.inl ⟨key, rfl⟩), rfl⟩
  · exact ⟨.restart kind [] i'.user, Or.inr (Or.inr ⟨kind, _, rfl⟩), rfl, rfl,
      fun _ h => nomatch h⟩

end Observation
end OSWitness.Linux
end
