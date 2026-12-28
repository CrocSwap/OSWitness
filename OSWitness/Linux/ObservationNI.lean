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

Proved for the B2 templates `keepRow`, `queryRow` and `outRead`, and per row (section
`Concrete`) for every B2 row built on them: lseek, faccessat, epoll_ctl, shutdown, mlockall (own proof, D2103),
sched_{set,get}scheduler, sched_getparam, sched_setaffinity, sched_get_priority_{max,min}, fstat,
newfstatat, clock_gettime/getres, uname, getrusage, getcpu, sysinfo, sched_getaffinity, getrandom,
read, and the `opaqueKeep` rows (getdents64, readlinkat, getcwd); and for `write`, whose success
condition reads the buffer's content, which `writeReads` declares. Rows outside this list (the other
B2 Fd rows and other lanes' rows) have no NI theorem yet, and there is no Linux-wide theorem
(that would need a per-call `readsOf` NI table).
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
  obtain ⟨⟨ret, ws, me, k', sb⟩, u', rfl, hk, hme, ⟨hsb, -⟩, hw, hm⟩ := hr
  simp only at hk hme hw hm hsb
  subst hk hme hsb
  refine ⟨.done ⟨ret, ws, [], i'.k, none⟩ (transplant i'.user (ret.regs i'.user.regs) ws u'),
    ⟨_, _, rfl, rfl, rfl, transplant_framed _ _ _, by rw [ha]; exact hw, ?_⟩,
    rfl, rfl, rfl, rfl, ⟨st, lz, hk'⟩, fun va hva => transplant_mem_in hva⟩
  cases ret with
  | ok v => exact ⟨hok i i' v ha ⟨st, lz, hk'⟩ hm.1, by rw [ha]; exact hm.2⟩
  | err n => exact hm

theorem queryRow_ni (out : (Fin 6 → BitVec 64) → List Buffer) (errnos : List Nat)
    (reads : (Fin 6 → BitVec 64) → List Buffer) : RowNIRes space (queryRow out errnos) reads := by
  intro i i' hs r hr
  obtain ⟨ha, -, -, -, ⟨st, lz, hk'⟩, -⟩ := hs
  obtain ⟨⟨ret, ws, me, k', sb⟩, u', rfl, hk, hme, ⟨hsb, -⟩, hw, hm⟩ := hr
  simp only at hk hme hw hm hsb
  subst hk hme hsb
  refine ⟨.done ⟨ret, ws, [], i'.k, none⟩ (transplant i'.user (ret.regs i'.user.regs) ws u'),
    ⟨_, _, rfl, rfl, rfl, transplant_framed _ _ _, by rw [ha]; exact hw, ?_⟩,
    rfl, rfl, rfl, rfl, ⟨st, lz, hk'⟩, fun va hva => transplant_mem_in hva⟩
  cases ret with
  | ok v => exact ⟨hm.1, by rw [ha]; exact hm.2⟩
  | err n => exact hm

/-- The second run's matching `outRead` result, explicitly. -/
theorem outRead_step {buf len : Fin 6} {errnos : List Nat} {i i' : CallInput LinuxK Nat}
    (ha : i'.args = i.args) {e : CallEffect LinuxK} {u : UserSide}
    (h : outRead buf len errnos i (.done e u)) :
    e.k' = i.k ∧ e.mapEdits = [] ∧ e.ssbs = none ∧
      outRead buf len errnos i' (.done ⟨e.ret, e.writes, [], i'.k, none⟩
        (transplant i'.user (e.ret.regs i'.user.regs) e.writes u)) := by
  obtain ⟨⟨ret, ws, me, k', sb⟩, u', heq, hk, hme, ⟨hsb, -⟩, hw, hm⟩ := h
  cases heq
  simp only at hk hme hw hm hsb
  refine ⟨hk, hme, hsb, ⟨_, _, rfl, rfl, rfl, transplant_framed _ _ _, by rw [ha]; exact hw, ?_⟩⟩
  cases ret with
  | ok n => rw [ha]; exact hm
  | err m => exact hm

theorem outRead_ni (buf len : Fin 6) (errnos : List Nat)
    (reads : (Fin 6 → BitVec 64) → List Buffer) : RowNIRes space (outRead buf len errnos) reads := by
  intro i i' hs r hr
  obtain ⟨ha, -, -, -, ⟨st, lz, hk'⟩, -⟩ := hs
  have hr0 := hr
  obtain ⟨e, u, rfl, -⟩ := hr0
  obtain ⟨hk, hme, hsb, h'⟩ := outRead_step ha hr
  refine ⟨_, h', rfl, rfl, hme.symm, hsb.symm, ⟨st, lz, by rw [hk', hk]⟩,
    fun va hva => transplant_mem_in hva⟩

/-- A noninterfering row stays so when it may also block, or restart with no writes. -/
theorem orBlockRestart_ni (row : CallRow LinuxK Nat) (reads : (Fin 6 → BitVec 64) → List Buffer)
    (h : RowNIRes space row reads) :
    RowNIRes space (fun i r => row i r ∨ (∃ key, r = .block key) ∨
      (∃ kind u', r = .restart kind [] u')) reads := by
  intro i i' hs r hr
  rcases hr with hr | ⟨key, rfl⟩ | ⟨kind, u', rfl⟩
  · obtain ⟨r', h1, h2⟩ := h i i' hs r hr
    exact ⟨r', Or.inl h1, h2⟩
  · exact ⟨.block key, Or.inr (Or.inl ⟨key, rfl⟩), rfl⟩
  · exact ⟨.restart kind [] i'.user, Or.inr (Or.inr ⟨kind, _, rfl⟩), rfl, rfl,
      fun _ h => nomatch h⟩

theorem SentThr.res {k k' : LinuxK} {tid n : Nat} (h : SentThr k k' tid n) (st lz) :
    SentThr (space.setResidency k st lz) (space.setResidency k' st lz) tid n := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem SentProc.res {k k' : LinuxK} {n : Nat} (h : SentProc k k' n) (st lz) :
    SentProc (space.setResidency k st lz) (space.setResidency k' st lz) n := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A noninterfering row stays so when the call may send a signal afterwards. -/
theorem sentAfter_ni (row : CallRow LinuxK Nat) (n : Nat) (reads : (Fin 6 → BitVec 64) → List Buffer)
    (h : RowNIRes space row reads) :
    RowNIRes space (row.andThen fun i k k' => ∃ k₁, SentThr k k₁ i.tid n ∧ SentProc k₁ k' n) reads := by
  intro i i' hs r hr
  have ht := hs.2.1
  rcases hr with ⟨e, u, k', hr, hsent, rfl⟩ | ⟨hn, hr⟩
  · obtain ⟨r', h1, h2⟩ := h i i' hs _ hr
    cases r' with
    | done e' v =>
      obtain ⟨q1, q2, q3, q4, ⟨st, lz, hk⟩, q6⟩ := h2
      refine ⟨.done { e' with k' := space.setResidency k' st lz } v, Or.inl ⟨e', v, _, h1, ?_, rfl⟩,
        q1, q2, q3, q4, ⟨st, lz, rfl⟩, q6⟩
      show ∃ k₁, SentThr e'.k' k₁ i'.tid n ∧ SentProc k₁ _ n
      rw [hk, ht]
      obtain ⟨k₁, a, b⟩ := hsent
      exact ⟨_, SentThr.res a st lz, SentProc.res b st lz⟩
    | _ => exact h2.elim
  · obtain ⟨r', h1, h2⟩ := h i i' hs r hr
    refine ⟨r', Or.inr ⟨?_, h1⟩, h2⟩
    rintro e v rfl
    cases r with
    | done e₀ u₀ => exact hn e₀ u₀ rfl
    | _ => exact h2.elim

/-- `write`: the appended bytes are the content of the declared read buffer, so they agree in both
runs, and a residency-only difference in `K` carries through to the post-state. -/
theorem writeRow_ni : RowNIRes space writeRow writeReads := by
  intro i i' hs r hr
  obtain ⟨ha, ht, -, -, ⟨st, lz, hk'⟩, hc⟩ := hs
  rcases hr with ⟨⟨ret, ws, me, k', sb⟩, u', rfl, hws, hme, ⟨hsb, -⟩, hm⟩ | ⟨key, rfl⟩ |
      ⟨kind, u', rfl⟩
  · simp only at hws hme hm hsb
    subst hws hme hsb
    refine ⟨.done ⟨ret, [], [], space.setResidency k' st lz, none⟩
      (transplant i'.user (ret.regs i'.user.regs) [] u'),
      Or.inl ⟨_, _, rfl, rfl, rfl, transplant_framed _ _ _, ?_⟩,
      rfl, rfl, rfl, rfl, ⟨st, lz, rfl⟩, fun va hva => transplant_mem_in hva⟩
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
        obtain ⟨bytes, hlen, hb, k₀, k₁, rfl, h₁, h₂⟩ := hrest
        refine ⟨bytes, hlen, fun j hj => ?_, _, space.setResidency k₁ st lz, rfl, ?_, ?_⟩
        rotate_left
        · rcases h₁ with rfl | ⟨short, h⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨by rw [ha]; exact short, by rw [ht]; exact SentThr.res h st lz⟩
        · rw [ht]; obtain ⟨k₂, a, b⟩ := h₂; exact ⟨_, SentThr.res a st lz, SentProc.res b st lz⟩
        have hin : InBuffers (writeReads i.args) (i.args 1 + BitVec.ofNat 64 j) :=
          ⟨_, List.mem_singleton_self _, j, by
            show j < (i.args 2).toNat
            have := hlen ▸ hj
            omega, rfl⟩
        rw [ha, ← hk', hc _ hin]
        exact hb j hj
    | err n =>
      obtain ⟨hn, k₀, k₁, h₀, h₁, h₂⟩ := hm
      refine ⟨hn, space.setResidency k₀ st lz, space.setResidency k₁ st lz, ?_, ?_,
        by rw [ht]; obtain ⟨k₂, a, b⟩ := h₂; exact ⟨_, SentThr.res a st lz, SentProc.res b st lz⟩⟩
      · rcases h₀ with h | ⟨n₁, n₂, d, bytes, hfd, hw, hd, ⟨hl, hb⟩, h⟩
        · exact Or.inl (by rw [h, hk'])
        · refine Or.inr ⟨n₁, n₂, d, bytes, by rw [hk', ha]; exact hfd, hw, by rw [hk']; exact hd,
            ⟨by rw [ha]; exact hl, fun j hj => ?_⟩, by rw [h, hk']; rfl⟩
          have hin : InBuffers (writeReads i.args) (i.args 1 + BitVec.ofNat 64 j) :=
            ⟨_, List.mem_singleton_self _, j, Nat.lt_of_lt_of_le hj hl, rfl⟩
          rw [ha, hc _ hin]
          exact hb j hj
      · rw [ht]
        rcases h₁ with rfl | ⟨he, h⟩ | ⟨he, h⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨he, SentThr.res h st lz⟩)
        · exact Or.inr (Or.inr ⟨he, SentThr.res h st lz⟩)
  · exact ⟨.block key, Or.inr (Or.inl ⟨key, rfl⟩), rfl⟩
  · exact ⟨.restart kind [] i'.user, Or.inr (Or.inr ⟨kind, _, rfl⟩), rfl, rfl,
      fun _ h => nomatch h⟩

/-! ## Concrete rows (reviewer-3 M2): each B2 template user, for any declared reads -/

section Concrete
variable (reads : (Fin 6 → BitVec 64) → List Buffer)

theorem lseekRow_ni : RowNIRes space lseekRow reads :=
  orBlockRestart_ni _ _ (keepRow_ni _ _ _ _ fun _ _ _ _ _ h => h)
theorem faccessatRow_ni : RowNIRes space faccessatRow reads :=
  orBlockRestart_ni _ _ (keepRow_ni _ _ _ _ fun _ _ _ _ _ h => h)
theorem epollCtlRow_ni : RowNIRes space epollCtlRow reads := keepRow_ni _ _ _ _ fun _ _ _ _ _ h => h
theorem shutdownRow_ni : RowNIRes space shutdownRow reads :=
  sentAfter_ni _ _ _ (keepRow_ni _ _ _ _ fun _ _ _ _ _ h => h)
theorem mlockallRow_ni : RowNIRes space mlockallRow reads := by
  intro i i' hs r hr
  obtain ⟨ha, -, -, -, ⟨st, lz, hk'⟩, -⟩ := hs
  obtain ⟨⟨ret, ws, me, k', sb⟩, u', rfl, hme, ⟨hsb, -⟩, hw, hm⟩ := hr
  simp only at hme hw hm hsb
  subst hme hsb hw
  cases ret with
  | ok v =>
    obtain ⟨hv, rfl⟩ := hm
    refine ⟨.done ⟨.ok v, [], [], mlockallK i'.k (i'.args 0), none⟩
        (transplant i'.user ((Ret.ok v).regs i'.user.regs) [] u'),
      ⟨_, _, rfl, rfl, transplant_framed _ _ _, rfl, hv, rfl⟩,
      rfl, rfl, rfl, rfl, ⟨st, lz, ?_⟩, fun va hva => transplant_mem_in hva⟩
    rw [hk', ha]; rfl
  | err n =>
    obtain ⟨hn, rfl⟩ := hm
    exact ⟨.done ⟨.err n, [], [], i'.k, none⟩
        (transplant i'.user ((Ret.err n).regs i'.user.regs) [] u'),
      ⟨_, _, rfl, rfl, transplant_framed _ _ _, rfl, hn, rfl⟩,
      rfl, rfl, rfl, rfl, ⟨st, lz, hk'⟩, fun va hva => transplant_mem_in hva⟩
theorem schedSetschedulerRow_ni : RowNIRes space schedSetschedulerRow reads :=
  keepRow_ni _ _ _ _ fun _ _ _ _ _ h => h
theorem schedGetschedulerRow_ni : RowNIRes space schedGetschedulerRow reads :=
  keepRow_ni _ _ _ _ fun _ _ _ _ _ h => h
theorem schedGetparamRow_ni : RowNIRes space schedGetparamRow reads :=
  keepRow_ni _ _ _ _ fun _ _ _ _ _ h => h
theorem schedSetaffinityRow_ni : RowNIRes space schedSetaffinityRow reads :=
  keepRow_ni _ _ _ _ fun _ _ _ _ _ h => h
theorem schedGetPriorityMaxRow_ni : RowNIRes space schedGetPriorityMaxRow reads :=
  keepRow_ni _ _ _ _ fun _ _ _ _ _ h => h
theorem schedGetPriorityMinRow_ni : RowNIRes space schedGetPriorityMinRow reads :=
  keepRow_ni _ _ _ _ fun _ _ _ _ _ h => h
theorem newfstatatRow_ni : RowNIRes space newfstatatRow reads :=
  orBlockRestart_ni _ _ (keepRow_ni _ _ _ _ fun _ _ _ _ _ h => h)
theorem fstatRow_ni : RowNIRes space fstatRow reads := by
  unfold fstatRow statRow
  exact keepRow_ni _ _ _ _ fun i i' _ ha ⟨st, lz, hk⟩ h => by simp only at h ⊢; rw [hk, ha]; exact h
theorem clockGettimeRow_ni : RowNIRes space clockGettimeRow reads := queryRow_ni _ _ _
theorem clockGetresRow_ni : RowNIRes space clockGetresRow reads := queryRow_ni _ _ _
theorem unameRow_ni : RowNIRes space unameRow reads := queryRow_ni _ _ _
theorem getrusageRow_ni : RowNIRes space getrusageRow reads := queryRow_ni _ _ _
theorem getcpuRow_ni : RowNIRes space getcpuRow reads := queryRow_ni _ _ _
theorem sysinfoRow_ni : RowNIRes space sysinfoRow reads := queryRow_ni _ _ _
theorem schedGetaffinityRow_ni : RowNIRes space schedGetaffinityRow reads := outRead_ni _ _ _ _
theorem getrandomRow_ni : RowNIRes space getrandomRow reads :=
  orBlockRestart_ni _ _ (outRead_ni _ _ _ _)
theorem opaqueKeep_ni (buf len : Fin 6) (errnos : List Nat) :
    RowNIRes space (opaqueKeep buf len errnos) reads :=
  orBlockRestart_ni _ _ (outRead_ni _ _ _ _)

/-- `read`: `outRead` plus a readable descriptor on success; residency leaves `fds` unchanged. -/
theorem readRow_ni : RowNIRes space readRow reads := by
  refine sentAfter_ni _ _ _ ?_
  intro i i' hs r hr
  obtain ⟨ha, -, -, -, ⟨st, lz, hk'⟩, -⟩ := hs
  rcases hr with ⟨hr, hfd⟩ | ⟨key, rfl⟩ | ⟨kind, u', rfl⟩
  · have hr0 := hr
    obtain ⟨e, u, rfl, -⟩ := hr0
    obtain ⟨hk, hme, hsb, h'⟩ := outRead_step ha hr
    refine ⟨_, Or.inl ⟨h', fun e' u'' n heq hn => ?_⟩, rfl, rfl, hme.symm, hsb.symm,
      ⟨st, lz, by rw [hk', hk]⟩, fun va hva => transplant_mem_in hva⟩
    cases heq
    obtain ⟨d, h1, h2⟩ := hfd e u n rfl hn
    exact ⟨d, by rw [hk', ha]; exact h1, h2⟩
  · exact ⟨.block key, Or.inr (Or.inl ⟨key, rfl⟩), rfl⟩
  · exact ⟨.restart kind [] i'.user, Or.inr (Or.inr ⟨kind, _, rfl⟩), rfl, rfl,
      fun _ h => nomatch h⟩

end Concrete

end Observation
end OSWitness.Linux
end
