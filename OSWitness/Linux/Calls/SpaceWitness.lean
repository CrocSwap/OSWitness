/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Mmap
public import OSWitness.Linux.Calls.Munmap
public import OSWitness.Linux.Calls.Mprotect
public import OSWitness.Linux.Calls.Madvise
public import OSWitness.Linux.Calls.Brk
/-!
# B1 Space: positive (satisfiability) witnesses (burn-3 B1 review, required before freeze)

Each row admits the kernel's real outcome on the signer's paths (mimalloc):
- `mmap(A, 4096, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)` at a free aligned `A`
  returns `A`, records one anonymous read-write page that reads as zero (not yet faulted in);
- `munmap(A, n)` of an aligned, non-stack-reserve range returns 0 and drops its pages;
- `mprotect(A, n, PROT_READ)` of a recorded range returns 0 and reprotects every page;
- `madvise(A, n, MADV_DONTNEED)` of an anonymous recorded range returns 0 and zeroes it;
  `madvise(A, n, MADV_FREE)` returns 0, keeps the content and marks the pages lazily freeable;
- `brk(0)` returns the current break; `brk(req)` growing into free pages returns `req`.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux.B1Witness
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem inBuffers_single (b : Buffer) (va : VA) : InBuffers [b] va ↔ b.Contains va := by
  simp [InBuffers]

theorem sameUpToHW_refl (m : MapEntry) : SameUpToHW m m := ⟨rfl, rfl, rfl, rfl⟩

open Classical in
/-- The user side after a call that drops residency in `b` and keeps everything else. -/
private def dropIn (u : UserSide) (ret : Ret) (b : Buffer) : UserSide :=
  ⟨ret.regs u.regs, fun va => if b.Contains va then none else u.map va,
    fun va => if b.Contains va then none else u.mem va⟩

private theorem dropIn_framed {K : Type} (u : UserSide) (ret : Ret) (b : Buffer) (ws : List Buffer)
    (k' : K) : CallEffect.Framed ⟨ret, ws, [b], k', none⟩ u (dropIn u ret b) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro va _
    by_cases hc : b.Contains va
    · right; right; simp [dropIn, hc]
    · left; simp [dropIn, hc]
  · intro va hva
    have hc : ¬ b.Contains va := fun h =>
      hva (inBuffersT_of_inBuffers ((inBuffers_single b va).2 h))
    simp only [dropIn, hc, ite_false]
    cases h : u.map va with
    | none => left; rfl
    | some m => right; right; exact ⟨m, m, rfl, rfl, sameUpToHW_refl m⟩

/-- mmap's arguments: `A`, one page, `PROT_READ|PROT_WRITE`, `MAP_PRIVATE|MAP_ANONYMOUS`. -/
def anonArgs (A : VA) : Fin 6 → BitVec 64 := fun j =>
  if j = 0 then A else if j = 1 then 4096#64 else if j = 2 then 3#64 else if j = 3 then 0x22#64
  else 0#64

theorem pageRound_4096 : pageRound 4096 = 4096 := by decide

theorem anonArgs_0 (A : VA) : anonArgs A 0 = A := rfl
theorem anonArgs_1 (A : VA) : anonArgs A 1 = 4096#64 := rfl
theorem anonArgs_2 (A : VA) : anonArgs A 2 = 3#64 := rfl
theorem anonArgs_3 (A : VA) : anonArgs A 3 = 0x22#64 := rfl

open Classical in
private def anonK (k : LinuxK) (b : Buffer) : LinuxK :=
  { k with regions := fun va => if b.Contains va then some ⟨protPerms 3#64, .anon⟩ else k.regions va
           stored := fun va => if b.Contains va then some 0#8 else k.stored va
           stackReserve := fun va => ¬ b.Contains va ∧ k.stackReserve va }

theorem mmapRow_anon_admits (u : UserSide) (k : LinuxK) (tid : Nat) (A : VA)
    (hA : A.toNat % pageSize = 0)
    (free : ∀ va, (⟨A, 4096⟩ : Buffer).Contains va → k.regions va = none) :
    ∃ e u', mmapRow ⟨anonArgs A, u, k, tid⟩ (.done e u') ∧ e.ret = .ok A := by
  refine ⟨⟨.ok A, [⟨A, 4096⟩], [⟨A, 4096⟩], anonK k ⟨A, 4096⟩, none⟩, dropIn u (.ok A) ⟨A, 4096⟩,
    ⟨_, _, rfl, dropIn_framed u _ _ _ _, rfl, ?_⟩, rfl⟩
  dsimp only
  have h1 : (4096#64).toNat = 4096 := by decide
  simp only [anonArgs_0, anonArgs_1, anonArgs_2, anonArgs_3, h1, pageRound_4096]
  have f4 : (0x22#64).getLsbD 4 = false := by decide
  have f20 : (0x22#64).getLsbD mapFixedNoReplaceBit = false := by decide
  have fp : ((0x22#64).getLsbD 1 && !(0x22#64).getLsbD 0) = true := by decide
  have f5 : (0x22#64).getLsbD 5 = true := by decide
  simp only [f4, f20, f5]
  refine ⟨hA, by decide, by simp, by simp, trivial, fun _ va hc => Or.inl (free va hc), by simp,
    fun va hc h => h.1 hc, fun va hc => ?_, fun _ va hc => ?_, ⟨_, _, _, rfl⟩⟩
  · simp [anonK, hc]
  · refine ⟨⟨.anon, by simp [privateBacking], by simp [anonK, hc]⟩, fun _ => ?_, Or.inl ?_⟩
    · simp [AddrSpaceSpec.content, space, anonK, dropIn, hc]
    · simp [dropIn, hc]

/-- Arguments `addr, len, prot` (the rest 0). -/
def rangeArgs (A L P : BitVec 64) : Fin 6 → BitVec 64 := fun j =>
  if j = 0 then A else if j = 1 then L else if j = 2 then P else 0#64

theorem rangeArgs_0 (A L P : BitVec 64) : rangeArgs A L P 0 = A := rfl
theorem rangeArgs_1 (A L P : BitVec 64) : rangeArgs A L P 1 = L := rfl
theorem rangeArgs_2 (A L P : BitVec 64) : rangeArgs A L P 2 = P := rfl

open Classical in
private def unmapK (k : LinuxK) (b : Buffer) : LinuxK :=
  { k with regions := fun va => if b.Contains va then none else k.regions va
           stored := fun va => if b.Contains va then none else k.stored va }

/-- `munmap(A, L)` of an aligned range with no stack-growth page returns 0 and drops its pages. -/
theorem munmapRow_admits (u : UserSide) (k : LinuxK) (tid : Nat) (A L : BitVec 64)
    (hA : A.toNat % pageSize = 0) (hL : 0 < L.toNat)
    (noRes : ∀ va, (⟨A, pageRound L.toNat⟩ : Buffer).Contains va → ¬ k.stackReserve va)
    (noSplit : ¬ specialSplitAt k A ∧ ¬ specialSplitAt k (A + BitVec.ofNat 64 (pageRound L.toNat))) :
    ∃ e u', munmapRow ⟨rangeArgs A L 0#64, u, k, tid⟩ (.done e u') ∧ e.ret = .ok 0#64 := by
  refine ⟨⟨.ok 0#64, [], [⟨A, pageRound L.toNat⟩], unmapK k ⟨A, pageRound L.toNat⟩, none⟩,
    dropIn u (.ok 0#64) ⟨A, pageRound L.toNat⟩, ⟨_, _, rfl, dropIn_framed u _ _ _ _, rfl, ?_⟩, rfl⟩
  dsimp only
  simp only [rangeArgs_0, rangeArgs_1]
  refine ⟨trivial, hA, hL, trivial, noSplit.1, noSplit.2, _, _, rfl, fun va => ⟨fun hc _ => ?_, fun hc h => absurd h (noRes va hc),
    fun hc => ?_⟩⟩
  · simp [dropIn, hc]
  · simp [hc]

open Classical in
private def reprotectK (k : LinuxK) (P : BitVec 64) (b : Buffer) : LinuxK :=
  { k with regions := fun va => if b.Contains va then (k.regions va).map (reprotect P) else k.regions va }

/-- `mprotect(A, L, P)` of an aligned, fully recorded range returns 0 and reprotects every page
(the signer's case is `P = PROT_READ` on a read-write range). -/
theorem mprotectRow_admits (u : UserSide) (k : LinuxK) (tid : Nat) (A L P : BitVec 64)
    (hA : A.toNat % pageSize = 0)
    (rec : ∀ va, (⟨A, pageRound L.toNat⟩ : Buffer).Contains va → k.regions va ≠ none)
    (hwx : P.getLsbD 1 = true ∨ P.getLsbD 2 = true → ∀ va r,
      (⟨A, pageRound L.toNat⟩ : Buffer).Contains va → k.regions va = some r → mprotectMayWX r.backing)
    (noSplit : ¬ specialSplitAt k A ∧ ¬ specialSplitAt k (A + BitVec.ofNat 64 (pageRound L.toNat))) :
    ∃ e u', mprotectRow ⟨rangeArgs A L P, u, k, tid⟩ (.done e u') ∧ e.ret = .ok 0#64 := by
  refine ⟨⟨.ok 0#64, [], [⟨A, pageRound L.toNat⟩], reprotectK k P ⟨A, pageRound L.toNat⟩, none⟩,
    dropIn u (.ok 0#64) ⟨A, pageRound L.toNat⟩, ⟨_, _, rfl, dropIn_framed u _ _ _ _, rfl, rfl, ?_⟩, rfl⟩
  dsimp only
  simp only [rangeArgs_0, rangeArgs_1, rangeArgs_2]
  refine ⟨_, rfl, fun va hc => by simp [hc], fun va hc m hm => ?_, trivial, hA,
    fun _ => ⟨fun h => absurd h noSplit.1, fun h => absurd h noSplit.2⟩, fun va hc => ?_⟩
  · simp [dropIn, hc] at hm
  · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp (rec va hc)
    exact ⟨r, hr, by simp [hc, hr], fun h => hwx h va r hc hr⟩

/-- The user side after a call that changes nothing but X0. -/
private def keepU (u : UserSide) (ret : Ret) : UserSide := ⟨ret.regs u.regs, u.map, u.mem⟩

private theorem keepU_framed {K : Type} (u : UserSide) (ret : Ret) (ws ms : List Buffer) (k' : K) :
    CallEffect.Framed ⟨ret, ws, ms, k', none⟩ u (keepU u ret) := by
  refine ⟨rfl, rfl, fun va _ => Or.inl rfl, fun va _ => ?_⟩
  simp only [keepU]
  cases h : u.map va with
  | none => left; rfl
  | some m => right; right; exact ⟨m, m, rfl, rfl, sameUpToHW_refl m⟩

open Classical in
private def dontneedK (k : LinuxK) (b : Buffer) : LinuxK :=
  { k with stored := fun va => if b.Contains va then some 0#8 else k.stored va
           lazyFree := fun va => ¬ b.Contains va ∧ k.lazyFree va }

/-- `madvise(A, L, MADV_DONTNEED)` on an aligned range of recorded anonymous pages. -/
theorem madviseRow_dontneed_admits (u : UserSide) (k : LinuxK) (tid : Nat) (A L : BitVec 64)
    (hA : A.toNat % pageSize = 0)
    (anon : ∀ va, (⟨A, pageRound L.toNat⟩ : Buffer).Contains va →
      ∃ r, k.regions va = some r ∧ r.backing = .anon) :
    ∃ e u', madviseRow ⟨rangeArgs A L (BitVec.ofNat 64 madvDontneed), u, k, tid⟩ (.done e u') ∧
      e.ret = .ok 0#64 := by
  refine ⟨⟨.ok 0#64, [⟨A, pageRound L.toNat⟩], [⟨A, pageRound L.toNat⟩],
    dontneedK k ⟨A, pageRound L.toNat⟩, none⟩, dropIn u (.ok 0#64) ⟨A, pageRound L.toNat⟩, Or.inl ?_, rfl⟩
  dsimp only
  simp only [rangeArgs_0, rangeArgs_1, rangeArgs_2]
  refine ⟨_, _, rfl, dropIn_framed u _ _ _ _, rfl, rfl, _, _, rfl, fun va hc => ?_, fun va hc m hm => ?_, ?_⟩
  · simp [hc]
  · simp [dropIn, hc] at hm
  · dsimp only
    refine ⟨rfl, hA, fun va hc => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨r, hr, -⟩ := anon va hc; rw [hr] at h; cases h
    · have h4 : (BitVec.ofNat 64 madvDontneed).toNat = madvDontneed := by decide
      simp only [adviceEffect, h4, ite_true]
      exact ⟨fun _ _ _ => by simp [AddrSpaceSpec.content, space, dropIn, dontneedK, hc],
        by simp [dontneedK, hc]⟩

open Classical in
private def freeK (k : LinuxK) (u : UserSide) (b : Buffer) : LinuxK :=
  { k with stored := fun va => if b.Contains va then (u.mem va <|> k.stored va) else k.stored va
           lazyFree := fun va => b.Contains va ∨ k.lazyFree va }

/-- `madvise(A, L, MADV_FREE)` on an aligned recorded range. -/
theorem madviseRow_free_admits (u : UserSide) (k : LinuxK) (tid : Nat) (A L : BitVec 64)
    (hA : A.toNat % pageSize = 0)
    (rec : ∀ va, (⟨A, pageRound L.toNat⟩ : Buffer).Contains va → k.regions va ≠ none) :
    ∃ e u', madviseRow ⟨rangeArgs A L (BitVec.ofNat 64 madvFree), u, k, tid⟩ (.done e u') ∧
      e.ret = .ok 0#64 := by
  refine ⟨⟨.ok 0#64, [⟨A, pageRound L.toNat⟩], [⟨A, pageRound L.toNat⟩],
    freeK k u ⟨A, pageRound L.toNat⟩, none⟩, dropIn u (.ok 0#64) ⟨A, pageRound L.toNat⟩, Or.inl ?_, rfl⟩
  dsimp only
  simp only [rangeArgs_0, rangeArgs_1, rangeArgs_2]
  refine ⟨_, _, rfl, dropIn_framed u _ _ _ _, rfl, rfl, _, _, rfl, fun va hc => ?_, fun va hc m hm => ?_, ?_⟩
  · simp [hc]
  · simp [dropIn, hc] at hm
  · dsimp only
    refine ⟨rfl, hA, fun va hc => ⟨rec va hc, ?_⟩⟩
    have h8 : (BitVec.ofNat 64 madvFree).toNat = madvFree := by decide
    have hne : madvFree ≠ madvDontneed := by decide
    simp only [adviceEffect, h8, hne, ite_true]
    exact ⟨by simp [AddrSpaceSpec.content, space, dropIn, freeK, hc], fun _ => by simp [freeK, hc]⟩

/-- `brk(0)`, glibc's query: the current break, nothing changed. -/
theorem brkRow_query_admits (u : UserSide) (k : LinuxK) (tid : Nat) :
    ∃ e u', brkRow ⟨rangeArgs 0#64 0#64 0#64, u, k, tid⟩ (.done e u') ∧
      e.ret = .ok (BitVec.ofNat 64 k.brk) :=
  ⟨⟨.ok (BitVec.ofNat 64 k.brk), [], [], k, none⟩, keepU u _, ⟨_, _, rfl, keepU_framed u _ _ _ _, rfl,
    Or.inl ⟨rfl, rfl, rfl⟩⟩, rfl⟩

open Classical in
private def growK (k : LinuxK) (b : Buffer) (req : Nat) : LinuxK :=
  { k with regions := fun va => if b.Contains va then some ⟨dataPerms, .anon⟩ else k.regions va
           stored := fun va => if b.Contains va then some 0#8 else k.stored va
           brk := req }

/-- `brk(R)` growing the heap into free pages returns `R`. -/
theorem brkRow_grow_admits (u : UserSide) (k : LinuxK) (tid : Nat) (R : BitVec 64)
    (hs : k.startBrk ≤ R.toNat) (hg : pageRound k.brk ≤ pageRound R.toNat)
    (free : ∀ va, (brkRange k.brk R.toNat).Contains va → k.regions va = none) :
    ∃ e u', brkRow ⟨rangeArgs R 0#64 0#64, u, k, tid⟩ (.done e u') ∧ e.ret = .ok R := by
  refine ⟨⟨.ok R, [brkRange k.brk R.toNat], [brkRange k.brk R.toNat], growK k (brkRange k.brk R.toNat)
    R.toNat, none⟩, dropIn u (.ok R) (brkRange k.brk R.toNat), ⟨_, _, rfl, dropIn_framed u _ _ _ _, rfl, ?_⟩, rfl⟩
  dsimp only
  simp only [rangeArgs_0]
  refine Or.inr ⟨trivial, hs, trivial, _, _, rfl, fun va => ⟨fun hc => ?_, fun hc _ => ⟨free va hc, ?_, ?_⟩,
    fun _ hlt => absurd hg (Nat.not_le.mpr hlt)⟩⟩
  · simp [hc]
  · simp [hc]
  · simp [AddrSpaceSpec.content, space, growK, dropIn, hc]

end OSWitness.Linux.B1Witness
end
