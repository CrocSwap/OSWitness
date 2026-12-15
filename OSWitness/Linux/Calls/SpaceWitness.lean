/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Mmap
public import OSWitness.Linux.Calls.Munmap
public import OSWitness.Linux.Calls.Mprotect
/-!
# B1 Space: positive (satisfiability) witnesses (burn-3 B1 review, required before freeze)

Each row admits the kernel's real outcome on the signer's paths (mimalloc):
- `mmap(A, 4096, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)` at a free aligned `A`
  returns `A`, records one anonymous read-write page that reads as zero (not yet faulted in);
- `munmap(A, n)` of an aligned, non-stack-reserve range returns 0 and drops its pages;
- `mprotect(A, n, PROT_READ)` of a recorded range returns 0 and reprotects every page.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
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
    (k' : K) : CallEffect.Framed ⟨ret, ws, [b], k'⟩ u (dropIn u ret b) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro va _
    by_cases hc : b.Contains va
    · right; right; simp [dropIn, hc]
    · left; simp [dropIn, hc]
  · intro va hva
    have hc : ¬ b.Contains va := fun h => hva ((inBuffers_single b va).2 h)
    simp only [dropIn, hc, if_false]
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
    ∃ e u', mmapRow ⟨anonArgs A, u, k, tid⟩ (.done e u') := by
  refine ⟨⟨.ok A, [⟨A, 4096⟩], [⟨A, 4096⟩], anonK k ⟨A, 4096⟩⟩, dropIn u (.ok A) ⟨A, 4096⟩,
    ⟨_, _, rfl, dropIn_framed u _ _ _ _, rfl, ?_⟩⟩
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
    (noRes : ∀ va, (⟨A, pageRound L.toNat⟩ : Buffer).Contains va → ¬ k.stackReserve va) :
    ∃ e u', munmapRow ⟨rangeArgs A L 0#64, u, k, tid⟩ (.done e u') := by
  refine ⟨⟨.ok 0#64, [], [⟨A, pageRound L.toNat⟩], unmapK k ⟨A, pageRound L.toNat⟩⟩,
    dropIn u (.ok 0#64) ⟨A, pageRound L.toNat⟩, ⟨_, _, rfl, dropIn_framed u _ _ _ _, rfl, ?_⟩⟩
  dsimp only
  simp only [rangeArgs_0, rangeArgs_1]
  refine ⟨trivial, hA, hL, trivial, _, _, rfl, fun va => ⟨fun hc _ => ?_, fun hc h => absurd h (noRes va hc),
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
    (rec : ∀ va, (⟨A, pageRound L.toNat⟩ : Buffer).Contains va → k.regions va ≠ none) :
    ∃ e u', mprotectRow ⟨rangeArgs A L P, u, k, tid⟩ (.done e u') := by
  refine ⟨⟨.ok 0#64, [], [⟨A, pageRound L.toNat⟩], reprotectK k P ⟨A, pageRound L.toNat⟩⟩,
    dropIn u (.ok 0#64) ⟨A, pageRound L.toNat⟩, ⟨_, _, rfl, dropIn_framed u _ _ _ _, rfl, rfl, ?_⟩⟩
  dsimp only
  simp only [rangeArgs_0, rangeArgs_1, rangeArgs_2]
  refine ⟨_, rfl, fun va hc => by simp [hc], fun va hc m hm => ?_, trivial, hA, fun va hc => ?_⟩
  · simp [dropIn, hc] at hm
  · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp (rec va hc)
    exact ⟨r, hr, by simp [hc, hr]⟩

end OSWitness.Linux
end
