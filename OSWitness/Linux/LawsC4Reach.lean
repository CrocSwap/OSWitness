/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Faults
public import OSWitness.Contract.Effects
public import OSWitness.Linux.LawsC4Facts
public import OSWitness.Linux.LifeWitness
public import OSWitness.Linux.Calls.SpaceWitness
/-!
# A reachable `SilentConfined` rseq witness (D2049, boss 084521 (ii))

`linuxOS_silent_rseq_changes` (Linux/LawsC4Witness) builds its kernel state by hand. Here the
state is reached:
1. a launch: `linuxLaunch.init s k0 tid`. `k0` is a launch kernel with no region, no stored byte,
   no stack reserve, no rseq registration and no lazy-free byte (what `execve` of a static image
   leaves before its first `mmap`; `LaunchK` pins none of these beyond the stack-reserve clause);
2. `mmap(A, 4096, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS)` through the Linux call table,
   returning `A = 0x100000` (page-aligned, above Linux's default `mmap_min_addr` 0x10000);
3. `rseq(A, 32, 0, RSEQ_SIG)` through the call table, returning 0;
4. a silent event from the kernel state the call leaves that changes `cpu_id` (`A + 4`, a kernel
   field of the registration).

At the silent event the registered area `A .. A + 31` lies in a writable anonymous region of the
kernel state, so Linux's `rseq_update_cpu_id` write (`put_user`, which faults the page in) succeeds
and the event is silent on Linux too (burn-5 C1 on 98ca3f6). The rseq call's own
post-state carries the registration, and the mmap call's post-state carries the region.

Not modeled: the user step between the rseq call and the silent event that stores zeros to the area
(the user side keeps the rseq call's registers and mapping and changes only memory), and seccomp
admission (both calls are taken at row level, `calls.row`).
`k0` also has no text or stack region, unlike a real `execve` (burn-5 LOW): `LaunchK` admits it,
and the rseq area is disjoint from where those regions would lie, so nothing here depends on it.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
open OSWitness.Linux.B1Witness (anonArgs anonArgs_0 anonArgs_1 anonArgs_2 anonArgs_3 pageRound_4096)
set_option autoImplicit false

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)

private theorem cpuId_in_fields' :
    InBuffers (linuxRseq 0x100000#64).kernelFields 0x100004#64 :=
  ⟨⟨0x100000#64 + 4#64, 4⟩, by simp [linuxRseq], 0, by decide, by decide⟩

private theorem rseqCs_not_cpuId' :
    ∀ i, i < 8 → 0x100008#64 + BitVec.ofNat 64 i ≠ 0x100004#64 := by
  decide

/-- The rseq silent change at any kernel state with a registration at `0x100000` for `tid` and no
lazy-free byte. -/
theorem linuxOS_silent_rseq_at (k : LinuxK) (tid : Nat) (l : Nat) (sg : BitVec 32)
    (hreg : k.rseqReg tid = some (0x100000#64, l, sg)) (hlf : ∀ va, ¬ k.lazyFree va)
    (hw : ∀ a, (⟨0x100000#64, 32⟩ : Buffer).Contains a →
      ∃ r, k.regions a = some r ∧ r.perms.write = true)
    (u1 : UserSide) :
    ∃ u u' va, u.regs = u1.regs ∧ u.map = u1.map ∧
      (linuxOS vvar vdso fa).faults.silent u k tid u' k ∧
      (linuxOS vvar vdso fa).space.content k u' va ≠ (linuxOS vvar vdso fa).space.content k u va ∧
      ¬ (linuxOS vvar vdso fa).space.lazyFree k va := by
  have hro : linuxRseqOf k tid = some (linuxRseq 0x100000#64) := by simp [linuxRseqOf, hreg]
  let u : UserSide := { u1 with mem := fun _ => some 0#8 }
  let u' : UserSide :=
    { u with mem := fun va => if va = 0x100004#64 then some 1#8 else some 0#8 }
  have hcrit : (linuxRseq 0x100000#64).critical (fun _ => some 0#8) = none := by decide
  have hcs : (0x100000#64 : VA) + 8#64 = 0x100008#64 := by decide
  refine ⟨u, u', 0x100004#64, rfl, rfl,
    ⟨?_, ⟨k.stored, k.lazyFree,
      silentK_of_writable _ (by rw [hro]; exact rseqWritable_linux _ _ hw)
        (by rw [hro]; exact rseqRedirect_of_critical _ hcrit)⟩, ?_, ?_, fun _ h => h⟩, ?_, hlf _⟩
  · show RseqUpdate (linuxRseqOf k tid) u u'
    rw [hro]
    refine ⟨fun va hva => ?_, rfl, ?_, ?_⟩
    · show (if va = 0x100004#64 then some 1#8 else some 0#8) = some 0#8
      have : va ≠ 0x100004#64 := fun h => hva (h ▸ inBuffersT_of_inBuffers cpuId_in_fields')
      simp [this]
    · intro b hb
      simp only [linuxRseq, List.mem_singleton] at hb
      subst hb
      refine .inr fun i hi => ?_
      show (if 0x100000#64 + 8#64 + BitVec.ofNat 64 i = 0x100004#64 then some 1#8
        else some 0#8) = some 0#8
      rw [hcs]
      simp [rseqCs_not_cpuId' i hi]
    · show (match (linuxRseq 0x100000#64).critical (fun _ => some 0#8) with
        | some (start, len, abort) =>
            if start ≤ u.regs.pc.toNat ∧ u.regs.pc.toNat < start + len then
              u'.regs = { u.regs with pc := BitVec.ofNat 64 abort } ∨
                u'.regs = u.regs
            else u'.regs = u.regs
        | none => u'.regs = u.regs)
      rw [hcrit]
  · intro va hva
    refine .inl ?_
    have : va ≠ 0x100004#64 := fun h =>
      hva ⟨(0x100000#64, l, sg), hreg, h ▸ inBuffersT_of_inBuffers cpuId_in_fields'⟩
    show ((if va = 0x100004#64 then some 1#8 else some 0#8) <|> k.stored va) =
      ((some 0#8 : Option (BitVec 8)) <|> k.stored va)
    simp [this]
  · intro a ha
    rw [hreg] at ha
    cases ha
    refine .inl ?_
    have e : ∀ i, i < 8 → (space.content k u') (0x100008#64 + BitVec.ofNat 64 i) =
        (space.content k u) (0x100008#64 + BitVec.ofNat 64 i) := by
      intro i hi
      show ((if 0x100008#64 + BitVec.ofNat 64 i = 0x100004#64 then some 1#8 else some 0#8) <|> _) =
        ((some 0#8 : Option (BitVec 8)) <|> _)
      simp [rseqCs_not_cpuId' i hi]
    show readLE (space.content k u') (0x100000#64 + 8#64) 8 =
      readLE (space.content k u) (0x100000#64 + 8#64) 8
    rw [hcs]
    simp only [readLE]
    have := e 0 (by decide); have := e 1 (by decide); have := e 2 (by decide)
    have := e 3 (by decide); have := e 4 (by decide); have := e 5 (by decide)
    have := e 6 (by decide); have := e 7 (by decide)
    simp_all
  · show ((if (0x100004#64 : VA) = 0x100004#64 then some 1#8 else some 0#8) <|>
        k.stored 0x100004#64) ≠ ((some 0#8 : Option (BitVec 8)) <|> k.stored 0x100004#64)
    simp

/-- **D2049, reachable**: a launch; `mmap` of one anonymous read-write page at `0x100000` through
the Linux call table; `rseq(0x100000, 32, 0, RSEQ_SIG)` through the call table, completing with 0
(`0xd428bc00` is arm64 glibc's little-endian `RSEQ_SIG`,
sysdeps/unix/sysv/linux/aarch64/bits/rseq.h);
and a silent event from the kernel state that call leaves, whose content change is in the
registered area's `cpu_id` and not lazy-free, with the area in a writable anonymous region. Between
the call and the silent event the user side changes only memory. -/
theorem linuxOS_silent_rseq_reachable : ∃ s k0 tid e1 u1 e2 u2 u u' va,
    (linuxOS vvar vdso fa).launch.init s k0 tid ∧
    (linuxOS vvar vdso fa).calls.row nrMmap = some mmapRow ∧
    mmapRow ⟨anonArgs 0x100000#64, userSide s, k0, tid⟩ (.done e1 u1) ∧
    e1.ret = .ok 0x100000#64 ∧
    (linuxOS vvar vdso fa).calls.row nrRseq = some rseqRow ∧
    rseqRow ⟨args4 0x100000#64 32#64 0#64 0xd428bc00#64, u1, e1.k', tid⟩ (.done e2 u2) ∧
    e2.ret = .ok 0#64 ∧
    (∀ a, (⟨0x100000#64, 32⟩ : Buffer).Contains a →
      e2.k'.regions a = some ⟨protPerms 3#64, .anon⟩) ∧ (protPerms 3#64).write = true ∧
    u.regs = u2.regs ∧ u.map = u2.map ∧
    (linuxOS vvar vdso fa).faults.silent u e2.k' tid u' e2.k' ∧
    (linuxOS vvar vdso fa).space.content e2.k' u' va ≠
      (linuxOS vvar vdso fa).space.content e2.k' u va ∧
    ¬ (linuxOS vvar vdso fa).space.lazyFree e2.k' va := by
  obtain ⟨s, k00, tid, h⟩ := B5Witness.linuxLaunch_init_admits
  let k0 : LinuxK :=
    { k00 with rseqReg := fun _ => none, lazyFree := fun _ => False, regions := fun _ => none,
               stored := fun _ => none, stackReserve := fun _ => False }
  have hinit : linuxLaunch.init s k0 tid := by
    obtain ⟨h1, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -, a11, a12⟩, h3⟩ := h
    exact ⟨h1, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, fun _ h => h.elim, a11, a12⟩, h3⟩
  -- mmap
  obtain ⟨e1, u1, hrow1, hret1⟩ :=
    B1Witness.mmapRow_anon_admits (userSide s) k0 tid 0x100000#64 (by decide) (fun _ _ => rfl)
  have hm1 := hrow1
  obtain ⟨e1', u1', hr1, -, -, hm1⟩ := hm1
  cases hr1
  rw [hret1] at hm1
  have h1 : (4096#64).toNat = 4096 := by decide
  have fp : ((0x22#64).getLsbD 1 && !(0x22#64).getLsbD 0) = true := by decide
  have f5 : (0x22#64).getLsbD 5 = true := by decide
  simp only [anonArgs_0, anonArgs_1, anonArgs_2, anonArgs_3, h1, pageRound_4096, fp, f5]
    at hm1
  obtain ⟨-, -, -, -, -, -, -, -, -, hpriv, R, S, T, hk1⟩ := hm1
  have hreg1 : ∀ a, (⟨0x100000#64, 4096⟩ : Buffer).Contains a →
      e1.k'.regions a = some ⟨protPerms 3#64, .anon⟩ := by
    intro a ha
    obtain ⟨⟨b, hb, hreg⟩, -⟩ := hpriv trivial a (Buffer.containsT_of_contains ha)
    simp [privateBacking] at hb
    rw [hreg, ← hb]
  -- rseq
  obtain ⟨e2, u2, hrow2, hret2⟩ :=
    B5Witness.rseqRow_register_admits u1 e1.k' tid 0x100000#64 0xd428bc00#64
      (by rw [hk1])
  have hm2 := hrow2
  obtain ⟨e2', u2', hr2, -, -, -, hm2⟩ := hm2
  cases hr2
  rw [hret2] at hm2
  obtain ⟨-, reg, hk2, -, -, hreg2⟩ := hm2
  have h32 : (32#64).toNat % 2 ^ 32 = 32 := by decide
  have hu : (0#64).getLsbD 0 = false := by decide
  simp only [args4_0, args4_1, args4_2, args4_3, h32, hu] at hreg2
  obtain ⟨-, hreg2⟩ := hreg2 trivial
  have hreg' : e2.k'.rseqReg tid = some (0x100000#64, 32, (0xd428bc00#64).setWidth 32) := by
    rw [hk2]; exact hreg2
  have hlf : ∀ va, ¬ e2.k'.lazyFree va := by rw [hk2, hk1]; exact fun _ h => h
  have hregions : ∀ a, (⟨0x100000#64, 32⟩ : Buffer).Contains a →
      e2.k'.regions a = some ⟨protPerms 3#64, .anon⟩ := by
    intro a ⟨i, hi, ha⟩
    rw [hk2]
    exact hreg1 a ⟨i, Nat.lt_of_lt_of_le hi (by decide), ha⟩
  obtain ⟨u, u', va, hr1, hm1, hs, hc, hl⟩ :=
    linuxOS_silent_rseq_at vvar vdso fa e2.k' tid 32 _ hreg' hlf
      (fun a ha => ⟨_, hregions a ha, by decide⟩) u2
  exact ⟨s, k0, tid, e1, u1, e2, u2, u, u', va, hinit, rfl, hrow1, hret1, rfl, hrow2, hret2,
    hregions, rfl, hr1, hm1, hs, hc, hl⟩

end OSWitness.Linux
end
