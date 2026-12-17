/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.LawsC4Facts
public import OSWitness.Linux.LifeWitness
/-!
# A reachable `SilentConfined` rseq witness (D2049, boss 084521 (ii))

`linuxOS_silent_rseq_changes` (Linux/LawsC4Witness) builds its kernel state by hand. Here the
state is reached:
1. a launch: `linuxLaunch.init s k0 tid`, with `k0` a launch kernel with no rseq registration and
   no lazy-free byte (what `execve` leaves; `LaunchK` does not pin either field, so this is a
   launch the spine admits);
2. the call `rseq(0, 32, 0, RSEQ_SIG)` through the Linux call table (`linuxCalls.row 293`),
   which completes with 0 and leaves the kernel state `k1 := e.k'`;
3. a silent event from `k1` that changes `cpu_id` (offset 4, a kernel field of the registration).

Between steps 2 and 3, user code stores zeros to the area (the user side `u` keeps `u1`'s registers
and mapping and changes only memory, as user stores do); that user step is not modeled here.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)

private theorem cpuId_in_fields' : InBuffers (linuxRseq 0#64).kernelFields 4#64 :=
  ⟨⟨0#64 + 4#64, 4⟩, by simp [linuxRseq], 0, by decide, by decide⟩

private theorem rseqCs_not_cpuId' : ∀ i, i < 8 → 8#64 + BitVec.ofNat 64 i ≠ 4#64 := by
  decide

/-- The rseq silent change at any kernel state with a registration at 0 for `tid` and no lazy-free
byte. -/
theorem linuxOS_silent_rseq_at (k : LinuxK) (tid : Nat) (l : Nat) (sg : BitVec 32)
    (hreg : k.rseqReg tid = some (0#64, l, sg)) (hlf : ∀ va, ¬ k.lazyFree va) (u1 : UserSide) :
    ∃ u u' va, u.regs = u1.regs ∧ u.map = u1.map ∧
      (linuxOS vvar vdso fa).faults.silent u k tid u' k ∧
      (linuxOS vvar vdso fa).space.content k u' va ≠ (linuxOS vvar vdso fa).space.content k u va ∧
      ¬ (linuxOS vvar vdso fa).space.lazyFree k va := by
  have hro : linuxRseqOf k tid = some (linuxRseq 0#64) := by simp [linuxRseqOf, hreg]
  let u : UserSide := { u1 with mem := fun _ => some 0#8 }
  let u' : UserSide := { u with mem := fun va => if va = 4#64 then some 1#8 else some 0#8 }
  have hcrit : (linuxRseq 0#64).critical (fun _ => some 0#8) = none := by decide
  refine ⟨u, u', 4#64, rfl, rfl, ⟨?_, ⟨k.stored, k.lazyFree, rfl⟩, ?_, ?_, fun _ h => h⟩, ?_,
    hlf _⟩
  · show RseqUpdate (linuxRseqOf k tid) u u'
    rw [hro]
    refine ⟨fun va hva => ?_, rfl, ?_, ?_⟩
    · show (if va = 4#64 then some 1#8 else some 0#8) = some 0#8
      have : va ≠ 4#64 := fun h => hva (h ▸ cpuId_in_fields')
      simp [this]
    · intro b hb
      simp only [linuxRseq, List.mem_singleton] at hb
      subst hb
      refine .inr fun i hi => ?_
      show (if 0#64 + 8#64 + BitVec.ofNat 64 i = 4#64 then some 1#8 else some 0#8) = some 0#8
      simp [rseqCs_not_cpuId' i hi]
    · show (match (linuxRseq 0#64).critical (fun _ => some 0#8) with
        | some (start, len, abort) =>
            if start ≤ u.regs.pc.toNat ∧ u.regs.pc.toNat < start + len then
              u'.regs = { u.regs with pc := BitVec.ofNat 64 abort }
            else u'.regs = u.regs
        | none => u'.regs = u.regs)
      rw [hcrit]
  · intro va hva
    refine .inl ?_
    have : va ≠ 4#64 := fun h => hva ⟨(0#64, l, sg), hreg, h ▸ cpuId_in_fields'⟩
    show ((if va = 4#64 then some 1#8 else some 0#8) <|> k.stored va) =
      ((some 0#8 : Option (BitVec 8)) <|> k.stored va)
    simp [this]
  · intro a ha
    rw [hreg] at ha
    cases ha
    refine .inl ?_
    have e : ∀ i, i < 8 → (space.content k u') (0#64 + 8#64 + BitVec.ofNat 64 i) =
        (space.content k u) (0#64 + 8#64 + BitVec.ofNat 64 i) := by
      intro i hi
      show ((if 0#64 + 8#64 + BitVec.ofNat 64 i = 4#64 then some 1#8 else some 0#8) <|> _) =
        ((some 0#8 : Option (BitVec 8)) <|> _)
      simp [rseqCs_not_cpuId' i hi]
    show readLE (space.content k u') (0#64 + 8#64) 8 = readLE (space.content k u) (0#64 + 8#64) 8
    simp only [readLE]
    have := e 0 (by decide); have := e 1 (by decide); have := e 2 (by decide)
    have := e 3 (by decide); have := e 4 (by decide); have := e 5 (by decide)
    have := e 6 (by decide); have := e 7 (by decide)
    simp_all
  · show ((if (4#64 : VA) = 4#64 then some 1#8 else some 0#8) <|> k.stored 4#64) ≠
      ((some 0#8 : Option (BitVec 8)) <|> k.stored 4#64)
    simp

/-- **D2049, reachable**: a launch; the call `rseq(0, 32, 0, RSEQ_SIG)` through the Linux call
table, completing with 0 (`0xd428bc00` is arm64 glibc's little-endian `RSEQ_SIG`,
sysdeps/unix/sysv/linux/aarch64/bits/rseq.h); and a silent event from the kernel state that call
leaves, whose content change is in the registered area's `cpu_id` and not lazy-free. Between the
call and the silent event the user side changes only memory (`u.regs = u1.regs`,
`u.map = u1.map`). -/
theorem linuxOS_silent_rseq_reachable : ∃ s k0 tid e u1 u u' va,
    (linuxOS vvar vdso fa).launch.init s k0 tid ∧
    (linuxOS vvar vdso fa).calls.row nrRseq = some rseqRow ∧
    rseqRow ⟨args4 0#64 32#64 0#64 0xd428bc00#64, userSide s, k0, tid⟩ (.done e u1) ∧
    e.ret = .ok 0#64 ∧ u.regs = u1.regs ∧ u.map = u1.map ∧
    (linuxOS vvar vdso fa).faults.silent u e.k' tid u' e.k' ∧
    (linuxOS vvar vdso fa).space.content e.k' u' va ≠
      (linuxOS vvar vdso fa).space.content e.k' u va ∧
    ¬ (linuxOS vvar vdso fa).space.lazyFree e.k' va := by
  obtain ⟨s, k00, tid, h⟩ := B5Witness.linuxLaunch_init_admits
  let k0 : LinuxK := { k00 with rseqReg := fun _ => none, lazyFree := fun _ => False }
  have hinit : linuxLaunch.init s k0 tid := h
  obtain ⟨e, u1, hrow, hret⟩ :=
    B5Witness.rseqRow_register_admits (userSide s) k0 tid 0#64 0xd428bc00#64 rfl
  have hrow' := hrow
  obtain ⟨e', u'', hr, -, -, -, hm⟩ := hrow'
  cases hr
  rw [hret] at hm
  obtain ⟨-, reg, hk, -, -, hreg⟩ := hm
  have h32 : (32#64).toNat % 2 ^ 32 = 32 := by decide
  have hu : (0#64).getLsbD 0 = false := by decide
  simp only [args4_0, args4_1, args4_2, args4_3, h32, hu] at hreg
  obtain ⟨-, hreg⟩ := hreg trivial
  have hreg' : e.k'.rseqReg tid = some (0#64, 32, (0xd428bc00#64).setWidth 32) := by
    rw [hk]; exact hreg
  have hlf : ∀ va, ¬ e.k'.lazyFree va := by rw [hk]; exact fun _ h => h
  obtain ⟨u, u', va, hr1, hm1, hs, hc, hl⟩ :=
    linuxOS_silent_rseq_at vvar vdso fa e.k' tid 32 _ hreg' hlf u1
  exact ⟨s, k0, tid, e, u1, u, u', va, hinit, rfl, hrow, hret, hr1, hm1, hs, hc, hl⟩

end OSWitness.Linux
end
