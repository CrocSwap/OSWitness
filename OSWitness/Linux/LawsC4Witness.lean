/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Faults
public import OSWitness.Contract.Effects
public import OSWitness.Linux.LawsC4Facts
/-!
# A second `SilentConfined` witness: the rseq disjunct (D2049)

`linuxOS_silent_changes` (Linux/LawsC4Facts) meets `SilentConfined` through its lazy-free disjunct.
`linuxOS_silent_rseq_changes` meets it through the other one: the thread has a `struct rseq`
registered at 0, the silent event updates `cpu_id` (offset 4, a kernel field) from 0 to 1, and the
changed byte is not lazy-free, so only the rseq disjunct can account for it.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)

private theorem cpuId_in_fields : InBuffers (linuxRseq 0#64).kernelFields 4#64 :=
  ⟨⟨0#64 + 4#64, 4⟩, by simp [linuxRseq], 0, by decide, by decide⟩

private theorem rseqCs_not_cpuId : ∀ i, i < 8 → 8#64 + BitVec.ofNat 64 i ≠ 4#64 := by
  decide

/-- D2049 witness for the rseq disjunct of `SilentConfined`: a Linux silent event whose content
change is in the thread's rseq kernel fields, at a byte that is not lazy-free. -/
theorem linuxOS_silent_rseq_changes : ∃ u k tid u' k' va,
    (linuxOS vvar vdso fa).faults.silent u k tid u' k' ∧
    (linuxOS vvar vdso fa).space.content k' u' va ≠
      (linuxOS vvar vdso fa).space.content k u va ∧
    ¬ (linuxOS vvar vdso fa).space.lazyFree k va := by
  obtain ⟨s, k0, tid, -⟩ := B5Witness.linuxLaunch_init_admits
  let u : UserSide := { userSide s with mem := fun _ => some 0#8 }
  let u' : UserSide := { u with mem := fun va => if va = 4#64 then some 1#8 else some 0#8 }
  let k : LinuxK :=
    { k0 with
      lazyFree := fun _ => False
      regions := fun _ => some ⟨protPerms 3#64, .anon⟩
      rseqReg := fun _ => some (0#64, 32, 0#32) }
  have hcrit : (linuxRseq 0#64).critical (fun _ => some 0#8) = none := by decide
  refine ⟨u, k, tid, u', k, 4#64, ⟨?_, ⟨k.stored, k.lazyFree,
    silentK_of_writable _ (rseqWritable_linux _ _ fun _ _ => ⟨_, rfl, by decide⟩)
      (rseqRedirect_of_critical _ hcrit)⟩, ?_, ?_,
    fun _ h => h⟩, ?_,
    fun h => h⟩
  · show RseqUpdate (some (linuxRseq 0#64)) u u'
    refine ⟨fun va hva => ?_, rfl, ?_, ?_⟩
    · show (if va = 4#64 then some 1#8 else some 0#8) = some 0#8
      have : va ≠ 4#64 := fun h => hva (h ▸ (inBuffersT_of_inBuffers cpuId_in_fields))
      simp [this]
    · intro b hb
      simp only [linuxRseq, List.mem_singleton] at hb
      subst hb
      refine .inr fun i hi => ?_
      show (if 0#64 + 8#64 + BitVec.ofNat 64 i = 4#64 then some 1#8 else some 0#8) = some 0#8
      simp [rseqCs_not_cpuId i hi]
    · show (match (linuxRseq 0#64).critical (fun _ => some 0#8) with
        | some (start, len, abort) =>
            if start ≤ u.regs.pc.toNat ∧ u.regs.pc.toNat < start + len then
              u'.regs = { u.regs with pc := BitVec.ofNat 64 abort } ∨
                u'.regs = u.regs
            else u'.regs = u.regs
        | none => u'.regs = u.regs)
      rw [hcrit]
  · intro va hva
    refine .inl ?_
    have : va ≠ 4#64 := fun h =>
      hva ⟨(0#64, 32, 0#32), rfl, h ▸ (inBuffersT_of_inBuffers cpuId_in_fields)⟩
    show ((if va = 4#64 then some 1#8 else some 0#8) <|> k.stored va) =
      ((some 0#8 : Option (BitVec 8)) <|> k.stored va)
    simp [this]
  · intro a ha
    cases ha
    refine .inl ?_
    have e : ∀ i, i < 8 → (space.content k u') (0#64 + 8#64 + BitVec.ofNat 64 i) =
        (space.content k u) (0#64 + 8#64 + BitVec.ofNat 64 i) := by
      intro i hi
      show ((if 0#64 + 8#64 + BitVec.ofNat 64 i = 4#64 then some 1#8 else some 0#8) <|> _) =
        ((some 0#8 : Option (BitVec 8)) <|> _)
      simp [rseqCs_not_cpuId i hi]
    show readLE (space.content k u') (0#64 + 8#64) 8 = readLE (space.content k u) (0#64 + 8#64) 8
    simp only [readLE]
    have := e 0 (by decide); have := e 1 (by decide); have := e 2 (by decide)
    have := e 3 (by decide); have := e 4 (by decide); have := e 5 (by decide)
    have := e 6 (by decide); have := e 7 (by decide)
    simp_all [BitVec.add_assoc]
  · show (some 1#8 : Option (BitVec 8)) ≠ some 0#8
    decide

end OSWitness.Linux
end
