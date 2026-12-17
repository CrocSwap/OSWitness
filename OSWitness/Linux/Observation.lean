/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.SigReturn
public import OSWitness.Linux.Faults
public import OSWitness.Contract.Family.Observation
/-!
# B7 Observation, Linux instance: DIT and SSBS across the kernel's non-call events (D1622)

`Contract/Family/Observation` covers calls: a completed or interrupted call keeps PSTATE.DIT and
PSTATE.SSBS. This file covers the other events that return to user:

* silent events (interrupt, preemption, migration): `silentWith` changes registers only by an rseq
  abort's PC, so DIT and SSBS are kept (`silent_keeps_dit_ssbs`);
* signal delivery to a handler: the handler runs with the interrupted thread's DIT and SSBS
  (`handlerEntry_keeps_dit_ssbs`); arch/arm64/kernel/signal.c `setup_return` changes only BTYPE, TCO
  and ZA/SM;
* `rt_sigreturn`: DIT and SSBS come from the frame's saved `pstate`. If those 8 bytes are what
  delivery wrote, the thread gets back the DIT and SSBS it had when the signal arrived, whatever the
  handler did to the live bits (`sigreturn_restores_dit_ssbs`).

GB10 evidence: `docs/B7-ditprobe.c` and `docs/B7-ditprobe.out` (Cortex-X925 and Cortex-A725), with
every DIT/SSBS combination preserved across these paths.

Deployment condition (named, not a premise): the model's context switch (`SwitchFrom`) resumes the
saved registers. Linux does that for SSBS only when every CPU implements FEAT_SSBS (the `ARM64_SSBS`
capability; arch/arm64/kernel/process.c `ssbs_thread_switch`). Otherwise
`spectre_v4_enable_task_mitigation` forces SSBS from the mitigation state. Both GB10 core types
implement it (measured). F-B7-1: `prctl(PR_SET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS, …)` rewrites
SSBS, which a framed result cannot state. It is outside v1 (DESIGN §7) and queued for Doug.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
namespace Observation
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- A silent event (interrupt, preemption, migration) keeps DIT and SSBS. -/
theorem silent_keeps_dit_ssbs {rseqOf : LinuxK → Nat → Option RseqReg} {u : UserSide}
    {k : LinuxK} {tid : Nat} {u' : UserSide} {k' : LinuxK}
    (h : silentWith rseqOf u k tid u' k') :
    u'.regs.dit = u.regs.dit ∧ u'.regs.ssbs = u.regs.ssbs := by
  obtain ⟨hr, -⟩ := h
  unfold RseqUpdate at hr
  split at hr
  · subst hr; exact ⟨rfl, rfl⟩
  · obtain ⟨-, -, -, hm⟩ := hr
    split at hm
    · split at hm
      · rcases hm with hm | hm <;> (rw [hm]; exact ⟨rfl, rfl⟩)
      · rw [hm]; exact ⟨rfl, rfl⟩
    · rw [hm]; exact ⟨rfl, rfl⟩

/-- A signal handler is entered with the interrupted thread's DIT and SSBS. -/
theorem handlerEntry_keeps_dit_ssbs {vdso : VA} {u : UserSide} {k : LinuxK} {tid n : Nat}
    {u' : UserSide} {k' : LinuxK} (h : HandlerEntry vdso u k tid n u' k') :
    u'.regs.dit = u.regs.dit ∧ u'.regs.ssbs = u.regs.ssbs := by
  obtain ⟨-, -, -, -, -, -, -, hregs, -⟩ := h
  rw [hregs]; exact ⟨rfl, rfl⟩

/-- `rt_sigreturn` sets DIT and SSBS from the frame's saved `pstate` (at SP + 576). If delivery
saved registers `r` there (`PstateSaved`) and those bytes still hold, the thread returns with `r`'s
DIT and SSBS. A handler that flips the live bits does not leak past `sigreturn`. -/
theorem sigreturn_restores_dit_ssbs {m : VA → Option (BitVec 8)} {r : UserRegs}
    {u : UserSide} {k : LinuxK} {tid : Nat} {u' : UserSide} {k' : LinuxK}
    (hsaved : PstateSaved m (u.regs.sp + 576#64) r)
    (hsame : readLE u.mem (u.regs.sp + 576#64) 8 = readLE m (u.regs.sp + 576#64) 8)
    (h : sigreturnWith u k tid u' k') :
    u'.regs.dit = r.dit ∧ u'.regs.ssbs = r.ssbs := by
  obtain ⟨p, hp, -, -, -, -, hd, hs, -⟩ := hsaved
  obtain ⟨-, -, mask, sp, pc, ps, fpsr, fpcr, g, v, -, -, -, -, hps, -, -, -, -, -, -, hregs, -⟩ := h
  have : ps = p := by
    have h1 := hps
    rw [hsame, hp] at h1
    exact (Option.some.inj h1).symm
  subst this
  rw [hregs]
  exact ⟨hd, hs⟩

/-- Determinism of `rt_sigreturn` on the user side (design 2c, reviewer-3 M1): the restored user
state is a function of the pre-state. Every restored register is read from the frame at SP, and
memory and map are kept. So two runs that agree on the frame bytes and the registers return to
the same user state. -/
theorem sigreturn_user_deterministic {u : UserSide} {k : LinuxK} {tid : Nat}
    {u₁ u₂ : UserSide} {k₁ k₂ : LinuxK}
    (h₁ : sigreturnWith u k tid u₁ k₁) (h₂ : sigreturnWith u k tid u₂ k₂) : u₁ = u₂ := by
  obtain ⟨-, -, mask, sp, pc, ps, fpsr, fpcr, g, v, -, hg, hsp, hpc, hps, -, hfpsr, hfpcr, hv,
    hmem, hmap, hregs, -⟩ := h₁
  obtain ⟨-, -, mask', sp', pc', ps', fpsr', fpcr', g', v', -, hg', hsp', hpc', hps', -, hfpsr',
    hfpcr', hv', hmem', hmap', hregs', -⟩ := h₂
  have e1 : sp = sp' := Option.some.inj (hsp.symm.trans hsp')
  have e2 : pc = pc' := Option.some.inj (hpc.symm.trans hpc')
  have e3 : ps = ps' := Option.some.inj (hps.symm.trans hps')
  have e4 : fpsr = fpsr' := Option.some.inj (hfpsr.symm.trans hfpsr')
  have e5 : fpcr = fpcr' := Option.some.inj (hfpcr.symm.trans hfpcr')
  have e6 : g = g' := funext fun j => Option.some.inj ((hg j).symm.trans (hg' j))
  have e7 : v = v' := funext fun j => Option.some.inj ((hv j).symm.trans (hv' j))
  subst e1 e2 e3 e4 e5 e6 e7
  have hr : u₁.regs = u₂.regs := hregs.trans hregs'.symm
  cases u₁; cases u₂
  simp only at hmem hmap hr hmem' hmap'
  subst hr
  rw [hmem, hmem', hmap, hmap']

/-- Determinism transfers DIT/SSBS: whatever the kernel's choice in `K`, `rt_sigreturn` from the
same frame restores the same DIT and SSBS. -/
theorem sigreturn_dit_ssbs_deterministic {u : UserSide} {k : LinuxK} {tid : Nat}
    {u₁ u₂ : UserSide} {k₁ k₂ : LinuxK}
    (h₁ : sigreturnWith u k tid u₁ k₁) (h₂ : sigreturnWith u k tid u₂ k₂) :
    u₁.regs.dit = u₂.regs.dit ∧ u₁.regs.ssbs = u₂.regs.ssbs := by
  rw [sigreturn_user_deterministic h₁ h₂]; exact ⟨rfl, rfl⟩

end Observation
end OSWitness.Linux
end
