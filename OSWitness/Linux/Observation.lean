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
  · obtain ⟨-, -, hm⟩ := hr
    split at hm
    · split at hm <;> (rw [hm]; exact ⟨rfl, rfl⟩)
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

end Observation
end OSWitness.Linux
end
