/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.NoResidual

public section
namespace OSWitness.Standard
open OSWitness.Machine OSWitness.Deploy OSWitness.Deploy.NoResidual
open IsaWitness.ModelIface.Model (AccessDescriptor)
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.UserView
set_option autoImplicit false

variable {h : RunHistory} {input : Inputs} {tid : Nat} {pos : RunPoint} {va : VA}
  {s : State} {c : Cfg} {acc : AccessDescriptor}

/-- The descriptor and configuration are determined by this state alone. -/
theorem noResidualExact (clean : AtFetch s) (cfg : cfgAt s s.regs._PC = some c)
    (fetch : ifetchAcc s = some acc) :
    (translate c (memOf s) (accessOf acc true) s.regs._PC).residuals = [] := by
  obtain ⟨c',a',hc,ha,r⟩ := clean
  rw [Option.some.inj (cfg.symm.trans hc), Option.some.inj (fetch.symm.trans ha)]
  exact r

theorem noResidualPoint (law : Holds h input) (sel : input.selected tid pos va)
    (atPos : h.atPoint tid pos = some s) : s.regs._PC = va ∧ AtFetch s := by
  obtain ⟨u,hu,pc⟩ := law.2.1 tid pos va sel
  have e := Option.some.inj (hu.symm.trans atPos)
  subst u
  exact ⟨pc,law.2.2.2 tid pos s atPos (pc.symm ▸ sel)⟩

theorem noResidualOccupied (law : Holds h input) :
    ∃ tid pos s, h.atPoint tid pos = some s ∧ input.selected tid pos s.regs._PC ∧
      AtFetch s := by
  obtain ⟨tid,pos,v,sel⟩ := law.1
  obtain ⟨u,hu,rfl⟩ := law.2.1 tid pos v sel
  exact ⟨tid,pos,u,hu,sel,(noResidualPoint law sel hu).2⟩

theorem noResidualStart (law : Holds h input) (sel : input.selected tid .start va)
    (hs : h.run.start tid = some s) : AtFetch s := (noResidualPoint law sel hs).2

/-- Covers indexed user boundaries including a return from the kernel. -/
theorem noResidualBoundary {i : Nat} (law : Holds h input)
    (sel : input.selected tid (.boundary i) va) (hs : (h.run.states tid)[i]? = some s) :
    AtFetch s := (noResidualPoint law sel hs).2

theorem noResidualIntermediate {n i : Nat} (law : Holds h input)
    (sel : input.selected tid (.intermediate n i) va)
    (hs : (h.between tid n)[i]? = some s) : AtFetch s := (noResidualPoint law sel hs).2

/-- Any residual suffices, even when another alternative succeeds. -/
theorem noResidualReject {r : Residual} (sel : input.selected tid pos va)
    (hs : h.atPoint tid pos = some s) (cfg : cfgAt s s.regs._PC = some c)
    (fetch : ifetchAcc s = some acc)
    (bad : r ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).residuals) :
    ¬ Holds h input := by
  intro law
  rw [noResidualExact (noResidualPoint law sel hs).2 cfg fetch] at bad
  cases bad

end OSWitness.Standard
end
