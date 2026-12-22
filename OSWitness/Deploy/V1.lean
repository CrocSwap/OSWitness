/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.V1Defs
/-!
# The v1 standard deployment (DESIGN §7 `standard`, A-F12; lane B6, D1589). DRAFT.

The launch policy constrains a caller-supplied path and initial footprint.

What other lanes owe stays an explicit parameter of `v1Deploy`, never a `sorry`:
- the main thread's launch footprint (B5 launch; its grounding is `Premise.LaunchGround`, D2055);
- the chip and A-F5 agreement on the CPU set (Chip);
- R4 `maintains` (C0).

`Executes` is a parameter (E1, gate G-exec). `v1Deploy` passes it through and gives it no content.
-/
@[expose] public noncomputable section
namespace OSWitness.Deploy.V1
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false

/-- The v1 launch sets no glibc tunable, so `glibc.mem.decorate_maps` keeps its default 0, and glibc
`__set_vma_name` never issues PR_SET_VMA (m10-setvma; DESIGN 7 prctl options; burn-3 PrctlOther). -/
theorem v1_no_glibc_tunables (path : List UInt8) (fp : State → List Buffer) :
    ∀ e ∈ (v1LaunchCfg path fp).env, ¬ glibcTunablesPrefix.IsPrefix e := by
  simp [v1LaunchCfg]

/-- The v1 personality has no READ_IMPLIES_EXEC, so mmap and mprotect never add PROT_EXEC to a
PROT_READ request. -/
theorem v1Personality_no_rie : v1Personality &&& readImpliesExec = 0#32 := by decide

/-- Stock v1 carries no R1 endpoint samples. -/
theorem v1Memory_unreported (rule : ResidencySettings → Prop) :
    ¬ v1Memory.residency.Check rule rule := fun h => h

variable (O : OSContract)

/-- `v1Deploy` gives `Executes` no content: it is exactly the parameter (E1). -/
theorem v1Deploy_executes (path : List UInt8) (fp : State → List Buffer) (chip) (agree) (mt)
    (E : RealRun → Prop) : (v1Deploy O path fp chip agree mt E).Executes = E := rfl

/-- The v1 observer policy forces single step off at every admitted resume. -/
theorem quiet_no_singlestep (s : State) (h : v1Observers.Quiet s) : s.regs.PSTATE.SS = 0#1 :=
  h.1 rfl

/-- The v1 observer policy forces debug off at every admitted resume. -/
theorem quiet_debug_off (s : State) (h : v1Observers.Quiet s) : IsaWitness.Std.Debug.Off s :=
  h.2.1 rfl rfl

/-- v1 declares no synchronization locations, so at launch no address is one. -/
theorem launch_no_syncLocs (path : List UInt8) (fp : State → List Buffer) (s : State) (va : VA) :
    ¬ InBuffers ((v1LaunchCfg path fp).syncLocs0 s) va := by
  simp [v1LaunchCfg, InBuffers]

/-- The v1 deployment admits no external effect outside `EnvStep`: nothing like a tracer write. -/
theorem env_named (path fp chip agree mt E) {k : O.K} {tid u k' u'}
    (h : (v1Deploy O path fp chip agree mt E).envEffects k tid u k' u') : EnvStep O k tid u k' u' := h

end OSWitness.Deploy.V1
end
