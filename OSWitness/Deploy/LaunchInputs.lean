/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Interface

@[expose] public section
namespace OSWitness.Deploy
set_option autoImplicit false

/-- Inputs provided at exec, including the observed descriptor set after
close-on-exec and the resource limits selected for verification. The caller
supplies exact argv and environment bytes. A log of names alone cannot. -/
structure LaunchInputs where
  argv : List (List UInt8)
  env : List (List UInt8)
  openFds : List Nat
  limits : Nat → Nat × Nat
  files : List (List UInt8)

def LaunchInputs.Matches (readback : LaunchInputs) (cfg : LaunchConfig) : Prop :=
  readback.argv = cfg.argv ∧ readback.env = cfg.env ∧
  readback.openFds = cfg.openFds ∧ readback.files = cfg.files ∧
  ∀ r soft hard, (r, soft, hard) ∈ cfg.rlimits → readback.limits r = (soft, hard)

end OSWitness.Deploy
end
