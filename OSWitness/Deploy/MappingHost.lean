/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.MappingLaw

@[expose] public section
namespace OSWitness.Deploy.Mapping
set_option autoImplicit false

/-- Expected kernel release and upload signature from the deployment profile. -/
structure Upload where
  release : String
  signature : String
  deriving DecidableEq

/-- Values after the checker strips whitespace. A missing or unreadable
file prevents construction of a successful sample. -/
structure KernelSample where
  upload : Upload
  boot : String

/-- Match the host check's limited shape test. It does not parse a UUID. -/
def KernelSample.check (pin : Upload) (s : KernelSample) : Bool :=
  s.upload == pin && s.boot.length == 36 &&
    (s.boot.toList.filter (· == '-')).length == 4

/-- The two snapshots must be from the same boot. Their provenance, the
supervisor and the truth of the mapping law between samples remain open. -/
def sampled (pin : Upload) (pre finish : Option KernelSample) : Bool :=
  match pre, finish with
  | some a, some b => a.check pin && b.check pin && a.boot == b.boot
  | _, _ => false

def Evidence (pin : Upload) (pre finish : Option KernelSample)
    (c : Contract) (h : RunHistory) : Prop :=
  sampled pin pre finish = true ∧ Holds c h

end OSWitness.Deploy.Mapping
end
