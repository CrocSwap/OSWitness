/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.VdsoRunInputs
public import OSWitness.Deploy.VdsoRunHost
public import OSWitness.Linux.Vdso
public import OSWitness.Linux.SigFrame

@[expose] public noncomputable section
namespace OSWitness.Standard.VdsoRun
open OSWitness.Deploy.VdsoRun
set_option autoImplicit false

/-- Exact digest from the Linux VDSO checker. Its correspondence to the
generated little-endian words is checked by the external image producer. -/
def linuxDigest : String :=
  "37cc48f20a583ec0afdb5ab0be912e061c08bb116d45dbcf123fe275256845ce"

/-- Only the additional vDSO endpoint test. The common kernel upload and
boot check is separate. Neither implies anything about an interval. -/
def linuxSamples (pre finish : Option ImageSample) : Bool :=
  imageSamples 8192 linuxDigest pre finish

/-- Bind the independent image and signal-restorer offset used in the run
law. The program reach and syscall fallback checks stay independent.
Completeness of entries, effects, return classification and prefix evidence,
and the counter-only system-register read claim remain open. -/
def Reviewed (i : Inputs) : Prop :=
  i.image = Linux.vdsoImage ∧
  i.trampoline.toNat = i.base.toNat + Linux.sigtrampOff

end OSWitness.Standard.VdsoRun
end
