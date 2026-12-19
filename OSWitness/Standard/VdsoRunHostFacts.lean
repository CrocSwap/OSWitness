/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.VdsoRunLinux
public import OSWitness.Standard.VdsoRunSample

public section
namespace OSWitness.Standard.VdsoRun
open OSWitness.Deploy OSWitness.Deploy.VdsoRun OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

theorem acceptRelocated :
    linuxSamples (some ⟨[(0, 8192)], some linuxDigest⟩)
      (some ⟨[(4096, 12288)], some linuxDigest⟩) = true := by decide

theorem rejectSamples :
    let ok : Option ImageSample := some ⟨[(0, 8192)], some linuxDigest⟩
    linuxSamples none ok = false ∧ linuxSamples ok none = false ∧
    linuxSamples ok (some ⟨[(0, 8192)], none⟩) = false ∧
    linuxSamples (some ⟨[(0, 8192)], some "wrong"⟩) ok = false ∧
    linuxSamples ok (some ⟨[(0, 8191)], some linuxDigest⟩) = false ∧
    linuxSamples ok (some ⟨[(0, 8192), (8192, 16384)], some linuxDigest⟩) = false := by
  decide

/-- Even two successful checker samples and the reviewed image and offset
do not establish a different process's mapped bytes. The fixture begins
with a NOP where the Linux image has the ELF header. -/
theorem endpointsInsufficient :
    ∃ pre finish i, linuxSamples pre finish = true ∧ Reviewed i ∧ ¬ Holds history i := by
  let i : Inputs := { sample with
    image := Linux.vdsoImage
    trampoline := BitVec.ofNat 64 Linux.sigtrampOff }
  refine ⟨_, _, i, acceptRelocated, ⟨rfl, rfl⟩, ?_⟩
  intro ok
  have first : i.image[0]? = some 127 := rfl
  have b := (ok.2.2.2.2.2 0 .start live rfl).1 0 127 first
  have bad : i.mapped 0 .start (i.base + BitVec.ofNat 64 0) ≠ some 127 := by
    change (some (31 : BitVec 8)) ≠ some 127
    decide
  exact bad b.1

end OSWitness.Standard.VdsoRun
end
