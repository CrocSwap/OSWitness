/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.State
/-! R2 for Linux: parking keeps descriptors, output, regions and stored bytes. -/
@[expose] public section
namespace OSWitness.Linux
set_option autoImplicit false

theorem park_keeps (k : LinuxK) (tid : Nat) (key : BitVec 64) :
    (park k tid key).fds = k.fds ∧ (park k tid key).written = k.written ∧
    (park k tid key).regions = k.regions ∧ (park k tid key).stored = k.stored :=
  ⟨rfl, rfl, rfl, rfl⟩

end OSWitness.Linux
end
