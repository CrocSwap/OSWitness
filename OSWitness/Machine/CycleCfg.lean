/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.Arch.Interface.Memory.Store
/-!
# Cycle configuration vocabulary (D1702)

Re-exports the IsaWitness vocabulary that `Linux.LinuxCfg` names: `kernelMaintainedCfgAtoms`,
`Atom.holds`, `MairEncodingsWellFormed`, `EL0E0pd1`, and `AlignmentEnforced` through `runVal`. Only
`Machine` may import IsaWitness (G-layer), so `Linux` reaches it here.
-/
