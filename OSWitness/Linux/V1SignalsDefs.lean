/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Signals
public import OSWitness.Linux.State

@[expose] public section
namespace OSWitness.Linux
set_option autoImplicit false

/-- Every blockable signal is blocked for thread `tid` (D1759). -/
def AllBlockableBlocked (k : LinuxK) (tid : Nat) : Prop :=
  k.sig.blocked tid = ~~~unblockable

end OSWitness.Linux
end
