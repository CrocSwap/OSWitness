/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Generated.Profile

/-! Public deployment view. The kernel may filter or emulate EL0 reads.
No equality with the underlying physical register contents is assumed. -/

@[expose] public section
namespace OSWitness.Generated

def ctr := el0.ctr
def dczid := el0.dczid
def cntfrq := el0.cntfrq

end OSWitness.Generated
end
