/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Mmap
public import OSWitness.Linux.Calls.Munmap
public import OSWitness.Linux.Calls.Mprotect
public import OSWitness.Linux.Calls.Brk
public import OSWitness.Linux.Calls.Madvise
public import OSWitness.Linux.Calls.Mremap

@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- The C1 rows by arm64 call number, for the Linux call table (B6 integration). -/
noncomputable def spaceRows (n : Nat) : Option (CallRow LinuxK Nat) :=
  if n = nrMmap then some mmapRow
  else if n = nrMunmap then some munmapRow
  else if n = nrMprotect then some mprotectRow
  else if n = nrBrk then some brkRow
  else if n = nrMadvise then some madviseRow
  else if n = nrMremap then some mremapRow
  else none

end OSWitness.Linux
end
