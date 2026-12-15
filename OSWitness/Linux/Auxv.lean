/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.State
/-!
# The auxiliary vector (DESIGN C7, §13 A-F8)

The kernel's complete auxv on arm64 (Linux 7.0 `fs/binfmt_elf.c:create_elf_tables`), by type, in
the kernel's order (E5). Measured on GB10 7.0.0-1019-nvidia (`/proc/self/auxv`): no `AT_HWCAP4`,
no `AT_EXECFD`/`AT_BASE_PLATFORM` for an ordinary exec. An entry the
kernel does not write reads as the `getauxval` default, 0.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
set_option autoImplicit false

/-- The auxv types arm64 Linux writes, in the kernel's order (`AT_NULL` terminates). -/
def auxvTypes : List (String × Nat) :=
  [("AT_SYSINFO_EHDR", 33), ("AT_MINSIGSTKSZ", 51), ("AT_HWCAP", 16), ("AT_PAGESZ", 6),
   ("AT_CLKTCK", 17), ("AT_PHDR", 3), ("AT_PHENT", 4), ("AT_PHNUM", 5), ("AT_BASE", 7),
   ("AT_FLAGS", 8), ("AT_ENTRY", 9), ("AT_UID", 11), ("AT_EUID", 12), ("AT_GID", 13),
   ("AT_EGID", 14), ("AT_SECURE", 23), ("AT_RANDOM", 25), ("AT_HWCAP2", 26), ("AT_HWCAP3", 29),
   ("AT_EXECFN", 31), ("AT_PLATFORM", 15), ("AT_RSEQ_FEATURE_SIZE", 27), ("AT_RSEQ_ALIGN", 28),
   ("AT_NULL", 0)]

/-- `getauxval` for a type absent from the vector. -/
def auxvDefault : BitVec 64 := 0

/-- The vector names every type of `auxvTypes`, once each, ending with `AT_NULL`. -/
def AuxvComplete (v : List (Nat × BitVec 64)) : Prop :=
  v.map Prod.fst = auxvTypes.map Prod.snd

end OSWitness.Linux
end
