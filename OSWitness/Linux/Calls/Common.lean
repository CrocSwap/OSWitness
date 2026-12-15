/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.State
/-!
# Shared helpers for the lane B2 call rows (D1589)

`fdArg` reads a descriptor argument as the kernel does: the low 32 bits, as `unsigned int`
(`SYSCALL_DEFINE*(..., unsigned int fd, ...)`). `ErrIn es r` says an error result has an errno
in `es`.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- A descriptor argument: the low 32 bits of the register, as `unsigned int`. -/
def fdArg (x : BitVec 64) : Nat := (x.setWidth 32).toNat

/-- Every completed error result has its errno in `es`. -/
def ErrIn (es : List Nat) (r : CallResult LinuxK) : Prop :=
  ∀ e u' n, r = .done e u' → e.ret = .err n → n ∈ es

/-- `fds` with descriptor `j` removed. -/
def LinuxK.dropFd (k : LinuxK) (j : Nat) : LinuxK :=
  { k with fds := fun m => if m = j then none else k.fds m }

/-- `fds` with descriptor `j` bound to `d`. -/
def LinuxK.setFd (k : LinuxK) (j : Nat) (d : FileDesc) : LinuxK :=
  { k with fds := fun m => if m = j then some d else k.fds m }

/-- `MAX_RW_COUNT` = `INT_MAX & PAGE_MASK` (include/linux/fs.h): `vfs_read` and `vfs_write`
clamp `count` to it. -/
def maxRwCount : Nat := 0x7ffff000

end OSWitness.Linux
end
