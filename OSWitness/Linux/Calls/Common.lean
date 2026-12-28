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

/-- Every error number that Linux has: 1 to 4095 (`MAX_ERRNO`, include/linux/err.h:18-28). A FUSE server chooses the number
itself, up to 511 (fs/fuse/dev.c:2236). A socket hands over any pending error, for example `ETIMEDOUT`. A few file systems
and drivers give a higher one, for example 524 from AFS (fs/afs/misc.c:133-134, D4701). -/
def anyErrno : List Nat := List.range' 1 4095

/-- `fds` with descriptor `j` removed. -/
def LinuxK.dropFd (k : LinuxK) (j : Nat) : LinuxK :=
  { k with fds := fun m => if m = j then none else k.fds m }

/-- `fds` with descriptor `j` bound to `d`. -/
def LinuxK.setFd (k : LinuxK) (j : Nat) (d : FileDesc) : LinuxK :=
  { k with fds := fun m => if m = j then some d else k.fds m }

/-- `MAX_RW_COUNT` = `INT_MAX & PAGE_MASK` (include/linux/fs.h): `vfs_read` and `vfs_write`
clamp `count` to it. -/
def maxRwCount : Nat := 0x7ffff000

/-- A copy-out into `⟨args buf, args len⟩` that keeps `K` and edits no mapping. Each declared write names the whole
buffer. Either result may declare none or repeat it. `copy_to_user` can store a prefix and then fault, returning
`EFAULT` (or a short count) after writing (ledger F10). Success returns at most `len`. -/
def outRead (buf len : Fin 6) (errnos : List Nat) : CallRow LinuxK Nat := fun i r =>
  ∃ e u', r = .done e u' ∧ e.k' = i.k ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧
    (∀ b ∈ e.writes, b = ⟨i.args buf, (i.args len).toNat⟩) ∧
    match e.ret with
    | .ok n => n.toNat ≤ (i.args len).toNat
    | .err m => m ∈ errnos

/-- `K` kept, no map edit. Success satisfies `ok` and declares exactly `out`. On error each declared write must be
in `out`. There may be none, or repeats. -/
def keepRow (out : (Fin 6 → BitVec 64) → List Buffer) (ok : CallInput LinuxK Nat → BitVec 64 → Prop)
    (errnos : List Nat) : CallRow LinuxK Nat := fun i r =>
  ∃ e u', r = .done e u' ∧ e.k' = i.k ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧
    (∀ b ∈ e.writes, b ∈ out i.args) ∧
    match e.ret with
    | .ok v => ok i v ∧ e.writes = out i.args
    | .err n => n ∈ errnos

/-- `keepRow`, which may also block or restart. -/
def keepWait (out : (Fin 6 → BitVec 64) → List Buffer) (ok : CallInput LinuxK Nat → BitVec 64 → Prop)
    (errnos : List Nat) : CallRow LinuxK Nat := fun i r =>
  keepRow out ok errnos i r ∨ (∃ key, r = .block key) ∨ (∃ kind u', r = .restart kind [] u')

end OSWitness.Linux
end
