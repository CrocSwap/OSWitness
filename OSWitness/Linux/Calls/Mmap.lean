/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Common
/-!
# `mmap(addr, len, prot, flags, fd, off)` (arm64 nr 222)

v1 (D1542) specifies private mappings fully: anonymous, file read-only and file copy-on-write. A shared mapping
keeps only the generic frame (its range is the only edit). On success the call returns a page-aligned address
(`addr` itself under `MAP_FIXED` or `MAP_FIXED_NOREPLACE`; otherwise a range the record did not hold, or pages of
`stackReserve`) and changes memory and mappings only in that range. A private mapping records its pages with the
permissions `prot` gives. For a private mapping, a page in the range is either absent from `userMap` or mapped
within its recorded permissions. Private anonymous pages read as zero. The row says that an error changes nothing.
That is not always true in Linux: a failed `MAP_FIXED` call can already have removed the old pages, if the file
itself refuses the mapping (a socket, a private `memfd_secret` file; mm/vma.c:2448, measured on GB10). Don't use the
row for such a call. `MAP_FIXED_NOREPLACE` over a recorded page that isn't in `stackReserve` can't succeed. Linux
gives `EEXIST` (mm/mmap.c:411); the row allows each listed error, and `EEXIST` only over
a recorded page (also one of `stackReserve`) and through `fixedTop`. If
the program asks for a fixed address in the last 4095 bytes, Linux returns this address (mm/mmap.c:407-409), and the
program reads it as an error number, `2 ^ 64 - addr`: `fixedTop`. The record holds a page under every top byte
(`Buffer.ContainsT`, D4701): Linux ignores the top byte of a user address (TBI0, arch/arm64/mm/proc.S:503), so the
program reaches the page at all 256 addresses.

The rules hold only while nobody, neither the program nor another process, changes a file that is
mapped here.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrMmap : Nat := 222

/-- F4: do_mmap's EEXIST (MAP_FIXED_NOREPLACE overlap, mm/mmap.c:413), ETXTBSY (writable shared
map of a swapfile, :453), EOPNOTSUPP (MAP_SHARED_VALIDATE with unknown flags, :448) and
vm_mmap_pgoff's EINTR (mm/util.c:580). -/
def mmapErrnos : List Nat :=
  [EACCES, EAGAIN, EBADF, EEXIST, EINTR, EINVAL, ENODEV, ENOMEM, EOPNOTSUPP, EOVERFLOW, EPERM,
   ETXTBSY]

def pageSize : Nat := 4096

/-- Linux returns a fixed address in the last 4095 bytes as it is, and it reads as this error number (mm/mmap.c:407-409,
measured on GB10). -/
def fixedTop (addr : BitVec 64) (fixed : Bool) (errno : Nat) : Prop :=
  fixed = true ∧ 2 ^ 64 - 4095 ≤ addr.toNat ∧ errno = 2 ^ 64 - addr.toNat

def pageRound (n : Nat) : Nat := (n + pageSize - 1) / pageSize * pageSize

/-- `MAP_FIXED_NOREPLACE` (0x100000, include/uapi/asm-generic/mman-common.h:31). -/
def mapFixedNoReplaceBit : Nat := 20

/-- EL0 permissions `prot` gives on arm64 (`protection_map`): write implies read. -/
def protPerms (prot : BitVec 64) : Perms :=
  ⟨prot.getLsbD 0 || prot.getLsbD 1, prot.getLsbD 1, prot.getLsbD 2⟩

/-- The backing of page `va` of a new private mapping at `a`. The offset in the mapping does not depend on
the top byte of `va`. -/
def privateBacking (k : LinuxK) (anon : Bool) (prot : BitVec 64) (fd off : Nat) (a va : VA) :
    Option Backing :=
  if anon then some .anon
  else (k.fds fd).map fun d =>
    let o := off + (va - a).toNat % 2 ^ 56
    if prot.getLsbD 1 then .fileCopyOnWrite d.obj o else .fileReadOnly d.obj o

def mmapRow : CallRow LinuxK Nat := fun i r =>
  let addr := i.args 0
  let len := (i.args 1).toNat
  let prot := i.args 2
  let flags := i.args 3
  let fd := fdArg (i.args 4)  -- Linux takes 32 bits (mm/mmap.c:576, D4701)
  let off := (i.args 5).toNat
  let priv := flags.getLsbD 1 && !flags.getLsbD 0
  let anon := flags.getLsbD 5
  let fixed := flags.getLsbD 4
  let noReplace := flags.getLsbD mapFixedNoReplaceBit
  ∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧ e.writes = e.mapEdits ∧
    match e.ret with
    | .ok a =>
        let rng : Buffer := ⟨a, pageRound len⟩
        a.toNat % pageSize = 0 ∧ 0 < len ∧ (fixed = true → a = addr) ∧
        (noReplace = true → a = addr) ∧ e.mapEdits = [rng] ∧
        (fixed = false → ∀ va, rng.ContainsT va → i.k.regions va = none ∨ i.k.stackReserve va) ∧
        -- Linux looks only at real mappings (mm/mmap.c:411-414), so stack reserve pages count as free here
        (noReplace = true → ∀ va, rng.ContainsT va → i.k.regions va = none ∨ i.k.stackReserve va) ∧
        (∀ va, rng.ContainsT va → ¬ e.k'.stackReserve va) ∧
        (∀ va, ¬ rng.ContainsT va → e.k'.regions va = i.k.regions va ∧
          e.k'.stored va = i.k.stored va ∧ (e.k'.stackReserve va ↔ i.k.stackReserve va)) ∧
        (priv = true →
          ∀ va, rng.ContainsT va →
            (∃ b, privateBacking i.k anon prot fd off a va = some b ∧
              e.k'.regions va = some ⟨protPerms prot, b⟩) ∧
            (anon = true → space.content e.k' u' va = some 0#8) ∧
            (u'.map va = none ∨ ∃ m, u'.map va = some m ∧
              (m.perms.read → (protPerms prot).read) ∧ (m.perms.write → (protPerms prot).write) ∧
              (m.perms.exec → (protPerms prot).exec))) ∧
        ∃ R S T, e.k' = { i.k with regions := R, stored := S, stackReserve := T }
    | .err errno => (errno ∈ mmapErrnos ∨ fixedTop addr (fixed || noReplace) errno) ∧ e.mapEdits = [] ∧ e.k' = i.k ∧
        (errno = EEXIST → fixedTop addr (fixed || noReplace) errno ∨ noReplace = true ∧
          ∃ va, (⟨addr, pageRound len⟩ : Buffer).Contains va ∧ i.k.regions va ≠ none)

/-- A special mapping (`_install_special_mapping`: the vDSO, `[vvar]`; kernel-written pages are
treated the same) would be split at `a`: the bytes on both sides of `a` belong to one such mapping.
Its `may_split` is `special_mapping_split`, always EINVAL (mm/mmap.c:1404-1413), so munmap,
mprotect and mremap fail rather than split it. Shared by the space rows (sve-c, B3 vvar work). -/
def specialSplitAt (k : LinuxK) (a : VA) : Prop :=
  ∃ r, k.regions (a - 1#64) = some r ∧ k.regions a = some r ∧
    (r.backing = .vdso ∨ r.backing = .vvar ∨ ∃ n, r.backing = .kernelWritten n)

end OSWitness.Linux
end
