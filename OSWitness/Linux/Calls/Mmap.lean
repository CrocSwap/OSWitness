/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.State
/-!
# `mmap(addr, len, prot, flags, fd, off)` (arm64 nr 222)

v1 (D1542) specifies private mappings fully: anonymous, file read-only and file copy-on-write.
A shared mapping keeps only the generic frame (its range is the only edit). On success the call
returns a page-aligned address (`addr` itself under `MAP_FIXED`; otherwise a range the record did
not hold), records the new pages with the permissions `prot` gives, and changes memory and
mappings only in that range. Pages are faulted in lazily: a page in the range is either absent from
`userMap` or mapped within its recorded permissions. Anonymous pages read as zero. Errors change
nothing.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

-- TODO(ledger F4, Phase B): EEXIST (17) for MAP_FIXED_NOREPLACE over an existing mapping.
def nrMmap : Nat := 222

def mmapErrnos : List Nat := [EACCES, EAGAIN, EBADF, EINVAL, ENODEV, ENOMEM, EOVERFLOW, EPERM]

def pageSize : Nat := 4096

def pageRound (n : Nat) : Nat := (n + pageSize - 1) / pageSize * pageSize

/-- EL0 permissions `prot` gives on arm64 (`protection_map`): write implies read. -/
def protPerms (prot : BitVec 64) : Perms :=
  ⟨prot.getLsbD 0 || prot.getLsbD 1, prot.getLsbD 1, prot.getLsbD 2⟩

/-- The backing of page `va` of a new private mapping at `a`. -/
def privateBacking (k : LinuxK) (anon : Bool) (prot : BitVec 64) (fd off : Nat) (a va : VA) :
    Option Backing :=
  if anon then some .anon
  else (k.fds fd).map fun d =>
    let o := off + (va.toNat - a.toNat)
    if prot.getLsbD 1 then .fileCopyOnWrite d.obj o else .fileReadOnly d.obj o

def mmapRow : CallRow LinuxK Nat := fun i r =>
  let addr := i.args 0
  let len := (i.args 1).toNat
  let prot := i.args 2
  let flags := i.args 3
  let fd := (i.args 4).toNat
  let off := (i.args 5).toNat
  let priv := flags.getLsbD 1 && !flags.getLsbD 0
  let anon := flags.getLsbD 5
  let fixed := flags.getLsbD 4
  ∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧ e.writes = e.mapEdits ∧
    e.k'.fds = i.k.fds ∧ e.k'.written = i.k.written ∧
    match e.ret with
    | .ok a =>
        let rng : Buffer := ⟨a, pageRound len⟩
        a.toNat % pageSize = 0 ∧ 0 < len ∧ (fixed = true → a = addr) ∧ e.mapEdits = [rng] ∧
        (fixed = false → ∀ va, rng.Contains va → i.k.regions va = none) ∧
        (∀ va, ¬ rng.Contains va → e.k'.regions va = i.k.regions va ∧
          e.k'.stored va = i.k.stored va) ∧
        (priv = true →
          ∀ va, rng.Contains va →
            (∃ b, privateBacking i.k anon prot fd off a va = some b ∧
              e.k'.regions va = some ⟨protPerms prot, b⟩) ∧
            (anon = true → space.content e.k' u' va = some 0#8) ∧
            (u'.map va = none ∨ ∃ m, u'.map va = some m ∧
              (m.perms.read → (protPerms prot).read) ∧ (m.perms.write → (protPerms prot).write) ∧
              (m.perms.exec → (protPerms prot).exec)))
    | .err errno => errno ∈ mmapErrnos ∧ e.mapEdits = [] ∧ e.k' = i.k

end OSWitness.Linux
end
