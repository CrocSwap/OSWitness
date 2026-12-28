/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Mmap
/-!
# `mprotect(addr, len, prot)` (arm64 nr 226)

mm/mprotect.c:801 `do_mprotect_pkey`. Success requires a page-aligned `addr` (Linux: else EINVAL) and every page of
`[addr, addr + pageRound len)` recorded (Linux: else ENOMEM); with `len = 0` it changes nothing. For a failure the
row allows each listed error. On success each page keeps its backing and takes the permissions `prot` gives; a
private file page made writable becomes copy-on-write. No success makes `[vvar]` or a page that the kernel writes
writable or executable (`mprotectMayWX`), or cuts a special mapping and changes the part. The kernel walks the VMAs
in order and is not atomic: on an error the pages before the failing VMA may already carry the new permissions
(mm/mprotect.c:872-941), so an error leaves each byte of the range either as it was or re-protected. After an error
the row asks neither for `mprotectMayWX` nor about cuts. Memory and stored bytes never change; outside the range
nothing changes.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrMprotect : Nat := 226

/-- EINVAL (alignment, bad prot bits, GROWSDOWN/UP misuse), ENOMEM (unmapped page in range,
end overflow), EACCES (no VM_MAY* for the new bits, MDWE), EINTR (killable mmap lock), EPERM
(a sealed page, mm/mprotect.c:707). -/
def mprotectErrnos : List Nat := [EACCES, EINTR, EINVAL, ENOMEM, EPERM]

/-- A recorded page after `mprotect(prot)`: the permissions `prot` gives, the same backing,
except that a read-only private file page made writable is copy-on-write. -/
def reprotect (prot : BitVec 64) (r : Region) : Region :=
  ⟨protPerms prot, match r.backing with
    | .fileReadOnly f o => if prot.getLsbD 1 then .fileCopyOnWrite f o else .fileReadOnly f o
    | b => b⟩

/-- The VMA may gain write and execute permission (`VM_MAYWRITE`, `VM_MAYEXEC`). The `[vvar]`
mapping has neither (lib/vdso/datastore.c:101-103 `VM_READ | VM_MAYREAD | VM_IO | ...`), so adding
PROT_WRITE or PROT_EXEC there is EACCES (mm/mprotect.c:899-902). Kernel-written pages are treated the
same way (sve-c, from the B3 vvar work). -/
def mprotectMayWX (b : Backing) : Prop := b ≠ .vvar ∧ ∀ n, b ≠ .kernelWritten n

def mprotectRow : CallRow LinuxK Nat := fun i r =>
  let addr := i.args 0
  let len := (i.args 1).toNat
  let prot := i.args 2
  let rng : Buffer := ⟨addr, pageRound len⟩
  ∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧ e.writes = [] ∧ e.mapEdits = [rng] ∧
    ∃ rg, e.k' = { i.k with regions := rg } ∧
      (∀ va, ¬ rng.ContainsT va → rg va = i.k.regions va) ∧
      (∀ va, rng.ContainsT va → ∀ m, u'.map va = some m → ∃ r, rg va = some r ∧
        (m.perms.read → r.perms.read) ∧ (m.perms.write → r.perms.write) ∧
        (m.perms.exec → r.perms.exec)) ∧
      match e.ret with
      | .ok v => v = 0#64 ∧ addr.toNat % pageSize = 0 ∧
          (0 < len → (specialSplitAt i.k addr → ∀ r, i.k.regions addr = some r → reprotect prot r = r) ∧
            (specialSplitAt i.k (addr + BitVec.ofNat 64 (pageRound len)) →
              ∀ r, i.k.regions (addr + BitVec.ofNat 64 (pageRound len) - 1#64) = some r →
                reprotect prot r = r)) ∧
          ∀ va, rng.ContainsT va → ∃ r, i.k.regions va = some r ∧ rg va = some (reprotect prot r) ∧
            (prot.getLsbD 1 = true ∨ prot.getLsbD 2 = true → mprotectMayWX r.backing)
      | .err errno => errno ∈ mprotectErrnos ∧
          ∀ va, rng.ContainsT va → rg va = i.k.regions va ∨
            ∃ r, i.k.regions va = some r ∧ rg va = some (reprotect prot r)

end OSWitness.Linux
end
