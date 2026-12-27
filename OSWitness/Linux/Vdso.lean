/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Generated.Vdso
public import OSWitness.Linux.Rseq
public import OSWitness.Contract.Spec
/-!
# C5 for Linux: vvar pages, the pinned vDSO image, the time-page seqlock (A-F2a, A-F7d)

`__setup_additional_pages` (`arch/arm64/kernel/vdso.c:99`) maps, at a randomized base `vvar`:
- `__VDSO_PAGES` = 4 data pages (`arch/arm64/include/asm/vdso.h:8`; `lib/vdso/datastore.c:99`
  `vdso_install_vvar_mapping`, read-only), in the order of `enum vdso_pages`
  (`include/vdso/datapage.h:178`): time data, time-namespace data, getrandom data, arch data;
- the vDSO text (`vdso.c:127-129`) right after them: 2 pages, `AT_SYSINFO_EHDR` points at it.
`vdsoImageWords` (`vdsoImage`) is that text as mapped by the pinned build 7.0.0-1019-nvidia on GB10.

The time page is `struct vdso_time_data` (`datapage.h:136`) for this build's config (no
`GENERIC_VDSO_OVERFLOW_PROTECT`, empty `arch_vdso_time_data`): 10 `struct vdso_clock` records
(`CS_BASES` = 2, `MAX_AUX_CLOCKS` = 8) of 224 bytes, each led by its 32-bit `seq`, then
`tz_minuteswest`, `tz_dsttime`, `hrtimer_res` at 2240..2255. The writer (`vdso_write_begin` /
`vdso_write_end`, `include/vdso/helpers.h:51-83`) makes a record's `seq` odd, writes its data, makes
it even again. As environment steps (A-F7d) that is one aligned 8-byte word per step, with:
- the leading word of a record: `seq` + 1 with `clock_mode` unchanged, or `clock_mode` written while
  `seq` is odd;
- any other word of a record: written only while that record's `seq` is odd;
- the arch page (unused on arm64) never changes; the time-namespace page (`SIGBUS` on access outside a time
  namespace, `datastore.c:72`; in one it is the page with the running clock), the `tz`/`hrtimer_res` words and the
  getrandom page (`generation`, `is_ready`) change freely.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def pageBytes : Nat := 4096
/-- `__VDSO_PAGES` (`arch/arm64/include/asm/vdso.h:8`). -/
def vvarPages : Nat := 4
def vvarLen : Nat := vvarPages * pageBytes
/-- Size of `struct vdso_clock` for this build: seq, clock_mode, cycle_last, mask, mult, shift,
`basetime[VDSO_BASES]` with `VDSO_BASES` = `CLOCK_TAI` + 1 = 12. -/
def clockRecBytes : Nat := 4 + 4 + 8 + 8 + 4 + 4 + 12 * 16
/-- `CS_BASES` + `MAX_AUX_CLOCKS`. -/
def clockRecs : Nat := 2 + 8
def timeRecsEnd : Nat := clockRecs * clockRecBytes

/-- The four bytes of a 32-bit word, little-endian. -/
def leBytes (w : BitVec 32) : List (BitVec 8) :=
  [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

/-- Read the verified kernel image in little-endian word order. -/
def vdsoImageWords : List (BitVec 32) := OSWitness.Generated.words

/-- The vDSO text of the pinned build. -/
def vdsoImage : List (BitVec 8) := vdsoImageWords.flatMap leBytes

/-- The 32-bit `seq` of the record that leads at `seqva` is odd (a writer is inside). -/
def SeqOdd (m : VA → Option (BitVec 8)) (seqva : VA) : Prop :=
  ∃ s, readLE m seqva 4 = some s ∧ s % 2 = 1

/-- What a step may do to the word at offset `w` (8-aligned) of the vvar pages at `vvar`. The second page may change
too: in a time namespace of its own Linux keeps the running clock there (lib/vdso/datastore.c:48-75, D4701). -/
def wordRule (vvar : VA) (w : Nat) (u u' : UserSide) : Prop :=
  if w < timeRecsEnd then
    let seqva := vvar + BitVec.ofNat 64 (w / clockRecBytes * clockRecBytes)
    if w % clockRecBytes = 0 then
      (readLE u'.mem seqva 4 = (readLE u.mem seqva 4).map (fun s => (s + 1) % 2 ^ 32) ∧
          readLE u'.mem (seqva + 4#64) 4 = readLE u.mem (seqva + 4#64) 4) ∨
        (readLE u'.mem seqva 4 = readLE u.mem seqva 4 ∧ SeqOdd u.mem seqva)
    else SeqOdd u.mem seqva
  else if w < pageBytes then True
  else if w < 2 * pageBytes then True
  else if w < 3 * pageBytes then True
  else False

/-- One kernel write to the vvar pages: one aligned 8-byte word, by `wordRule`. -/
def vvarWordStep (vvar : VA) (u u' : UserSide) : Prop :=
  ∃ w, w % 8 = 0 ∧ w < vvarLen ∧
    (∀ va, u'.mem va ≠ u.mem va → ∃ i, i < 8 ∧ TagAlias (vvar + BitVec.ofNat 64 (w + i)) va) ∧
    wordRule vvar w u u'

/-- A byte the kernel keeps up to date: its region is vvar- or kernel-written-backed and read-only. -/
def VvarByte (k : LinuxK) (va : VA) : Prop :=
  ∃ r, k.regions va = some r ∧ (r.backing = .vvar ∨ ∃ n, r.backing = .kernelWritten n) ∧
    r.perms.write = false

/-- The kernel-updated regions of `k`: its `VvarByte`s, one byte each (a specification, never
evaluated). Linux updates the vvar pages wherever they are mapped: the `[vvar]` VMA is not sealed
here (`VM_SEALED_SYSMAP` = `VM_NONE`, `CONFIG_MSEAL_SYSTEM_MAPPINGS` unset), so a process may
`munmap`, `mremap` or `MAP_FIXED`-replace it, and a fixed range would stop being exact. -/
noncomputable def vvarBytes (k : LinuxK) : List Buffer :=
  open Classical in
  (List.range (2 ^ 64)).filterMap fun n =>
    if VvarByte k (BitVec.ofNat 64 n) then some ⟨BitVec.ofNat 64 n, 1⟩ else none

/-- C5 for Linux. `vvar` is the exec-time vvar base, which fixes `vdsoBase`. `timeOK` (D1654) finds the
vvar pages from `k`: they must be mapped whole, at some `base`, as one block. Every literal address of the
block is a `VvarByte`, and every `VvarByte` is in the block under some top byte (D4701). So `k` may name the
pages at their literal addresses only, or under every top byte as the call rows do. A whole move (`mremap` of
the full VMA) is therefore followed. Linux never splits `[vvar]`
(`special_mapping_split` is -EINVAL, mm/mmap.c:1405-1414), so it is always whole or absent. -/
noncomputable def provided (vvar : VA) : ProvidedCode LinuxK where
  vdsoImage := vdsoImage
  vdsoBase := fun _ => vvar + BitVec.ofNat 64 vvarLen
  kernelRegions := vvarBytes
  timeOK := fun k u u' => ∃ base, (∀ va, InBuffers [⟨base, vvarLen⟩] va → VvarByte k va) ∧
    (∀ va, VvarByte k va → InBuffersT [⟨base, vvarLen⟩] va) ∧
    vvarWordStep base u u'

/-- The region set holds the vvar pages at `vvar` read-only, under every top byte (D4701), and no other
kernel-updated region: the state exec leaves. Not an invariant (`munmap`/`mremap`/`MAP_FIXED` may move or drop `[vvar]`);
`KernelRegionsVvar` does not need it (`vvarBytes`). -/
def VvarMapped (vvar : VA) (k : LinuxK) : Prop :=
  ∀ va, (∃ r, k.regions va = some r ∧ (r.backing = .vvar ∨ ∃ n, r.backing = .kernelWritten n) ∧
    r.perms.write = false) ↔ InBuffersT [⟨vvar, vvarLen⟩] va

end OSWitness.Linux
end
