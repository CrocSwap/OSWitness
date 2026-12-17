/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Vdso
/-!
# VdsoCode for Linux (Doug D2167, piece P3): the seqlock reader loops of the pinned vDSO

The pinned vDSO image (`vdsoImage`, 8192 bytes, byte-identical to
`docs/ledger-research/measure/vdso-7.0.0-1019.bin`) holds 5 seqlock retry loops (IsaWitness
`docs/memmodel/VDSO-SEQLOCK-LIVENESS.md`, `objdump -d`). Each loop reads the sequence word with an
`LDR`, has a `DMB ISHLD`, reads the data with `LDP`s, has a second `DMB ISHLD`, and reads the
sequence word again with an `LDR`, in that order. This file pins the offsets and checks the
instruction words at them against `vdsoImage` by `decide +kernel`.

What it checks is the WORD at each offset. `DMB ISHLD` is one fixed encoding (`0xd50339bf`).
The loads are checked by encoding class (the fixed opcode bits of `LDR (immediate, unsigned
offset)` and `LDP (signed offset)`). That these classes are the loads the IsaWitness seqlock theorem
needs is the Sail-decoder side, in IsaWitness (Lane CO, piece P5). Which code is at `vdsoBase` at
run time is the deployment obligation `OSContract.VdsoMapped` (Contract/LawsC4), since Linux lets a
program move or unmap `[vdso]`.

The check is syntactic (burn-5 S3, S4):
* Control flow. Each window has early exits before the second barrier (`TBNZ` on an odd sequence
  value to the retry path, `CBZ` on `clock_mode` to the syscall fallback). They are allowed; that
  their paths do not use the data read so far is the liveness argument
  (IsaWitness `VDSO-SEQLOCK-LIVENESS.md`) and the IsaWitness side (P5), not this file.
* Chip dependence. `.altinstructions` patches one 8-byte site inside each window (offsets 0x34c,
  0x4a8, 0x570, 0x678, 0x804: the ECV counter read `nop; mrs cntvctss_el0`) and one at 0xa88,
  outside every loop. `vdsoImage` is the image after GB10's patching. No patched word is a load or
  store, a barrier, or a listed offset (both alternatives are a `nop`/`isb` plus an `mrs`), so the
  shape holds for either patch outcome. Not proved here: only the patched image is in Lean.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine
set_option autoImplicit false

/-- The little-endian 32-bit word at byte offset `off` of the pinned vDSO image. -/
def vdsoWord (off : Nat) : Option (BitVec 32) :=
  match vdsoImage[off]?, vdsoImage[off + 1]?, vdsoImage[off + 2]?, vdsoImage[off + 3]? with
  | some b0, some b1, some b2, some b3 =>
    some (BitVec.ofNat 32
      (b0.toNat + 0x100 * b1.toNat + 0x10000 * b2.toNat + 0x1000000 * b3.toNat))
  | _, _, _, _ => none

/-- `DMB ISHLD`. -/
def dmbIshld : BitVec 32 := 0xd50339bf#32

/-- `LDR (immediate)`, unsigned offset, 32- or 64-bit (`size:111001:01:imm12:Rn:Rt`, size 1x). -/
def ldrUImmClass (w : BitVec 32) : Bool := w &&& 0xbfc00000#32 == 0xb9400000#32

/-- `LDP`, signed offset, 32- or 64-bit integer (`x0:101:0:010:1:imm7:Rt2:Rn:Rt`). -/
def ldpSOffClass (w : BitVec 32) : Bool := w &&& 0x7fc00000#32 == 0x29400000#32

/-- The loads-and-stores encoding group (Arm ARM C4.1: `op0 = x1x0`, bits 27 and 25). Every
A64 load or store, of any size or kind, is in it. -/
def ldStGroup (w : BitVec 32) : Bool := w &&& 0x0a000000#32 == 0x08000000#32

/-- The size, `imm12` and `Rn` fields of an `LDR (immediate, unsigned offset)`: two such loads with
equal fields read the same location if `Rn` holds the same value at both (burn-5 S2). -/
def ldrLocFields (w : BitVec 32) : BitVec 32 := w &&& 0xc03fffe0#32

/-- One seqlock retry loop of the pinned vDSO, by byte offsets: the first sequence read, the
first barrier, the data `LDP`s, the other loads between the barriers (`LDR`s: `clock_mode`, the
counter-ordering stack load, and in loop 2 `mult`/`shift`), the second barrier, the second
sequence read, and the end of the loop (its `B.NE` back to `start`). -/
structure SeqlockLoop where
  start : Nat
  dmb1 : Nat
  ldps : List Nat
  loads : List Nat
  dmb2 : Nat
  seq2 : Nat
  last : Nat

/-- The 5 loops (`__cvdso_clock_gettime` and `__cvdso_gettimeofday` paths). -/
def vdsoSeqlockLoops : List SeqlockLoop :=
  [ ⟨0x338, 0x340, [0x360, 0x364, 0x368], [0x344, 0x35c], 0x36c, 0x370, 0x378⟩,
    ⟨0x494, 0x49c, [0x4c8, 0x4cc], [0x4a0, 0x4b8, 0x4c0, 0x4c4], 0x4d0, 0x4d4, 0x4dc⟩,
    ⟨0x55c, 0x564, [0x584, 0x588, 0x58c], [0x568, 0x580], 0x590, 0x594, 0x59c⟩,
    ⟨0x660, 0x66c, [0x68c, 0x690, 0x694], [0x670, 0x688], 0x698, 0x69c, 0x6a4⟩,
    ⟨0x7f0, 0x7f8, [0x818, 0x81c, 0x820], [0x7fc, 0x814], 0x824, 0x828, 0x830⟩ ]

/-- The shape of one loop, as a Bool:
* the words at its offsets have the right encodings, and the offsets are in program order
  `start < dmb1 < ldps, loads < dmb2 < seq2 < last`;
* (burn-5 S1) every word strictly between the barriers that is in the loads-and-stores group is
  one of `ldps` or `loads`, so the listed loads are ALL the memory accesses of the window (there
  are no stores);
* (burn-5 S2) the two sequence reads have the same size, `Rn` and `imm12`. That `Rn` is not
  written between them is register dataflow, left to the IsaWitness side (P5). -/
def SeqlockLoop.ok (l : SeqlockLoop) : Bool :=
  (vdsoWord l.start).any ldrUImmClass && (vdsoWord l.dmb1) == some dmbIshld &&
    l.ldps.all (fun o => (vdsoWord o).any ldpSOffClass && l.dmb1 < o && o < l.dmb2) &&
    l.loads.all (fun o => (vdsoWord o).any ldrUImmClass && l.dmb1 < o && o < l.dmb2) &&
    (List.range' (l.dmb1 + 4) ((l.dmb2 - l.dmb1) / 4 - 1) 4).all (fun o =>
      !(vdsoWord o).any ldStGroup || l.ldps.contains o || l.loads.contains o) &&
    (vdsoWord l.dmb2) == some dmbIshld && (vdsoWord l.seq2).any ldrUImmClass &&
    (vdsoWord l.start).map ldrLocFields == (vdsoWord l.seq2).map ldrLocFields &&
    decide (l.start < l.dmb1) && decide (l.dmb2 < l.seq2) && decide (l.seq2 < l.last) &&
    !l.ldps.isEmpty

/-- Every seqlock loop of the pinned vDSO has the shape the IsaWitness seqlock reader theorem
assumes: `LDR seq; DMB ISHLD; loads...; DMB ISHLD; LDR seq` (same location), with every memory
access between the barriers listed. Checked by the kernel over
`vdsoImage` (`vdsoImageWords`, D2167 P3: a word list, not a hex string, so the kernel can index it;
about 10 s, 2.6 GB). -/
theorem vdsoSeqlockLoops_ok : vdsoSeqlockLoops.all SeqlockLoop.ok = true := by
  decide +kernel

/-- Non-vacuity: the image is the full 8192-byte vDSO, so `vdsoWord` reads real bytes. -/
theorem vdsoImage_length : vdsoImage.length = 8192 := by
  decide +kernel

end OSWitness.Linux
end
