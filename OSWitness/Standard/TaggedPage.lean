/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.OS
public import IsaWitness.ModelIface.Step.Export.UserMappedPage
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.FetchWordCfg
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.Release.TwoRun.CoreFrame
/-!
# A real machine state with one writable 2 MB page (D4701)

`mach r d on` is a state of the ARM model with registers `r` and page tables in its memory: a level-0
table at 0, a level-1 table at 0x1000 and a level-2 table at 0x2000. If `on`, the level-2 table has one
block descriptor, which maps `0x200000 ≤ va < 0x400000` (EL0 read and write, no execute) to the same
physical addresses, whose bytes are `d`. If not, nothing is mapped. The theorems give the process's view
of that state at ALL addresses: with top-byte ignore the page is there under every top byte, and nowhere
else.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard.TaggedPage
open OSWitness.Machine OSWitness.Contract
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Step.Export.UserMappedPage (start)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The address without its top byte. -/
def untag (v : VA) : Nat := v.toNat % 2 ^ 56

/-- `v` is in the page, under some top byte. -/
def In (v : VA) : Prop := untag v / 0x200000 = 1

/-- The level-2 block descriptor: PA 0x200000, valid, AF, inner shareable, EL0 read/write, UXN. -/
def desc : BitVec 64 := 0x40000000200741#64

/-- The table bytes that are present. Every other table byte is absent, which the model reads as 0. -/
def cells (on : Bool) : List (Nat × BitVec 8) :=
  [(0, 3), (1, 0x10), (0x1000, 3), (0x1001, 0x20)] ++
    if on then [(0x2008, 0x41), (0x2009, 7), (0x200a, 0x20), (0x200e, 0x40)] else []

@[irreducible] def fill (l : List (Nat × BitVec 8)) (m : Std.ExtHashMap Nat (BitVec 8)) : Std.ExtHashMap Nat (BitVec 8) :=
  l.foldl (fun m b => m.insert b.1 b.2) m

@[irreducible] def page (d : Nat → BitVec 8) (n : Nat) : List (Nat × BitVec 8) :=
  (List.range n).map fun i => (0x200000 + i, d (0x200000 + i))

def mach (r : Regs) (d : Nat → BitVec 8) (on : Bool) : State :=
  { start with regs := r, mem := fill (cells on) (fill (page d 0x200000) ∅) }

/-! ## Memory -/

theorem get_fill (l : List (Nat × BitVec 8)) (x : Nat) (m : Std.ExtHashMap Nat (BitVec 8)) :
    (fill l m).get? x = l.foldl (fun v p => if p.1 = x then some p.2 else v) (m.get? x) := by
  unfold fill
  induction l generalizing m with
  | nil => rfl
  | cons p l ih =>
    simp only [List.foldl_cons, ih (m.insert p.1 p.2)]
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_iff_eq]

theorem get_page (d : Nat → BitVec 8) (x n : Nat) :
    (page d n).foldl (fun v p => if p.1 = x then some p.2 else v) none =
      if 0x200000 ≤ x ∧ x < 0x200000 + n then some (d x) else none := by
  unfold page
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    by_cases h : 0x200000 + n = x
    · subst h; simp
    · rw [ite_eq_right h]
      by_cases g : 0x200000 ≤ x ∧ x < 0x200000 + n
      · rw [ite_eq_left g, ite_eq_left ⟨g.1, by omega⟩]
      · rw [ite_eq_right g, ite_eq_right (by omega)]

theorem get_all (d : Nat → BitVec 8) (on : Bool) (x n : Nat) :
    (fill (cells on) (fill (page d n) ∅)).get? x =
      (cells on).foldl (fun v p => if p.1 = x then some p.2 else v)
        (if 0x200000 ≤ x ∧ x < 0x200000 + n then some (d x) else none) := by
  rw [get_fill, get_fill, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty, get_page]

variable {r : Regs} {d : Nat → BitVec 8} {on : Bool}

theorem mem_data {x : Nat} (lo : 0x200000 ≤ x) (hi : x < 0x400000) :
    (mach r d on).mem.get? x = some (d x) := by
  refine (get_all d on x 0x200000).trans ?_
  rw [ite_eq_left ⟨lo, by omega⟩]
  cases on <;> simp only [cells, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.cons_append,
    List.nil_append, List.foldl_cons, List.foldl_nil] <;> repeat rw [ite_eq_right (by omega)]

theorem mem_table {x : Nat} (hi : x < 0x200000) :
    memOf (mach r d on) x =
      ((cells on).foldl (fun v p => if p.1 = x then some p.2 else v) none).getD 0 := by
  have h : (mach r d on).mem.get? x = (cells on).foldl (fun v p => if p.1 = x then some p.2 else v) none := by
    refine (get_all d on x 0x200000).trans ?_
    rw [ite_eq_right (by omega)]
  rw [← h, memOf, Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.get?_eq_getElem?]

/-- The descriptor in slot `j` of the three tables. -/
def slot (on : Bool) (j : Nat) : BitVec 64 :=
  if j = 0 then 0x1003 else if j = 0x200 then 0x2003 else if j = 0x401 ∧ on = true then desc else 0

theorem read_slot (j : Nat) (hj : j < 0x600) : readDesc (memOf (mach r d on)) false (8 * j) = slot on j := by
  have b (i : Nat) (hi : i < 8) := mem_table (r := r) (d := d) (on := on) (x := 8 * j + i) (by omega)
  have b0 := b 0 (by decide); have b1 := b 1 (by decide); have b2 := b 2 (by decide)
  have b3 := b 3 (by decide); have b4 := b 4 (by decide); have b5 := b 5 (by decide)
  have b6 := b 6 (by decide); have b7 := b 7 (by decide)
  have rng : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  by_cases h0 : j = 0
  · subst h0; cases on <;> simp only [readDesc, rng, List.foldl_cons, List.foldl_nil, b0, b1, b2, b3, b4, b5, b6, b7] <;> decide
  by_cases h1 : j = 0x200
  · subst h1; cases on <;> simp only [readDesc, rng, List.foldl_cons, List.foldl_nil, b0, b1, b2, b3, b4, b5, b6, b7] <;> decide
  by_cases h2 : j = 0x401
  · subst h2; cases on <;> simp only [readDesc, rng, List.foldl_cons, List.foldl_nil, b0, b1, b2, b3, b4, b5, b6, b7] <;> decide
  have z (i : Nat) (hi : i < 8) : memOf (mach r d on) (8 * j + i) = 0 := by
    rw [b i hi]
    cases on <;> simp only [cells, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.cons_append,
      List.nil_append, List.foldl_cons, List.foldl_nil] <;> (repeat rw [ite_eq_right (by omega)]) <;> rfl
  have s : slot on j = 0 := by simp [slot, h0, h1, h2]
  rw [s]
  simp only [readDesc, rng, List.foldl_cons, List.foldl_nil, z 0 (by decide), z 1 (by decide), z 2 (by decide),
    z 3 (by decide), z 4 (by decide), z 5 (by decide), z 6 (by decide), z 7 (by decide)]
  decide

/-! ## The configuration -/

structure Low (c : Cfg) : Prop where
  g4 : c.tgx = .TGx_4KB
  ia : c.iaBits = 48
  base : c.tableBase0 = 0
  ee : c.ee = false
  oa : 36 ≤ c.oaBits
  epd : c.epd = false
  e0pd : c.e0pd = false
  tbi : c.tbi = true
  mair : field c.mair.toNat 7 0 = 255
  dc : c.dcache = true

def valid (c : Cfg) : Bool :=
  (match c.tgx with | .TGx_4KB => true | _ => false) && c.iaBits == 48 && c.tableBase0 == 0 && !c.ee &&
  decide (36 ≤ c.oaBits) && !c.epd && !c.e0pd && c.tbi && field c.mair.toNat 7 0 == 255 && c.dcache

/-- What the examples ask of the registers: the two halves of the address space are configured as Linux
does it (4 KB pages, 48 bits, top-byte ignore below, no EL0 access above). -/
structure Good (r : Regs) : Prop where
  low : (cfgAt { start with regs := r } 0#64).any valid = true
  high : (cfgAt { start with regs := r } 0xffff000000000000#64).any (·.e0pd) = true

theorem half (g : Good r) (va : VA) : ∃ c, cfgAt (mach r d on) va = some c ∧
    ((upperHalf va = false ∧ Low c) ∨ (upperHalf va = true ∧ c.e0pd = true)) := by
  rw [IsaWitness.Release.TwoRun.cfgAt_sameRegs (s := { start with regs := r }) (t := mach r d on) rfl]
  cases u : upperHalf va with
  | false =>
    rw [cfgAt_sameVARange _ va 0#64 u]
    have h := g.low
    cases hc : cfgAt { start with regs := r } 0#64 <;> rw [hc] at h
    · cases h
    rename_i c
    have ok : valid c = true := h
    simp only [valid, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq, and_assoc] at ok
    obtain ⟨g, i, b, e, l, p, q, a, m, dc⟩ := ok
    refine ⟨c, rfl, .inl ⟨rfl, ?_, i, b, e, l, p, q, a, m, dc⟩⟩
    revert g; cases c.tgx <;> intro g <;> first | rfl | cases g
  | true =>
    rw [cfgAt_sameVARange _ va 0xffff000000000000#64 u]
    have h := g.high
    cases hc : cfgAt { start with regs := r } 0xffff000000000000#64 <;> rw [hc] at h
    · cases h
    exact ⟨_, rfl, .inr ⟨rfl, h⟩⟩

/-! ## The walk -/

variable {c : Cfg} {v : VA}

theorem or_add {b x n : Nat} (hb : b % 2 ^ n = 0) (hx : x < 2 ^ n) : b ||| x = b + x := by
  have hb' : b = (b >>> n) <<< n := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hb)).symm
  rw [hb', ← Nat.shiftLeft_add_eq_or_of_lt hx]

theorem startLevel0 (hc : Low c) : c.startLevel = 0 := by
  simp [Cfg.startLevel, hc.ia, hc.g4, stride, granuleBits]

theorem within (hc : Low c) {a : Nat} (ha : a < 2 ^ 36) : c.oaOutOfRange a = false := by
  have lt : a < 2 ^ c.oaBits := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hc.oa)
  simp [Cfg.oaOutOfRange, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt lt]

theorem indexAt (hc : Low c) (v : VA) (p l : Nat) (hl : l ≤ 3) :
    c.descAddr l (p * 4096) v = 8 * (p * 512 + v.toNat / 2 ^ ((3 - l) * 9 + 12) % 512) := by
  have bits : (if l = c.startLevel then c.iaBits - 1 else (3 - l) * 9 + 12 + 9 - 1) =
      (3 - l) * 9 + 12 + 8 := by
    rw [startLevel0 hc, hc.ia]
    split <;> omega
  unfold Cfg.descAddr
  simp only [hc.g4, show stride .TGx_4KB = 9 by rfl, show granuleBits .TGx_4KB = 12 by rfl, beq_iff_eq,
    bits, field, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    show (3 - l) * 9 + 12 + 8 + 1 - ((3 - l) * 9 + 12) = 9 by omega]
  rw [or_add (n := 12) (by omega) (by omega)]
  omega

/-- The walk's end, from the table `p` at level `l`. -/
def tail (r : Regs) (d : Nat → BitVec 8) (on : Bool) (c : Cfg) (v : VA) (fuel l p : Nat) :=
  (c.walkFrom (memOf (mach r d on)) v fuel l (p * 4096) {}).2

theorem step (hc : Low c) {p l j q : Nat} (fuel : Nat) (hl : l < 3) (hj : j < 0x600) (hq : q < 3)
    (addr : c.descAddr l (p * 4096) v = 8 * j) (ptr : (slot on j).toNat = q * 4096 + 3) :
    tail r d on c v (fuel + 1) l p = tail r d on c v fuel (l + 1) q := by
  have skip : (if c.hpd then ({} : TablePerms) else ({} : TablePerms).add (q * 4096 + 3)) = {} := by
    have e : ({} : TablePerms).add (q * 4096 + 3) = {} := by
      simp [TablePerms.add, field, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
      all_goals omega
    simp [e]
  have t0 : (q * 4096 + 3).testBit 0 = true := by simp [Nat.testBit_eq_decide_div_mod_eq]; omega
  have t1 : (q * 4096 + 3).testBit 1 = true := by simp [Nat.testBit_eq_decide_div_mod_eq]; omega
  have nt : c.nextTable (q * 4096 + 3) = q * 4096 := by
    simp [Cfg.nextTable, hc.g4, granuleBits, isG64, field, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega
  have rd : readDesc (memOf (mach r d on)) c.ee (8 * j) = slot on j := by rw [hc.ee]; exact read_slot j hj
  have oa := within hc (a := 8 * j) (by omega)
  unfold tail
  rw [Cfg.walkFrom]
  simp only [addr, oa, rd, ptr, t0, t1, show (l != 3) = true by simp; omega, Bool.not_true, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte, nt, skip]

theorem stop (hc : Low c) {p l j : Nat} (fuel : Nat) (hj : j < 0x600)
    (addr : c.descAddr l (p * 4096) v = 8 * j) (zero : slot on j = 0) :
    tail r d on c v (fuel + 1) l p = .error (.translation, l) := by
  have rd : readDesc (memOf (mach r d on)) c.ee (8 * j) = slot on j := by rw [hc.ee]; exact read_slot j hj
  have oa := within hc (a := 8 * j) (by omega)
  unfold tail
  rw [Cfg.walkFrom]
  simp [addr, oa, rd, zero]

theorem target (hc : Low c) (hv : In v) : c.outputAddr 2 (c.leafBase 2 desc.toNat) desc.toNat v = untag v := by
  have b : c.leafBase 2 desc.toNat = 0x200000 := by
    simp [Cfg.leafBase, hc.g4, granuleBits, stride, isG64, field, desc, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have k : c.contiguous 2 desc.toNat = false := by simp [Cfg.contiguous, hc.g4, isG64, isG16, isG4]; decide
  simp only [Cfg.outputAddr, b, k, hc.g4, show stride .TGx_4KB = 9 by rfl, show granuleBits .TGx_4KB = 12 by rfl,
    Bool.false_eq_true, ↓reduceIte, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [or_add (n := 21) (by decide) (Nat.mod_lt _ (by decide))]
  unfold In untag at *; omega

/-- The whole walk: the block, or a translation fault. -/
theorem walk (hc : Low c) (hv : untag v < 2 ^ 48) :
    (In v ∧ on = true ∧ tail r d on c v 4 0 0 = .ok (2, 0x2008, desc, {})) ∨
    (¬ (In v ∧ on = true) ∧ ∃ l, tail r d on c v 4 0 0 = .error (.translation, l)) := by
  have a0 := indexAt hc v 0 0 (by decide)
  by_cases h0 : untag v < 2 ^ 39
  · have e0 : c.descAddr 0 (0 * 4096) v = 8 * 0 := by rw [a0]; unfold untag at h0; omega
    rw [step hc 3 (q := 1) (by decide) (by decide) (by decide) e0 rfl]
    by_cases h1 : untag v < 2 ^ 30
    · have e1 : c.descAddr 1 (1 * 4096) v = 8 * 0x200 := by
        rw [indexAt hc v 1 1 (by decide)]; unfold untag at h1; omega
      rw [step hc 2 (q := 2) (by decide) (by decide) (by decide) e1 rfl]
      have e2 : c.descAddr 2 (2 * 4096) v = 8 * (0x400 + untag v / 2 ^ 21) := by
        rw [indexAt hc v 2 2 (by decide)]; unfold untag at *; omega
      by_cases hin : In v ∧ on = true
      · left
        refine ⟨hin.1, hin.2, ?_⟩
        have e3 : c.descAddr 2 (2 * 4096) v = 8 * 0x401 := by rw [e2]; have := hin.1; unfold In at this; omega
        have rd : readDesc (memOf (mach r d on)) c.ee (8 * 0x401) = desc := by
          rw [hc.ee, read_slot _ (by decide)]; simp [slot, hin.2]
        have oa := within hc (a := 8 * 0x401) (by decide)
        have out := within hc (a := untag v) (by omega)
        have t0 : desc.toNat.testBit 0 = true := by decide
        have t1 : desc.toNat.testBit 1 = false := by decide
        have t10 : desc.toNat.testBit 10 = true := by decide
        have t16 : desc.toNat.testBit 16 = false := by decide
        have k : c.contiguous 2 desc.toNat = false := by simp [Cfg.contiguous, hc.g4, isG64, isG16, isG4]; decide
        have bk : c.blockOK 2 = true := by simp [Cfg.blockOK, hc.g4]
        unfold tail
        rw [Cfg.walkFrom]
        simp [e3, oa, rd, t0, t1, t10, t16, k, bk, target hc hin.1, out]
      · right
        refine ⟨hin, 2, stop hc 1 (by unfold untag at *; omega) e2 ?_⟩
        have ne : ¬ (0x400 + untag v / 2 ^ 21 = 0x401 ∧ on = true) := by
          rintro ⟨h, o⟩; exact hin ⟨by unfold In; omega, o⟩
        simp only [slot]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right ne]
    · right
      refine ⟨fun h => h1 (by have := h.1; unfold In at this; omega), 1, ?_⟩
      refine stop hc 2 (j := 0x200 + v.toNat / 2 ^ 30 % 512) (by omega) (by rw [indexAt hc v 1 1 (by decide)]) ?_
      simp only [slot]
      unfold untag at *
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · right
    refine ⟨fun h => h0 (by have := h.1; unfold In at this; omega), 0, ?_⟩
    refine stop hc 3 (j := v.toNat / 2 ^ 39 % 512) (by omega) (by rw [a0]; omega) ?_
    simp only [slot]
    unfold untag at *
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ## The process's view -/

def rd : Access := ⟨false, true, false, true⟩
def wr : Access := ⟨false, false, true, true⟩
def fe : Access := ⟨true, false, false, true⟩

theorem low_of_in (hv : In v) : upperHalf v = false := by
  show v.toNat.testBit 55 = false
  unfold In untag at hv
  simp [Nat.testBit_eq_decide_div_mod_eq]; omega

theorem unchanged (a : Nat) (b : Bool) : leafUpdate a desc b false = none := by
  cases b <;> simp [leafUpdate, desc]

/-- Inside the page: read and write reach the address itself, fetch is refused. -/
theorem inside (hc : Low c) (hv : In v) :
    let m := memOf (mach r d true)
    okResult (translate c m rd v) = some (untag v, none) ∧ okResult (translate c m wr v) = some (untag v, none) ∧
    okResult (translate c m fe v) = none ∧
    okAttrs (translate c m rd v) = some (untag v, c.attrs rd desc.toNat) ∧
    (translate c m rd v).leaf = some (2, 0x2008, desc, {}) := by
  have lo := low_of_in hv
  have range (a : Access) (tb : a.fetch = false) : c.vaOutOfRange a v = false := by
    have := hv; unfold In untag at this
    simp [Cfg.vaOutOfRange, Cfg.addrTop, tb, hc.tbi, hc.ia, lo, field, Nat.shiftRight_eq_div_pow]
    omega
  have dev (a : Access) : (c.attrs a desc.toNat).device = false := by
    have i : field desc.toNat 4 2 = 0 := by decide
    simp [Cfg.attrs, i, hc.mair, Attrs.device]
  have p : c.el0Perms {} desc.toNat = ⟨true, true, false⟩ := by
    have h1 : desc.toNat.testBit 51 = false := by decide
    have h2 : desc.toNat.testBit 54 = true := by decide
    have h3 : field desc.toNat 7 6 = 1 := by decide
    simp [Cfg.el0Perms, Cfg.dbmWritable, h1, h2, h3]
  have h51 : desc.toNat.testBit 51 = false := by decide
  have h10 : desc.toNat.testBit 10 = true := by decide
  have w := walk (r := r) (d := d) (on := true) hc (v := v) (by have := hv; unfold In at this; omega)
  have e : tail r d true c v 4 0 0 = .ok (2, 0x2008, desc, {}) := by
    rcases w with ⟨_, _, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd ⟨hv, rfl⟩ h
  unfold tail at e
  rw [Nat.zero_mul] at e
  generalize hz : c.walkFrom (memOf (mach r d true)) v 4 0 0 {} = z at e
  obtain ⟨rs, z⟩ := z
  change z = _ at e
  subst z
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    unfold translate
  · simp [okResult, hc.epd, hc.e0pd, range rd rfl, startLevel0 hc, hc.base, hz, dev, p, target hc hv,
      Cfg.dbmWritable, h51, h10, unchanged,
      show rd.fetch = false from rfl, show rd.read = true from rfl, show rd.write = false from rfl]
  · simp [okResult, hc.epd, hc.e0pd, range wr rfl, startLevel0 hc, hc.base, hz, dev, p, target hc hv,
      Cfg.dbmWritable, h51, h10, unchanged,
      show wr.fetch = false from rfl, show wr.read = false from rfl, show wr.write = true from rfl]
  · by_cases o : c.vaOutOfRange fe v = true
    · simp [okResult, o]
    · simp [okResult, hc.epd, hc.e0pd, o, startLevel0 hc, hc.base, hz, dev, p, target hc hv,
        Cfg.dbmWritable, h51, h10, unchanged,
        show fe.fetch = true from rfl]
  · simp [IsaWitness.Std.UserTranslation.okAttrs, hc.epd, hc.e0pd, range rd rfl, startLevel0 hc, hc.base, hz, dev, p,
      target hc hv, Cfg.dbmWritable, h51, h10, unchanged,
      show rd.fetch = false from rfl, show rd.read = true from rfl, show rd.write = false from rfl]
  · simp [hc.epd, hc.e0pd, range rd rfl, startLevel0 hc, hc.base, hz]

theorem fault (g : Good r) (cfg : cfgAt (mach r d on) v = some c) (no : ¬ (In v ∧ on = true)) (a : Access) :
    okAttrs (translate c (memOf (mach r d on)) a v) = none ∧
    okResult (translate c (memOf (mach r d on)) a v) = none := by
  by_cases s : (c.epd || c.vaOutOfRange a v || c.e0pd) = true
  · unfold translate; rw [ite_eq_left s]; exact ⟨rfl, rfl⟩
  obtain ⟨d', hd, hd'⟩ := half (d := d) (on := on) g v
  rw [cfg] at hd; cases hd
  rcases hd' with ⟨lo, hc⟩ | ⟨_, h⟩
  · have lt : untag v < 2 ^ 48 := by
      unfold untag
      cases t : c.tbid && a.fetch <;>
        simp [Cfg.vaOutOfRange, Cfg.addrTop, t, hc.tbi, hc.ia, hc.epd, hc.e0pd, lo, field,
          Nat.shiftRight_eq_div_pow] at s <;> omega
    rcases walk (r := r) (d := d) (on := on) hc lt with ⟨h, o, _⟩ | ⟨_, l, hl⟩
    · exact absurd ⟨h, o⟩ no
    unfold tail at hl
    rw [Nat.zero_mul] at hl
    unfold translate
    rw [ite_eq_right s, startLevel0 hc, hc.base]
    generalize c.walkFrom (memOf (mach r d on)) v 4 0 0 {} = p at hl
    obtain ⟨rs, p⟩ := p
    change p = _ at hl; subst p
    exact ⟨rfl, rfl⟩
  · simp [h] at s

theorem mem_in (g : Good r) (hv : In v) : userMem (mach r d true) v = some (d (untag v)) := by
  obtain ⟨c, h, h'⟩ := half (d := d) (on := true) g v
  rcases h' with ⟨_, hc⟩ | ⟨u, _⟩
  · have mmio : isMMIO (untag v) = false := by
      change (untag v >>> 16 == 0x2c00 || untag v >>> 16 == 0x3c00) = false
      have := hv; unfold In at this
      simp [Nat.shiftRight_eq_div_pow]; omega
    have r1 := (inside (r := r) (d := d) hc hv).1
    unfold rd at r1
    simp only [userMem, el0ReadByte?, h, Option.bind_eq_bind, Option.bind_some, r1, mmio, need, applyUpdate]
    have b := hv; unfold In at b
    simpa using mem_data (r := r) (d := d) (on := true) (x := untag v) (by omega) (by omega)
  · rw [low_of_in hv] at u; cases u

theorem mem_out (g : Good r) (no : ¬ (In v ∧ on = true)) : userMem (mach r d on) v = none := by
  obtain ⟨c, h, _⟩ := half (d := d) (on := on) g v
  have f := (fault g h no rd).2
  unfold rd at f
  simp only [userMem, el0ReadByte?, h, Option.bind_eq_bind, Option.bind_some, f, Option.bind_none]

/-- The page's entry in the process's map: read and write, Normal write-back memory, AF set. -/
def entry (v : VA) : MapEntry := ⟨untag v, ⟨true, true, false⟩, ⟨0xff#8, 3, false⟩, true, false, none⟩

theorem map_in (g : Good r) (hv : In v) : userMap (mach r d true) v = some (entry v) := by
  obtain ⟨c, h, h'⟩ := half (d := d) (on := true) g v
  rcases h' with ⟨_, hc⟩ | ⟨u, _⟩
  · obtain ⟨r1, w1, f1, a1, l1⟩ := inside (r := r) (d := d) hc hv
    have tr : readTranslation (mach r d true) v = some (translate c (memOf (mach r d true)) rd v) := by
      unfold readTranslation IsaWitness.Std.UserTranslation.readTranslation; rw [h]; rfl
    have p1 : el0ReadPA? (mach r d true) v = some (untag v) := by
      unfold rd at r1; simp [el0ReadPA?, h, r1]
    have p2 : el0Write? (mach r d true) v = some (untag v, none) := by
      unfold wr at w1; simp [el0Write?, h, w1]
    have p3 : el0FetchPA? (mach r d true) v = none := by
      unfold fe at f1; simp [el0FetchPA?, h, f1]
    have oe (x : Result) (y : Option Result) : (some x <|> y) = some x := rfl
    have at_ : c.attrs rd desc.toNat = ⟨0xff#8, 3, false⟩ := by
      have i : field desc.toNat 4 2 = 0 := by decide
      have j : field desc.toNat 9 8 = 3 := by decide
      simp [Cfg.attrs, i, j, hc.mair, hc.dc, show rd.fetch = false from rfl]
    unfold userMap
    rw [tr]
    simp only [Option.filter, a1, Option.isSome_some, ↓reduceIte, oe, Option.bind_eq_bind, Option.bind_some,
      p1, p2, p3, l1, at_, Option.map_some, Option.getD_some]
    rfl
  · rw [low_of_in hv] at u; cases u

theorem map_out (g : Good r) (no : ¬ (In v ∧ on = true)) : userMap (mach r d on) v = none := by
  obtain ⟨c, h, _⟩ := half (d := d) (on := on) g v
  have re : readTranslation (mach r d on) v = some (translate c (memOf (mach r d on)) rd v) := by
    unfold readTranslation IsaWitness.Std.UserTranslation.readTranslation; rw [h]; rfl
  have ex : fetchTranslation (mach r d on) v = some (translate c (memOf (mach r d on)) fe v) := by
    unfold fetchTranslation IsaWitness.Std.UserTranslation.fetchTranslation; rw [h]; rfl
  simp [userMap, re, ex, Option.filter, (fault g h no _).1]

end OSWitness.Standard.TaggedPage
end
