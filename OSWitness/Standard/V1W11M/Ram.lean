/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.L6MappedPage
public import IsaWitness.ModelIface.Arch.Export.L6ChainWalk
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain
namespace OSWitness.Standard.V1W11M
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

/-! A copy of IsaWitness `Release/L6/L3A/W11` (Ram, Layout, Backed, Profile, Debug at
`df6342aeaaf`) whose state also carries GB10's measured `CTR_EL0 = 0x9444c004` and
`CNTFRQ_EL0 = 1000000000` (D2052, `V1Cfg.gb10IdView`); every proof is W11's, unchanged. W11's facts
do not transfer by definitional unfolding (`cfgAt` runs model code on a symbolic address).
TODO: parametrize IsaWitness W11 over CTR/CNTFRQ so one copy remains (reviewer-2 LOW). -/

/-- Four table pages and one read-only code page with ADD X0, X0, #0 at offset zero. -/
def word (p : Nat) : BitVec 64 :=
  if p = 0 then 0x1003 else if p = 1 then 0x2003 else if p = 2 then 0x3003
  else if p = 3 then 0x207c3 else if p = 32 then 0x91000000 else 0

def byte (x : Nat) : BitVec 8 :=
  if x % 4096 < 8 then (word (x / 4096)).extractLsb' (x % 4096 * 8) 8 else 0

def ram : List Nat := List.range 0x4000 ++ (List.range 4096).map (0x20000 + ·)

def stM : State :=
  let s := vheWitness (-1)
  { s with
    regs := { s.regs with bank_BitVec_64 := ((s.regs.bank_BitVec_64.set .MDSCR_EL1 0x1000#64).set
      .CTR_EL0 0x9444c004#64).set .CNTFRQ_EL0 1000000000#64 }
    mem := ram.foldl (fun m x => m.insert x (byte x)) ∅ }

private theorem lookup_aux (x : Nat) (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)) :
    (l.foldl (fun a j => a.insert j (byte j)) m).get? x =
      if x ∈ l then some (byte x) else m.get? x := by
  revert m
  induction l with
  | nil => intro m; simp
  | cons a l ih =>
    intro m
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases h : a = x
    · subst a; simp [Std.ExtHashMap.get?_eq_getElem?]
    · simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, h, Ne.symm h]

theorem lookup (x : Nat) :
    stM.mem.get? x = if x ∈ ram then some (byte x) else none := by
  unfold stM
  dsimp only
  rw [lookup_aux, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]

theorem in_ram (x : Nat) : x ∈ ram ↔ x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000) := by
  simp only [ram, List.mem_append, List.mem_range, List.mem_map]
  constructor
  · rintro (h | ⟨i, hi, rfl⟩) <;> omega
  · rintro (h | h)
    · exact .inl h
    · exact .inr ⟨x - 0x20000, by omega, by omega⟩

theorem mem : memOf stM = byte := by
  funext x
  change stM.mem.getD x 0 = _
  simp only [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, lookup]
  split
  · rfl
  · rename_i h
    rw [in_ram] at h
    change 0#8 = byte x
    unfold byte word
    split
    · repeat' first | split | omega | simp
    · rfl

theorem backed (x : Nat) (h : x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000)) :
    BackedRam stM x := by
  refine ⟨?_, ?_⟩
  · rw [lookup, ite_eq_left ((in_ram x).mpr h)]; rfl
  · unfold isMMIO
    have hx : x >>> 16 = 0 ∨ x >>> 16 = 2 := by rw [Nat.shiftRight_eq_div_pow]; omega
    rcases hx with hx | hx <;> rw [hx] <;> decide

end OSWitness.Standard.V1W11M
