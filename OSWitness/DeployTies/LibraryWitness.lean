/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Interface
public import OSWitness.Deploy.SimdEnabled
public import OSWitness.Deploy.LinuxMapAll
public import OSWitness.Deploy.LimitedOrderFacts
import IsaWitness.Release.Export.TwoRunTablesPres
public import OSWitness.DeployTies.LibraryStates

/-! Non-vacuity of deployment meanings. The negative states are counterexamples to
the predicates, without any claim that the deployment admits those states. -/
public section
namespace OSWitness.DeployTies
open OSWitness.Contract OSWitness.Deploy ArmFull
open IsaWitness.Std (State)
set_option autoImplicit false

set_option maxRecDepth 20000 in
theorem debugQuiet (m : Std.ExtHashMap Nat (BitVec 8)) : ExtDebugQuiet (debugState m) := by
  have h : (IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms.take 9).all
      (·.holds (debugState ∅).regs) = true := by decide +kernel
  exact List.all_eq_true.mp h

theorem debugSat : ∃ s : State, ExtDebugQuiet s :=
  ⟨debugState ∅, debugQuiet ∅⟩

set_option maxRecDepth 20000 in
theorem debugFal : ∃ s : State, ¬ ExtDebugQuiet s := by
  let s := { (debugState ∅) with regs := Register._EDSCR.set 0x4000 (debugState ∅).regs }
  refine ⟨s, fun h => ?_⟩
  have hde := h (.sys32 ._EDSCR 14 1 0#1) (by exact List.Mem.head _)
  revert hde
  unfold s
  decide +kernel


/-- AF is set on an existing mapping without changing its target. -/
theorem flagSat : ∃ u v : UserSide, HwFlagUpdate u v := by
  refine ⟨mapped 0x40000 false, mapped 0x40000 true, rfl, rfl, ?_⟩
  intro va _
  by_cases h : va = 0x20000
  · subst va
    exact .inr ⟨leaf 0x40000 false, leaf 0x40000 true, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact .inl ⟨by simp only [mapped, ite_eq_right h], by simp only [mapped, ite_eq_right h]⟩

/-- Same transition except that the PA also changes, which SameUpToHW forbids. -/
theorem flagFal : ∃ u v : UserSide, ¬ HwFlagUpdate u v := by
  refine ⟨mapped 0x40000 false, mapped 0x41000 true, fun h => ?_⟩
  have step := h.2.2 0x20000 (by simp [InBuffers])
  simp [mapped, SameUpToHW, leaf] at step


/-- Positive witness for D2879 (`OSWitness.Deploy.SimdEnabled.Holds`): all enable controls set,
`PSTATE.SM = 0`. -/
theorem simdSat : ∃ s : State, OSWitness.Deploy.SimdEnabled.Holds s := by
  let s0 := debugState ∅
  let r1 := Register.CPACR_EL1.set (3#64 <<< 20) s0.regs
  let r2 := Register.CPTR_EL2.set (3#64 <<< 20) r1
  let r3 := Register.CPTR_EL3.set 0#64 r2
  let r4 := { r3 with PSTATE := { r3.PSTATE with SM := 0#1 } }
  refine ⟨{ s0 with regs := r4 }, OSWitness.Deploy.SimdEnabled.regsEnabled_of_unconditional ?_ ?_ ?_ ?_ (Or.inr rfl)⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Negative witness for D2879: non-VHE state (`HCR_EL2 = 0`) with `CPACR_EL1 = 0` (`FPEN = 0b00`)
violates `OSWitness.Deploy.SimdEnabled.Holds`. -/
theorem simdFal : ∃ s : State, ¬ OSWitness.Deploy.SimdEnabled.Holds s := by
  let s0 := debugState ∅
  let r1 := Register.HCR_EL2.set 0#64 s0.regs
  let r2 := Register.CPACR_EL1.set 0#64 r1
  refine ⟨{ s0 with regs := r2 }, fun h => ?_⟩
  have hHost : IsaWitness.Forms.Impl.SimdAccess.hostAt r2 = false := by
    simp only [IsaWitness.Forms.Impl.SimdAccess.hostAt, IsaWitness.Forms.Impl.SimdAccess.hostBits]
    have hb : (ArmFull.Functions._get_HCR_EL2_Type_E2H (Register.HCR_EL2.get r2) +++
        ArmFull.Functions._get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r2) == 0b11#2) = false := by
      decide +kernel
    simp only [hb, Bool.and_false]
  have hf := h.cpacrFpen hHost
  revert hf
  decide +kernel


private noncomputable def offState : State :=
  let s0 := IsaWitness.ModelIface.Step.Export.UserMappedPage.start
  { s0 with mem := ∅, regs := { s0.regs with bank_BitVec_64 := fun _ => 0#64 } }

private theorem cfgAt_off_none (va : BitVec 64) :
    IsaWitness.Std.Translate.cfgAt offState va = none := by
  have hr : (match IsaWitness.Std.Translate.runVal
      (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0) offState with
      | some .Regime_EL10 => true | _ => false) = true := by decide +kernel
  have hreg : IsaWitness.Std.Translate.runVal
      (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0) offState = some .Regime_EL10 := by
    cases h : IsaWitness.Std.Translate.runVal
        (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0) offState with
    | none => simp [h] at hr
    | some r => cases r <;> simp [h] at hr ⊢
  have hs1 : IsaWitness.Std.Translate.runVal
      (ArmFull.Functions.AArch64_S1Enabled .Regime_EL10 .AccessType_GPR) offState = some false := by
    decide +kernel
  unfold IsaWitness.Std.Translate.cfgAt
  simp [hreg, hs1, IsaWitness.Std.Translate.isV1Regime, IsaWitness.Std.Translate.need]

private def descBytes (base : Nat) (val : BitVec 64) : List (Nat × BitVec 8) :=
  (List.range 8).map fun i => (base + i, val.extractLsb' (8 * i) 8)

private theorem foldl_insert_get? (l : List (Nat × BitVec 8))
    (m : Std.ExtHashMap Nat (BitVec 8)) (a : Nat) :
    (l.foldl (fun acc p => acc.insert p.1 p.2) m).get? a =
      l.foldl (fun v p => if p.1 = a then some p.2 else v) (m.get? a) := by
  induction l generalizing m with
  | nil => rfl
  | cons p l ih =>
    simp only [List.foldl_cons, ih (m.insert p.1 p.2),
      Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_iff_eq]

private theorem foldl_descBytes (base : Nat) (val : BitVec 64) (a : Nat) (init : Option (BitVec 8)) :
    (descBytes base val).foldl (fun v p => if p.1 = a then some p.2 else v) init =
      if base ≤ a ∧ a < base + 8 then some (val.extractLsb' (8 * (a - base)) 8) else init := by
  unfold descBytes
  simp only [List.range, List.range.loop, List.map, List.foldl, Nat.add_zero]
  by_cases h0 : a = base
  · subst h0; simp
  · by_cases h1 : a = base + 1
    · subst h1; simp
    · by_cases h2 : a = base + 2
      · subst h2; simp
      · by_cases h3 : a = base + 3
        · subst h3; simp
        · by_cases h4 : a = base + 4
          · subst h4; simp
          · by_cases h5 : a = base + 5
            · subst h5; simp
            · by_cases h6 : a = base + 6
              · subst h6; simp
              · by_cases h7 : a = base + 7
                · subst h7; simp
                · have hnot : ¬ (base ≤ a ∧ a < base + 8) := by omega
                  simp [Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3,
                    Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7, hnot]

private def badWalkFn (a : Nat) : BitVec 8 :=
  if a < 8 then (0x2C000003#64).extractLsb' (8 * a) 8 else 0#8

private def badPageFn (a : Nat) : BitVec 8 :=
  if a < 8 then (0x1003#64).extractLsb' (8 * a) 8
  else if 0x1000 ≤ a ∧ a < 0x1008 then (0x2003#64).extractLsb' (8 * (a - 0x1000)) 8
  else if 0x2000 ≤ a ∧ a < 0x2008 then (0x3003#64).extractLsb' (8 * (a - 0x2000)) 8
  else if 0x3000 ≤ a ∧ a < 0x3008 then (0x2C000743#64).extractLsb' (8 * (a - 0x3000)) 8
  else 0#8

/-- Positive witness for `D-LINUXMAP-WALK-ALL` (`OSWitness.Deploy.LinuxMapAll.WalkAllRam`);
see `walkAll_start_at_zero` below for a concrete mapped 4-level walk in `OrdinaryPa`. -/
theorem walkAllSat : ∃ s : State, OSWitness.Deploy.LinuxMapAll.WalkAllRam s := by
  refine ⟨offState, fun va c _ hc => ?_⟩
  rw [cfgAt_off_none va] at hc
  cases hc

/-- Concrete non-vacuous check on `UserMappedPage.start` at `va = 0`: every descriptor read
of the 4-level walk `[0, 4096, 8192, 12288]` satisfies `OrdinaryPa`. -/
theorem walkAll_start_at_zero :
    let s := IsaWitness.ModelIface.Step.Export.UserMappedPage.start
    ∃ c, IsaWitness.Std.Translate.cfgAt s 0#64 = some c ∧
      (IsaWitness.Std.Translate.translate c (IsaWitness.Std.Translate.memOf s)
        ⟨false, true, false, true⟩ 0#64).reads ≠ [] ∧
      ∀ d ∈ (IsaWitness.Std.Translate.translate c (IsaWitness.Std.Translate.memOf s)
        ⟨false, true, false, true⟩ 0#64).reads, ∀ i < 8,
          OSWitness.Deploy.LinuxMapAll.OrdinaryPa (d + i) := by
  let s := IsaWitness.ModelIface.Step.Export.UserMappedPage.start
  have hcfg : IsaWitness.Std.Translate.cfgAt s 0#64 =
      some IsaWitness.ModelIface.Step.Export.UserMappedPage.config :=
    (Option.some_get _).symm
  have hreads : (IsaWitness.Std.Translate.translate
      IsaWitness.ModelIface.Step.Export.UserMappedPage.config
      (IsaWitness.Std.Translate.memOf s) ⟨false, true, false, true⟩ 0#64).reads =
      [0, 4096, 8192, 12288] := by
    rw [IsaWitness.ModelIface.Step.Export.UserMappedPage.start_mem]
    decide +kernel
  have hgic : ArmFull.Functions.GIC_BASE.toNat = 0x2C00 := by decide
  have huart : ArmFull.Functions.UART_BASE.toNat = 0x3C00 := by decide
  refine ⟨_, hcfg, by rw [hreads]; decide, ?_⟩
  rw [hreads]
  intro d hd i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;>
    refine ⟨by unfold IsaWitness.Std.Translate.isMMIO; simp [Nat.shiftRight_eq_div_pow, hgic, huart]; omega, by omega⟩

/-- Negative witness for `D-LINUXMAP-WALK-ALL`: a level-0 table descriptor at `0` pointing
to GIC MMIO `0x2C000000` (`0x2C000003`) produces a descriptor read at `0x2C000000` where
`isMMIO = true`. -/
theorem walkAllFal : ∃ s : State, ¬ OSWitness.Deploy.LinuxMapAll.WalkAllRam s := by
  let s0 := IsaWitness.ModelIface.Step.Export.UserMappedPage.start
  let bad : State := { s0 with mem := (descBytes 0 0x2C000003#64).foldl (fun m w => m.insert w.1 w.2) ∅ }
  refine ⟨bad, fun h => ?_⟩
  have hcfg : IsaWitness.Std.Translate.cfgAt bad 0#64 =
      some IsaWitness.ModelIface.Step.Export.UserMappedPage.config :=
    (IsaWitness.Release.TwoRun.cfgAt_with_mem s0 _ 0#64).trans (Option.some_get _).symm
  have hmem : IsaWitness.Std.Translate.memOf bad = badWalkFn := by
    funext a
    dsimp only [IsaWitness.Std.Translate.memOf, bad, badWalkFn]
    rw [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
      foldl_insert_get?, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty,
      foldl_descBytes]
    by_cases ha : a < 8
    · simp [ha]
    · simp [ha]
  have hcont : (IsaWitness.Std.Translate.translate
      IsaWitness.ModelIface.Step.Export.UserMappedPage.config badWalkFn
      ⟨false, true, false, true⟩ 0#64).reads.contains 0x2C000000 = true := by
    decide +kernel
  have hdin : 0x2C000000 ∈ (IsaWitness.Std.Translate.translate
      IsaWitness.ModelIface.Step.Export.UserMappedPage.config
      (IsaWitness.Std.Translate.memOf bad) ⟨false, true, false, true⟩ 0#64).reads := by
    rw [hmem]
    exact List.contains_iff_mem.mp hcont
  have hord := (h 0#64 _ rfl hcfg ⟨false, true, false, true⟩ 0x2C000000 hdin 0 (by decide)).1
  have hmmio : IsaWitness.Std.Translate.isMMIO (0x2C000000 + 0) = true := by decide
  rw [hmmio] at hord
  exact Bool.noConfusion hord

/-- Positive witness for `D-LINUXMAP-PAGES-ALL` (`OSWitness.Deploy.LinuxMapAll.PagesAllRam`). -/
theorem pagesAllSat : ∃ s : State, OSWitness.Deploy.LinuxMapAll.PagesAllRam s := by
  refine ⟨offState, fun va c _ hc => ?_⟩
  rw [cfgAt_off_none va] at hc
  cases hc

/-- Negative witness for `D-LINUXMAP-PAGES-ALL`: a level-3 leaf descriptor at `0x3000`
mapping `va = 0` to GIC MMIO `0x2C000000` (`0x2C000743`) produces an `.ok 0x2C000000`
alternative where `isMMIO = true`. -/
theorem pagesAllFal : ∃ s : State, ¬ OSWitness.Deploy.LinuxMapAll.PagesAllRam s := by
  let s0 := IsaWitness.ModelIface.Step.Export.UserMappedPage.start
  let img := descBytes 0 0x1003#64 ++ descBytes 0x1000 0x2003#64 ++
    descBytes 0x2000 0x3003#64 ++ descBytes 0x3000 0x2C000743#64
  let bad : State := { s0 with mem := img.foldl (fun m w => m.insert w.1 w.2) ∅ }
  refine ⟨bad, fun h => ?_⟩
  have hcfg : IsaWitness.Std.Translate.cfgAt bad 0#64 =
      some IsaWitness.ModelIface.Step.Export.UserMappedPage.config :=
    (IsaWitness.Release.TwoRun.cfgAt_with_mem s0 _ 0#64).trans (Option.some_get _).symm
  have hmem : IsaWitness.Std.Translate.memOf bad = badPageFn := by
    funext a
    dsimp only [IsaWitness.Std.Translate.memOf, bad, img, badPageFn]
    rw [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
      foldl_insert_get?, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]
    simp only [List.foldl_append, foldl_descBytes]
    by_cases h0 : a < 8
    · have h1 : ¬ (0x1000 ≤ a ∧ a < 0x1008) := by omega
      have h2 : ¬ (0x2000 ≤ a ∧ a < 0x2008) := by omega
      have h3 : ¬ (0x3000 ≤ a ∧ a < 0x3008) := by omega
      simp [h0, h1, h2, h3]
    · by_cases h1 : 0x1000 ≤ a ∧ a < 0x1008
      · have h2 : ¬ (0x2000 ≤ a ∧ a < 0x2008) := by omega
        have h3 : ¬ (0x3000 ≤ a ∧ a < 0x3008) := by omega
        simp [h0, h1, h2, h3]
      · by_cases h2 : 0x2000 ≤ a ∧ a < 0x2008
        · have h3 : ¬ (0x3000 ≤ a ∧ a < 0x3008) := by omega
          simp [h0, h1, h2, h3]
        · by_cases h3 : 0x3000 ≤ a ∧ a < 0x3008
          · simp [h0, h1, h2, h3]
          · simp [h0, h1, h2, h3]
  have hmap : (IsaWitness.Std.Translate.translate
      IsaWitness.ModelIface.Step.Export.UserMappedPage.config badPageFn
      ⟨false, true, false, true⟩ 0#64).alts.map
        (fun x => match x.outcome with | .ok pa _ _ _ => some pa | .fault _ _ => none) =
      [some 0x2C000000] := by decide +kernel
  rw [← hmem] at hmap
  cases hl : (IsaWitness.Std.Translate.translate
      IsaWitness.ModelIface.Step.Export.UserMappedPage.config
      (IsaWitness.Std.Translate.memOf bad) ⟨false, true, false, true⟩ 0#64).alts with
  | nil => rw [hl] at hmap; cases hmap
  | cons alt rest =>
    rw [hl] at hmap
    simp only [List.map_cons, List.cons.injEq] at hmap
    cases hout : alt.outcome with
    | fault _ _ => rw [hout] at hmap; cases hmap.1
    | ok pa attrs ng gp =>
      rw [hout] at hmap
      have hpa : pa = 0x2C000000 := Option.some.inj hmap.1
      subst hpa
      have halt : alt ∈ (IsaWitness.Std.Translate.translate
          IsaWitness.ModelIface.Step.Export.UserMappedPage.config
          (IsaWitness.Std.Translate.memOf bad) ⟨false, true, false, true⟩ 0#64).alts := by
        rw [hl]; exact List.Mem.head _
      have hord := (h 0#64 _ rfl hcfg ⟨false, true, false, true⟩ rfl alt halt
        0x2C000000 attrs ng gp hout 0 (by decide)).1
      have hmmio : IsaWitness.Std.Translate.isMMIO
          (IsaWitness.Std.Cycle.pageBase 0x2C000000 + 0) = true := by decide
      rw [hmmio] at hord
      exact Bool.noConfusion hord

/-- `NO-LOREGION` can hold: the program is one `LDLAR X0,[X0]`, the core has limited ordering regions, and `LORC_EL1` is 0. -/
theorem limitedSat : ∃ ws : List (BitVec 32), ∃ starts : State → Prop, LimitedOrder.Holds ws starts :=
  ⟨[0xC8DF7C00#32], (· = LimitedOrder.cleared (debugState ∅)), (LimitedOrder.sat (debugState ∅)).2.1⟩

/-- `NO-LOREGION` can fail: the same program on the same core with `LORC_EL1.EN` = 1. -/
theorem limitedFal : ∃ ws : List (BitVec 32), ∃ starts : State → Prop, ¬ LimitedOrder.Holds ws starts :=
  ⟨[0xC8DF7C00#32], (· = LimitedOrder.on (debugState ∅)), LimitedOrder.fal (debugState ∅)⟩

end OSWitness.DeployTies
end
