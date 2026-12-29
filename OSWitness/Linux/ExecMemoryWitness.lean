/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.ExecMemory

/-!
# One start that meets the memory record

A concrete Sail `State` and `LinuxK` meet `linuxLaunch.init` and `Exec.Memory` together, for the bytes of a real ELF file. The file has 189 bytes: a part with
`ldr x0, [sp]; mov x8, #94; svc #0`, and a part that may be written, with one byte in the file and 16 in memory. It is started as `a` with `B=1` in the environment.
On GB10 this file ends with the number of its arguments as status.

No page is in memory yet: every byte is still kept by Linux (`stored`). In this state address translation is switched off, so it is an example for the record only and not
for a run.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux.Exec.Witness
open OSWitness.Machine OSWitness.Contract
open IsaWitness.Std (State)
set_option autoImplicit false
set_option maxRecDepth 40000

/-! ## The file -/
private def elf : List (BitVec 8) :=
  [0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x02, 0x00, 0xb7, 0x00, 0x01, 0x00, 0x00, 0x00, 0xb0, 0x00, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x40, 0x00, 0x38, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x01, 0x00, 0x00, 0x00, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xbc, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xbc, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00,
   0xbc, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xbc, 0x10, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xbc, 0x10, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xe0, 0x03, 0x40, 0xf9, 0xc8, 0x0b, 0x80, 0xd2, 0x01, 0x00, 0x00, 0xd4, 0x07]

private def code : Part := ⟨0x400000, 188, elf.take 188, ⟨true, false, true⟩⟩
private def data : Part := ⟨0x4010bc, 16, [7], ⟨true, true, false⟩⟩
private def file : File := ⟨0x4000b0, [code, data]⟩

private theorem file_read : File.read elf = some file := by decide +kernel

/-- Refused: the file with the type PT_INTERP in its second program header; cut off in its headers; with the first part longer in memory than in the file; with
a first part that may be executed but not read (flags 1); and with the first part at address 0. -/
private theorem refused : File.read (elf.set 120 3) = none ∧ File.read (elf.take 150) = none ∧ File.read (elf.set 105 1) = none ∧
    File.read (elf.set 68 1) = none ∧ File.read (elf.set 82 0) = none := by decide +kernel

/-! ## The bytes at the start -/
private def stackPage : Nat := 0xffffffffe
private def spN : Nat := 0xffffffffe100
private def argN : Nat := 0xffffffffef00
private def envN : Nat := 0xffffffffef10
/-- "a" -/
private def arg : List (BitVec 8) := [0x61]
/-- "B=1" -/
private def env : List (BitVec 8) := [0x42, 0x3d, 0x31]
private def auxv : List (Nat × BitVec 64) :=
  auxvTypes.map fun p => (p.2, if p.2 = 6 then 4096#64 else if p.2 = 9 then BitVec.ofNat 64 0x4000b0 else 0#64)
private def vec : List (BitVec 64) := startWords [BitVec.ofNat 64 argN] [BitVec.ofNat 64 envN] auxv

/-- The byte at each address of the three pages. Both parts of the file lie on one page of the file, so each of their pages in memory begins with the file's first byte. -/
private def B (a : Nat) : BitVec 8 :=
  if a / 4096 = 0x400 then elf.getD (a - 0x400000) 0
  else if a / 4096 = 0x401 then elf.getD (a - 0x401000) 0
  else if spN ≤ a ∧ a < spN + 8 * 53 then (vec.getD ((a - spN) / 8) 0).extractLsb' (8 * ((a - spN) % 8)) 8
  else if argN ≤ a ∧ a < argN + 1 then arg.getD (a - argN) 0
  else if envN ≤ a ∧ a < envN + 3 then env.getD (a - envN) 0
  else 0

/-! ## The state and the kernel record -/
private def regs : ArmFull.Regs :=
  { (default : ArmFull.Regs) with
    gpr := Vector.replicate 31 0#64
    _Z := Vector.replicate 32 0#2048
    FPCR := 0#64
    FPSR := 0#64
    SP_EL0 := BitVec.ofNat 64 spN
    _PC := BitVec.ofNat 64 0x4000b0
    bank_BitVec_64 := fun _ => 0#64
    PSTATE := { (default : ArmFull.Regs).PSTATE with
      EL := 0#2, nRW := 0#1, SS := 0#1, BTYPE := 0#2, DIT := 0#1, SSBS := 1#1,
      N := 0#1, Z := 0#1, C := 0#1, V := 0#1 } }

private def s : State := { (default : State) with regs := regs }

private def onStack (v : VA) : Prop := plain v / 4096 = stackPage
private def onCode (v : VA) : Prop := plain v / 4096 = 0x400
private def onData (v : VA) : Prop := plain v / 4096 = 0x401
/-- One page below the stack, into which it may grow. -/
private def onGrow (v : VA) : Prop := plain v / 4096 = stackPage - 1
private instance (v : VA) : Decidable (onStack v) := inferInstanceAs (Decidable (_ = _))
private instance (v : VA) : Decidable (onCode v) := inferInstanceAs (Decidable (_ = _))
private instance (v : VA) : Decidable (onData v) := inferInstanceAs (Decidable (_ = _))
private instance (v : VA) : Decidable (onGrow v) := inferInstanceAs (Decidable (_ = _))

private def K : LinuxK where
  fds := fun n => if n = 1 then some ⟨1, false, true⟩ else if n = 2 then some ⟨2, false, true⟩ else none
  written := fun _ => []
  regions := fun v =>
    if onStack v ∨ onGrow v then some ⟨⟨true, true, false⟩, .anon⟩
    else if onCode v then some ⟨code.perms, .fileReadOnly 3 0⟩
    else if onData v then some ⟨data.perms, .anon⟩
    else none
  stored := fun v => if onStack v ∨ onCode v ∨ onData v then some (B (plain v)) else if onGrow v then some 0#8 else none
  lazyFree := fun _ => False
  waiting := fun _ => none
  discards := fun _ => false
  tgid := 1
  rlimits := fun _ => (0, 0)
  dumpable := true
  noNewPrivs := false
  mlockedAll := false
  seccompFilters := []
  seccompStrict := false
  startBrk := 0x402000
  brk := 0x402000
  stackReserve := onGrow
  stdoutObj := 1
  stderrObj := 2
  threads := [1]
  sig := ⟨fun _ => ⟨0#64, 0#64, 0#64, 0#64⟩, fun _ => 0#64, fun _ => 0#64, 0#64, fun _ => ⟨0#64, 0, 0#32⟩⟩
  auxv := auxv
  rseqReg := fun _ => none
  clearChildTid := fun _ => none
  robustList := fun _ => none
  pid := 1
  children := []
  saved := fun _ => none
  pacKeys := fun _ => pacKeysOf s
  taggedAddrCtrl := fun _ => 0#64
  owner := fun _ => none
  syncSet := fun _ => False
  declaredBy := fun _ => none

private theorem regionStack {v : VA} (h : onStack v) : K.regions v = some ⟨⟨true, true, false⟩, .anon⟩ := by simp [K, h]
private theorem regionGrow {v : VA} (h : onGrow v) : K.regions v = some ⟨⟨true, true, false⟩, .anon⟩ := by simp [K, h]
private theorem regionCode {v : VA} (h : onCode v) : K.regions v = some ⟨code.perms, .fileReadOnly 3 0⟩ := by
  have : ¬ onStack v := by unfold onStack onCode stackPage at *; omega
  have : ¬ onGrow v := by unfold onGrow onCode stackPage at *; omega
  simp [K, *]
private theorem regionData {v : VA} (h : onData v) : K.regions v = some ⟨data.perms, .anon⟩ := by
  have : ¬ onStack v := by unfold onStack onData stackPage at *; omega
  have : ¬ onGrow v := by unfold onGrow onData stackPage at *; omega
  have : ¬ onCode v := by unfold onCode onData at *; omega
  simp [K, *]

/-- Translation is off, so no byte is in memory for the program. -/
private theorem nothing (v : VA) : userMem s v = none := by
  have hr : (match IsaWitness.Std.Translate.runVal (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0) s with
      | some .Regime_EL10 => true | _ => false) = true := by decide +kernel
  have hreg : IsaWitness.Std.Translate.runVal (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0) s = some .Regime_EL10 := by
    cases h : IsaWitness.Std.Translate.runVal (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0) s with
    | none => simp [h] at hr
    | some r => cases r <;> simp [h] at hr ⊢
  have hs1 : IsaWitness.Std.Translate.runVal (ArmFull.Functions.AArch64_S1Enabled .Regime_EL10 .AccessType_GPR) s = some false := by
    decide +kernel
  have off : IsaWitness.Std.Translate.cfgAt s v = none := by
    unfold IsaWitness.Std.Translate.cfgAt
    simp [hreg, hs1, IsaWitness.Std.Translate.isV1Regime, IsaWitness.Std.Translate.need]
  show IsaWitness.Std.Translate.el0ReadByte? s v = none
  unfold IsaWitness.Std.Translate.el0ReadByte?
  rw [off]
  rfl

private theorem content {v : VA} (h : onStack v ∨ onCode v ∨ onData v) : contents K s v = some (B (plain v)) := by
  show (userMem s v <|> K.stored v) = _
  rw [nothing]
  simp [K, h]

private theorem at_ {a : Nat} (lt : a < 2 ^ 56) (h : a / 4096 = stackPage ∨ a / 4096 = 0x400 ∨ a / 4096 = 0x401) :
    contents K s (BitVec.ofNat 64 a) = some (B a) := by
  have e : plain (BitVec.ofNat 64 a) = a := by unfold plain; rw [BitVec.toNat_ofNat]; omega
  have := content (v := BitVec.ofNat 64 a) (by unfold onStack onCode onData; rw [e]; exact h)
  rwa [e] at this

/-! ## The launch record -/
private theorem launched : linuxLaunch.init s K 1 := by
  refine ⟨⟨fun j => ?_, fun j => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, rfl, fun _ => by decide +kernel⟩, ?_, ?_, rfl, rfl, Or.inr rfl, rfl⟩
  · show regs.gpr[j] = 0#64
    simp [regs]
  · show (regs._Z[j]).extractLsb' 0 128 = 0#128
    simp [regs]
  · refine ⟨rfl, rfl, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, ?_, by decide +kernel, fun _ h => regionGrow h, rfl,
      fun _ _ _ => ⟨Or.inl rfl, rfl, rfl, rfl⟩⟩
    show auxv.map Prod.fst = auxvTypes.map Prod.snd
    decide +kernel
  · exact ⟨rfl, rfl, rfl⟩

/-! ## The memory record -/
private def area : Stack := ⟨stackPage * 4096, (stackPage + 1) * 4096⟩

private theorem area_on {v : VA} (h : area.Has v) : onStack v := by
  unfold Stack.Has area at h; unfold onStack; dsimp only at h; omega
private theorem code_on {v : VA} (h : code.Page v) : onCode v := by
  unfold Part.Page code at h; unfold onCode; dsimp only at h; omega
private theorem data_on {v : VA} (h : data.Page v) : onData v := by
  unfold Part.Page data at h; unfold onData; dsimp only at h; omega

private theorem mem_file {p : Part} (h : p ∈ file.parts) : p = code ∨ p = data := by simpa [file] using h

private theorem three {v : VA} (h : area.Has v ∨ ∃ p ∈ file.parts, p.Page v) : onStack v ∨ onCode v ∨ onData v := by
  rcases h with h | ⟨p, hp, h⟩
  · exact .inl (area_on h)
  · rcases mem_file hp with rfl | rfl
    · exact .inr (.inl (code_on h))
    · exact .inr (.inr (data_on h))

private theorem vec_len : vec.length = 53 := by decide +kernel
private theorem vec_bytes : ∀ i < 53, ∀ j < 8, B (spN + 8 * i + j) = (vec.getD i 0).extractLsb' (8 * j) 8 := by decide +kernel
private theorem arg_bytes : ∀ i < 2, B (argN + i) = (arg ++ [0#8]).getD i 0 := by decide +kernel
private theorem env_bytes : ∀ i < 4, B (envN + i) = (env ++ [0#8]).getD i 0 := by decide +kernel
private theorem code_bytes : ∀ i < 188, B (0x400000 + i) = code.byte i := by decide +kernel
private theorem data_bytes : ∀ i < 16, B (0x4010bc + i) = data.byte i := by decide +kernel

private theorem memory : Memory file area [arg] [env] 1 K s where
  starts := rfl
  count := by decide
  vector := by
    refine ⟨[BitVec.ofNat 64 argN], [BitVec.ofNat 64 envN], rfl, rfl, ?_, by decide +kernel, by decide +kernel, ?_, ?_⟩
    · intro i hi j hj
      have hi : i < 53 := by rw [← vec_len]; exact hi
      show contents K s (BitVec.ofNat 64 spN + _ + _) = _
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, at_ (by unfold spN; omega) (by unfold spN stackPage; omega), vec_bytes i hi j hj]
      congr 2
      exact (List.getElem_eq_getD (h := by rw [vec_len]; exact hi) 0).symm
    · intro x hx
      cases List.mem_singleton.mp hx
      refine ⟨⟨by decide, fun i hi => ?_⟩, by decide +kernel, by decide +kernel⟩
      have hi : i < 2 := hi
      rw [← BitVec.ofNat_add, at_ (by unfold argN; omega) (by unfold argN stackPage; omega), arg_bytes i hi]
      congr 1
      exact (List.getElem_eq_getD (h := hi) 0).symm
    · intro x hx
      cases List.mem_singleton.mp hx
      refine ⟨⟨by decide, fun i hi => ?_⟩, by decide +kernel, by decide +kernel⟩
      have hi : i < 4 := hi
      rw [← BitVec.ofNat_add, at_ (by unfold envN; omega) (by unfold envN stackPage; omega), env_bytes i hi]
      congr 1
      exact (List.getElem_eq_getD (h := hi) 0).symm
  pages := by decide +kernel
  stack v h := regionStack (area_on h)
  loaded p hp i hi _ := by
    rcases mem_file hp with rfl | rfl
    · have hi : i < 188 := hi
      show contents K s (BitVec.ofNat 64 (0x400000 + i)) = _
      rw [at_ (by omega) (.inr (.inl (by omega))), code_bytes i hi]
    · have hi : i < 16 := hi
      show contents K s (BitVec.ofNat 64 (0x4010bc + i)) = _
      rw [at_ (by omega) (.inr (.inr (by omega))), data_bytes i hi]
  rights p hp _ v h := by
    rcases mem_file hp with rfl | rfl
    · exact ⟨_, regionCode (code_on h)⟩
    · exact ⟨_, regionData (data_on h)⟩
  filled v h := by rw [content (three h)]; rfl
  grows v h := by
    show (userMem s v <|> K.stored v).isSome
    rw [nothing]
    have g : onGrow v := h
    by_cases c : onStack v ∨ onCode v ∨ onData v <;> simp [K, c, g]
  tagless v w h al := by
    have h := three h
    have e : plain v = plain w := al
    rw [content h, content (by unfold onStack onCode onData at *; rw [← e]; exact h), e]
  growsTagless v w h al := by
    have e : plain v = plain w := al
    have g : onGrow v := h
    have g' : onGrow w := by unfold onGrow at *; rw [← e]; exact g
    have zero : ∀ x, onGrow x → K.stored x = some 0#8 := fun x hx => by
      have no : ¬ (onStack x ∨ onCode x ∨ onData x) := by unfold onGrow at hx; unfold onStack onCode onData stackPage at *; omega
      show (if _ then _ else if _ then _ else _) = _
      rw [if_neg no, if_pos hx]
    refine ⟨g', ?_⟩
    show (userMem s v <|> K.stored v) = (userMem s w <|> K.stored w)
    rw [nothing, nothing, zero v g, zero w g']
  noRseq := rfl

/-- The two records can be met together: the bytes of an ELF file with two parts, and one start of it with one argument and one environment text. -/
theorem started_admits : ∃ (b : List (BitVec 8)) (file : File) (area : Stack) (argv env : List (List (BitVec 8))) (k : LinuxK) (s : State) (tid : Nat),
    File.read b = some file ∧ file.parts.length = 2 ∧ argv.length = 1 ∧ env.length = 1 ∧ Started file area argv env tid k s :=
  ⟨elf, file, area, [arg], [env], K, s, 1, file_read, rfl, rfl, rfl, launched, memory⟩

end OSWitness.Linux.Exec.Witness
end
