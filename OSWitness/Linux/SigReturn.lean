/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.SigFrame
public import OSWitness.Linux.RestartDefs
/-!
# Linux `rt_sigreturn` (arm64 nr 139) and the Linux `SignalSpec` (C4, B4)

`arch/arm64/kernel/signal.c:1126` `SYSCALL_DEFINE0(rt_sigreturn)`: SP must be 16-aligned and is
the frame; `restore_sigframe` restores the blocked set from `uc_sigmask` (without SIGKILL,
SIGSTOP), X0-X30, SP, PC and PSTATE from `uc_mcontext`, which must be an AArch64 EL0t PSTATE with
DAIF clear (`arch/arm64/kernel/ptrace.c:2498` `valid_native_regs`); the records must parse
(`parse_user_sigframe`) with an FPSIMD record, whose FPSR, FPCR and V0-V31 are restored; then
`restore_altstack` applies `uc_stack` as `sigaltstack` would (errors ignored). X0 is the restored
X0. Memory and mappings do not change. This states the success case for frames whose records are
the ones the kernel itself writes on GB10 (FPSIMD, optional ESR, SVE header, terminator). A
malformed frame (`badframe`) is a forced SIGSEGV, which the spine cannot route (flag).
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrRtSigreturn : Nat := 139

/-- `valid_native_regs` accepts the PSTATE: EL0t (mode 0, not AArch32) with D, A, I, F clear. -/
def validPstate (p : BitVec 64) : Bool := p &&& 0x3df#64 == 0#64

/-- The records after FPSIMD are the GB10 kernel's: an optional ESR record, the 16-byte SVE header,
the terminator. -/
def RecordsAsWritten (m : VA → Option (BitVec 8)) (f : VA) : Prop :=
  -- the SVE record: `vl` = the thread's (16), and either the header or the vq = 1 payload
  -- (`restore_sve_fpsimd_context`, signal.c:464/476/481), then the terminator
  let sveAt := fun s => readLE m (f + BitVec.ofNat 64 s) 4 = some sveMagic ∧
    readLE m (f + BitVec.ofNat 64 (s + 8)) 2 = some 16 ∧
    ((readLE m (f + BitVec.ofNat 64 (s + 4)) 4 = some 16 ∧
        readLE m (f + BitVec.ofNat 64 (s + 16)) 8 = some 0) ∨
      (readLE m (f + BitVec.ofNat 64 (s + 4)) 4 = some sveLiveSize ∧
        readLE m (f + BitVec.ofNat 64 (s + sveLiveSize)) 8 = some 0))
  readLE m (f + 592#64) 4 = some fpsimdMagic ∧ readLE m (f + 596#64) 4 = some 528 ∧
  ((readLE m (f + 1120#64) 4 = some esrMagic ∧ readLE m (f + 1124#64) 4 = some 16 ∧ sveAt 1136) ∨
    sveAt 1120)

def sigreturnWith (u : UserSide) (k : LinuxK) (tid : Nat) (u' : UserSide) (k' : LinuxK) : Prop :=
  let f := u.regs.sp
  let m := u.mem
  f.toNat % 16 = 0 ∧ RecordsAsWritten m f ∧
  ∃ (mask sp pc ps fpsr fpcr : Nat) (g : Fin 31 → Nat) (v : Fin 32 → Nat),
    readLE m (f + 168#64) 8 = some mask ∧
    (∀ j : Fin 31, readLE m (f + BitVec.ofNat 64 (312 + 8 * j.val)) 8 = some (g j)) ∧
    readLE m (f + 560#64) 8 = some sp ∧ readLE m (f + 568#64) 8 = some pc ∧
    readLE m (f + 576#64) 8 = some ps ∧ validPstate (BitVec.ofNat 64 ps) = true ∧
    readLE m (f + 600#64) 4 = some fpsr ∧ readLE m (f + 604#64) 4 = some fpcr ∧
    (∀ j : Fin 32, readLE m (f + BitVec.ofNat 64 (608 + 16 * j.val)) 16 = some (v j)) ∧
    let p := BitVec.ofNat 64 ps
    u'.mem = u.mem ∧ u'.map = u.map ∧
    u'.regs = { u.regs with
      gpr := fun j => BitVec.ofNat 64 (g j)
      sp := BitVec.ofNat 64 sp
      pc := BitVec.ofNat 64 pc
      n := p.extractLsb' 31 1
      z := p.extractLsb' 30 1
      c := p.extractLsb' 29 1
      v := p.extractLsb' 28 1
      dit := p.extractLsb' 24 1
      ssbs := p.extractLsb' 12 1
      -- `valid_native_regs` (arch/arm64/kernel/ptrace.c:2500) clears SPSR_EL1_AARCH64_RES0_BITS
      -- (:2460-2462, bits 20:13 included: the kernel reserves IL); BTYPE (11:10) is kept
      btype := p.extractLsb' 10 2
      il := 0#1
      vlow := fun j => BitVec.ofNat 128 (v j)
      fpStatus := BitVec.ofNat 64 fpsr
      fpControl := BitVec.ofNat 64 fpcr } ∧
    SigOnly k k' ∧ k'.sig.action = k.sig.action ∧ k'.sig.pending = k.sig.pending ∧
    k'.sig.sharedPending = k.sig.sharedPending ∧
    k'.sig.blocked tid = BitVec.ofNat 64 mask &&& ~~~unblockable ∧
    (∀ t, t ≠ tid → k'.sig.blocked t = k.sig.blocked t) ∧
    (∀ t, t ≠ tid → k'.sig.altStack t = k.sig.altStack t) ∧
    (∃ ssp fl sz, readLE m (f + 144#64) 8 = some ssp ∧ readLE m (f + 152#64) 4 = some fl ∧
      readLE m (f + 160#64) 8 = some sz ∧
      k'.sig.altStack tid =
        match altStackUpdate (k.sig.altStack tid) (BitVec.ofNat 64 sp) (BitVec.ofNat 64 ssp)
            (BitVec.ofNat 32 fl) sz with
        | .inr a => a
        | .inl _ => k.sig.altStack tid)

/-- C4 for Linux, for a process whose vDSO text is at `vdso`. -/
def linuxSignals (vdso : VA) : SignalSpec LinuxK Nat where
  action := fun k s => k.sig.action s.num
  blocked := fun k t s => k.sig.blocked t &&& sigBit s.num ≠ 0#64
  pending := fun k t s => (k.sig.pending t ||| k.sig.sharedPending) &&& sigBit s.num ≠ 0#64
  altStack := fun k t => let a := k.sig.altStack t; if a.size = 0 then none else some ⟨a.sp, a.size⟩
  defaultAction := linuxDefault
  deliver := deliverWith vdso
  sigreturn := sigreturnWith
  /- D1596 + F11: the frame copy-out fails (`frameFailsWith`); the spine forces SIGSEGV. -/
  frameFails := frameFailsWith
  frameFailSig := ⟨11⟩
  dequeue := dequeueWith
  frameFailWrites := frameFailWritesWith
  /- D2269: Linux's restart table (`arch_do_signal_or_restart`). -/
  restart := restartUser
  arrive := Arrived

end OSWitness.Linux
end
