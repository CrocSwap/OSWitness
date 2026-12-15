/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Sigaction
public import OSWitness.Linux.Calls.Sigprocmask
public import OSWitness.Linux.Calls.Sigaltstack
/-!
# C4 for Linux, the signal calls: census checks and negatives
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- Census §4: `SIG_SETMASK` of the full set gives 0xfffffffffffbfeff (all but SIGKILL, SIGSTOP). -/
theorem census_full_mask (old : BitVec 64) :
    newMask 2 old (BitVec.allOnes 64) = some 0xfffffffffffbfeff#64 := by
  simp [newMask]; decide

/-- Census §2: the signer's SIGSEGV/SIGBUS flags `SA_ONSTACK | SA_SIGINFO` survive `UAPI_SA_FLAGS`. -/
theorem census_segv_flags : 0x08000004#64 &&& uapiSaFlags = 0x08000004#64 := by decide

/-- `SA_IMMUTABLE` is never installed from user space. -/
theorem dispOf_not_immutable (h f r m : Nat) : (dispOf h f r m).flags &&& saImmutable = 0#64 := by
  simp only [dispOf]
  rw [BitVec.and_assoc]
  have : uapiSaFlags &&& saImmutable = 0#64 := by decide
  rw [this, BitVec.and_zero]

/-- An installed mask never blocks SIGKILL or SIGSTOP. -/
theorem dispOf_mask (h f r m : Nat) : (dispOf h f r m).mask &&& unblockable = 0#64 := by
  simp only [dispOf]
  rw [BitVec.and_assoc]
  have : ~~~unblockable &&& unblockable = 0#64 := by decide
  rw [this, BitVec.and_zero]

theorem default_segv : linuxDefault ⟨11⟩ = .core := rfl
theorem default_kill : linuxDefault SIGKILL = .terminate := rfl
theorem default_rt (n : Nat) (lo : 32 ≤ n) (hi : n ≤ 64) : linuxDefault ⟨n⟩ = .terminate := by
  simp only [linuxDefault]
  have : ∀ c, c < 32 → n ≠ c := fun c hc => by omega
  simp [this 3 (by omega), this 4 (by omega), this 5 (by omega), this 6 (by omega), this 7 (by omega),
    this 8 (by omega), this 11 (by omega), this 24 (by omega), this 25 (by omega), this 31 (by omega),
    this 19 (by omega), this 20 (by omega), this 21 (by omega), this 22 (by omega), this 18 (by omega),
    this 17 (by omega), this 23 (by omega), this 28 (by omega)]

/-- An alternate stack below `MINSIGSTKSZ` is refused (unless it disables the stack). -/
theorem altstack_small_refused {cur : AltStack} {usp sp : BitVec 64} {fl : BitVec 32} {sz : Nat}
    {new : AltStack} (small : sz < minSigStkSz) (nodis : fl &&& ~~~ssAutodisarm ≠ ssDisable)
    (same : ¬ (cur.sp = sp ∧ cur.size = sz ∧ cur.flags = fl)) :
    altStackUpdate cur usp sp fl sz ≠ .inr new := by
  simp only [altStackUpdate]
  split
  · simp
  · split
    · simp
    · simp [same, nodis, small]

/-- Census §3: the signer's 16 KiB alternate stack is accepted. -/
theorem census_altstack_ok {cur : AltStack} {usp sp : BitVec 64}
    (off : onSigStack cur usp = false) :
    altStackUpdate cur usp sp 0#32 0x4000 = .inr ⟨sp, 0x4000, 0#32⟩ ∨
      altStackUpdate cur usp sp 0#32 0x4000 = .inr cur := by
  simp only [altStackUpdate, off]
  by_cases h : cur.sp = sp ∧ cur.size = 0x4000 ∧ cur.flags = 0#32
  · right; simp [h]
  · left; simp [h, ssDisable, ssOnstack, ssAutodisarm, minSigStkSz]

end OSWitness.Linux
end
