/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Table
/-!
# The rows of `Calls/After.lean`: numbers, and what each allows

* Each of the eight numbers stands in one list only.
* Each row allows the change that it is there for.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

set_option maxRecDepth 8192 in
theorem after_numbers : (linuxRowList.map (·.1)).Nodup ∧ ∀ p ∈ afterRowList,
    p.1 ∉ unmodelledCalls.map (·.nr) ∧ p.1 ∉ uncoveredCalls.map (·.nr) := by
  refine ⟨by decide, ?_⟩
  simp only [afterRowList, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => nomatch h⟩ <;> decide

variable {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u' : UserSide}

/-- After a call that the loose rule allows, the further change `R` may happen. -/
theorem andThen_admits {R : CallInput LinuxK Nat → LinuxK → LinuxK → Prop} {k' : LinuxK}
    (h : unmodelledRow false i (.done e u')) (hR : R i e.k' k') :
    (unmodelledRow false).andThen R i (.done { e with k' := k' } u') := .inl ⟨e, u', k', h, hR, rfl⟩

private theorem all (x : BitVec 64) : x &&& BitVec.allOnes 64 = x := BitVec.and_allOnes

/-- After `munlock` pages may no longer be locked. -/
theorem unlockRow_admits (h : unmodelledRow false i (.done e u')) :
    unlockRow i (.done { e with k' := { e.k' with mlockedAll := false } } u') := andThen_admits h (.inr rfl)

/-- `rt_sigtimedwait` may take signal `n` of the process. -/
theorem sigtimedwaitRow_admits (n : Nat) (h : unmodelledRow false i (.done e u')) :
    sigtimedwaitRow i (.done { e with k' := withSig e.k' { e.k'.sig with
      sharedPending := e.k'.sig.sharedPending &&& ~~~sigBit n } } u') :=
  andThen_admits h ⟨BitVec.allOnes 64, ~~~sigBit n, by
    have same : (fun t => if t = i.tid then e.k'.sig.pending t &&& BitVec.allOnes 64 else e.k'.sig.pending t) =
        e.k'.sig.pending := by
      funext t; split
      · exact all _
      · rfl
    simp only [same]⟩

/-- After `timer_delete` signal `n` of thread `t` may be lost. -/
theorem timerChangeRow_admits (t n : Nat) (h : unmodelledRow false i (.done e u')) :
    timerChangeRow i (.done { e with k' := withSig e.k' { e.k'.sig with
      pending := fun s => if s = t then e.k'.sig.pending s &&& ~~~sigBit n else e.k'.sig.pending s } } u') :=
  andThen_admits h ⟨fun s => if s = t then ~~~sigBit n else BitVec.allOnes 64, BitVec.allOnes 64, by
    have own : (fun s => e.k'.sig.pending s &&& if s = t then ~~~sigBit n else BitVec.allOnes 64) =
        fun s => if s = t then e.k'.sig.pending s &&& ~~~sigBit n else e.k'.sig.pending s := by
      funext s; split
      · rfl
      · exact all _
    have shared : e.k'.sig.sharedPending &&& BitVec.allOnes 64 = e.k'.sig.sharedPending := all _
    simp only [own, shared]⟩

/-- `rt_sigqueueinfo` may leave SIGKILL waiting for the process (and `sigqueueRow_admits` covers `Arrived`). -/
theorem sigqueueRow_admits_kill (h : unmodelledRow false i (.done e u')) :
    sigqueueRow i (.done { e with k' := withSig e.k' { e.k'.sig with
      sharedPending := e.k'.sig.sharedPending ||| sigBit 9 } } u') :=
  andThen_admits h (.inr (.inr (.inl (.inr rfl))))

theorem sigqueueRow_admits {k' : LinuxK} (h : unmodelledRow false i (.done e u')) (sent : Arrived e.k' k') :
    sigqueueRow i (.done { e with k' := k' } u') := andThen_admits h (.inr (.inl sent))

end OSWitness.Linux
end
