/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Mmap
/-!
# A new resource limit, and what a raised stack limit allows

`prlimit64` (261) and `setrlimit` (164) set a limit of the process. Linux reads the stack limit only when the stack is
about to grow (mm/vma.c:3059-3088, `acct_stack_growth`). So after the call the stack may grow further than the record
says, and new pages may join `stackReserve`. A lower limit takes nothing away: a fault in the reserve may be resolved or
give SIGSEGV (`classifyWith`).

Not covered:
* Another process changes the limit with `prlimit64`.
* The program removes pages of its own stack, or a mapping that lies where the stack would grow, before or after the
  call. Linux may let the stack grow there again, and our rules give SIGSEGV.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- Limit `res` is now `lim`. -/
def withLimit (k : LinuxK) (res : Nat) (lim : Nat × Nat) : LinuxK :=
  { k with rlimits := fun r => if r = res then lim else k.rlimits r }

/-- The free pages `b` become reserve of the stack. They end where the reserve starts, or, if none is left, where
some private anonymous memory starts: the record doesn't say which memory is the stack. They get the permissions of
the page above them and read as 0. Linux decides only when the stack grows, so this is what may happen, never what
must. -/
def StackGrows (k k' : LinuxK) (u' : UserSide) (b : Buffer) : Prop :=
  b.base.toNat % pageSize = 0 ∧ b.len % pageSize = 0 ∧ b.base.toNat + b.len ≤ 2 ^ 48 ∧
  ((∃ va, k.stackReserve va) → k.stackReserve (b.base + BitVec.ofNat 64 b.len)) ∧
  ∃ p, k.regions (b.base + BitVec.ofNat 64 b.len) = some ⟨p, .anon⟩ ∧
    ∃ rg st sr, k' = { k with regions := rg, stored := st, stackReserve := sr } ∧ ∀ va,
      (¬ b.ContainsT va → rg va = k.regions va ∧ st va = k.stored va ∧ (sr va ↔ k.stackReserve va)) ∧
      (b.ContainsT va → k.regions va = none ∧ rg va = some ⟨p, .anon⟩ ∧ sr va ∧ space.content k' u' va = some 0#8)

/-- The call has set limit `res`; the value is left open. With `RLIMIT_STACK` (3) the reserve may grow. -/
def LimitSet (res : Nat) (k : LinuxK) (e : CallEffect LinuxK) (u' : UserSide) : Prop :=
  ∃ lim, (e.mapEdits = [] ∧ e.k' = withLimit k res lim) ∨
    (res = 3 ∧ ∃ b, e.mapEdits = [b] ∧ StackGrows (withLimit k res lim) e.k' u' b)

/-- Only limit `res` changes, and recorded memory keeps its record. -/
theorem LimitSet.keeps {res : Nat} {k : LinuxK} {e : CallEffect LinuxK} {u' : UserSide} (h : LimitSet res k e u') :
    (∀ r, r ≠ res → e.k'.rlimits r = k.rlimits r) ∧ ∀ va, k.regions va ≠ none → e.k'.regions va = k.regions va := by
  obtain ⟨lim, ⟨-, hk⟩ | ⟨-, b, -, -, -, -, -, p, -, rg, st, sr, hk, hall⟩⟩ := h
  · exact ⟨fun r ne => by rw [hk]; exact ite_eq_right ne, fun va _ => by rw [hk]; rfl⟩
  · refine ⟨fun r ne => by rw [hk]; exact ite_eq_right ne, fun va rec => ?_⟩
    rw [hk]
    by_cases hc : b.ContainsT va
    · exact absurd ((hall va).2 hc).1 rec
    · exact ((hall va).1 hc).1

/-- Only the stack limit can add memory. -/
theorem LimitSet.regions {res : Nat} {k : LinuxK} {e : CallEffect LinuxK} {u' : UserSide} (h : LimitSet res k e u')
    (ne : res ≠ 3) : e.mapEdits = [] ∧ e.k'.regions = k.regions := by
  obtain ⟨lim, ⟨hm, hk⟩ | ⟨eq, -⟩⟩ := h
  · exact ⟨hm, by rw [hk]; rfl⟩
  · exact absurd eq ne

/-- The rule allows the growth: any free pages directly below the reserve can join it. -/
theorem stackGrows_admits {k : LinuxK} {u' : UserSide} {b : Buffer} {p : Perms}
    (start : b.base.toNat % pageSize = 0) (whole : b.len % pageSize = 0) (low : b.base.toNat + b.len ≤ 2 ^ 48)
    (above : k.stackReserve (b.base + BitVec.ofNat 64 b.len))
    (perms : k.regions (b.base + BitVec.ofNat 64 b.len) = some ⟨p, .anon⟩)
    (free : ∀ va, b.ContainsT va → k.regions va = none) (absent : ∀ va, b.ContainsT va → u'.mem va = none) :
    ∃ k', StackGrows k k' u' b := by
  classical
  refine ⟨{ k with regions := fun va => if b.ContainsT va then some ⟨p, .anon⟩ else k.regions va
                   stored := fun va => if b.ContainsT va then some 0#8 else k.stored va
                   stackReserve := fun va => b.ContainsT va ∨ k.stackReserve va },
    ⟨start, whole, low, fun _ => above, p, perms, _, _, _, rfl, fun va => ⟨fun hc => ?_, fun hc => ?_⟩⟩⟩
  · simp [hc]
  · exact ⟨free va hc, by simp [hc], .inl hc, by simp [AddrSpaceSpec.content, space, absent va hc, hc]⟩

end OSWitness.Linux
end
