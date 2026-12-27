/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1ProcessFrameDefs

public section
namespace OSWitness.Standard.V1ProcessFrame
open OSWitness.Machine OSWitness.Contract OSWitness.Linux
set_option autoImplicit false
private theorem write {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u : UserSide}
    (h : writeRow i (.done e u)) : Frame i.k e.k' := by
  rcases h with ⟨_, _, eq, _, _, _, post⟩ | ⟨_, eq⟩ | ⟨_, _, eq⟩ <;> cases eq
  split at post
  · obtain ⟨d, _, _, _, _, w⟩ := post
    split at w
    · rw [w.2]
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, _, _, _, _, rfl, h₁, h₂⟩ := w
      obtain ⟨σ, eq⟩ := sent_sig (h₁.elim Or.inl And.right) h₂
      rw [eq]
      exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨w, σ, eq⟩ := post.2.kept
    rw [eq]
    exact ⟨rfl, rfl, rfl⟩

private theorem futex {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u : UserSide}
    (h : futexRow i (.done e u)) : Frame i.k e.k' := by
  unfold futexRow at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, eq, quiet, _⟩ := h
    cases eq
    rw [quiet.2.2.1]
    exact ⟨rfl, rfl, rfl⟩
  split at h
  · rcases h with ⟨eq, _⟩ | ⟨_, _, eq⟩ | ⟨_, _, eq, quiet, _⟩ <;> cases eq
    rw [quiet.2.2.1]
    exact ⟨rfl, rfl, rfl⟩
  split at h
  · obtain ⟨_, _, eq, _, _, _, ⟨_, hw, _⟩, _⟩ := h
    cases eq
    rw [hw]
    exact ⟨rfl, rfl, rfl⟩
  rcases h with ⟨_, eq⟩ | ⟨_, _, eq⟩ | ⟨_, _, eq, _, _, _, _, hw⟩ <;> cases eq
  rw [hw]
  exact ⟨rfl, rfl, rfl⟩

private theorem epoll {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u : UserSide}
    (h : epollPwaitRow i (.done e u)) : Frame i.k e.k' := by
  rcases h with ⟨_, _, eq, kept, _⟩ | ⟨_, eq⟩ | ⟨_, _, eq⟩ <;> cases eq
  rw [kept]
  exact ⟨rfl, rfl, rfl⟩

private theorem rows {n : Nat} (hn : n ∈ ([94, 64, 98, 22] : List Nat)) :
    n ≠ nrRtSigreturn ∧
      ∀ row, linuxRow n = some row → ∀ i e u, row i (.done e u) → Frame i.k e.k' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> refine ⟨by decide, ?_⟩ <;>
    intro row h i e u hrow
  · have h' : linuxRow 94 = some exitGroupRow := rfl
    rw [h'] at h
    cases h
    cases hrow
  · have h' : linuxRow 64 = some writeRow := rfl
    rw [h'] at h
    cases h
    exact write hrow
  · have h' : linuxRow 98 = some futexRow := rfl
    rw [h'] at h
    cases h
    exact futex hrow
  · have h' : linuxRow 22 = some epollPwaitRow := rfl
    rw [h'] at h
    cases h
    exact epoll hrow

variable {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {prog : List Nat}

/-- The four rows for exit_group, write, futex and epoll_pwait. A singleton
filter stack uses its supplied action when strict mode is off. -/
theorem fourRows
    (only : ∀ n : Nat, n < 2^32 → ∀ args, fa [prog] n args ≠ .killProcess →
      n ∈ ([94, 64, 98, 22] : List Nat)) : Policy fa [prog] := by
  intro k installed mode n bound args allowed
  simp only [linuxSeccomp, installed, mode, Bool.false_eq_true, ↓reduceIte,
    List.cons_ne_nil] at allowed
  apply rows
  apply only n bound args
  rcases allowed with h | h <;> rw [h] <;> intro impossible <;> cases impossible

variable (deny : ∀ args, fa [prog] 220 args = .killProcess ∧ fa [prog] 435 args = .killProcess)
include deny in
theorem denied (k : LinuxK) (installed : k.seccompFilters = [prog])
    (args : Fin 6 → BitVec 64) (n : Nat) (clone : n = nrClone ∨ n = nrClone3) :
    linuxSeccomp fa k n args = if k.seccompStrict then .killBySignal SIGKILL else .killProcess := by
  cases mode : k.seccompStrict with
  | false =>
    simp only [linuxSeccomp, installed, mode, Bool.false_eq_true, ↓reduceIte, List.cons_ne_nil]
    rcases clone with rfl | rfl
    · exact (deny args).1
    · exact (deny args).2
  | true =>
    rcases clone with rfl | rfl <;> simp only [linuxSeccomp, mode, ↓reduceIte] <;> rfl

/-- Emptying the stack changes dispatch in non-strict mode. -/
theorem emptyClone (k : LinuxK) (mode : k.seccompStrict = false) :
    linuxSeccomp fa {k with seccompFilters := []} nrClone (fun _ => 0) = .allow := by
  simp [linuxSeccomp, mode]

include deny in
theorem cloneTerminal (vvar vdso : VA) (k : LinuxK) (u : UserSide) (tid : Nat)
    (o : EventOutcome LinuxK Nat) (installed : k.seccompFilters = [prog])
    (clone : callNr u = nrClone ∨ callNr u = nrClone3)
    (h : (linuxOS vvar vdso fa).SvcEvent u k tid o) :
    o = .terminal (if k.seccompStrict then .killed SIGKILL false
      else .killed (linuxOS vvar vdso fa).calls.sigsys true) := by
  have eq := denied deny k installed (callArgs u) (callNr u) clone
  change (linuxOS vvar vdso fa).calls.seccomp k (callNr u) (callArgs u) = _ at eq
  unfold OSContract.SvcEvent at h
  rw [eq] at h
  cases mode : k.seccompStrict <;> rw [mode] at h <;> exact h

@[expose] def rowPolicySvcInput (u : UserSide) (n : BitVec 64) : UserSide :=
  {u with regs := {u.regs with gpr := fun i =>
    if i.val = 8 then n else BitVec.ofNat 64 ([1,0,1,0,0,0].getD i.val 0)}}
include deny in
/-- Occupancy at the SVC boundary for any user side with the indicated
registers installed. A blocked write keeps the process frame. Both clone
calls terminate. This exercises dispatch, not reachability from a seal. -/
theorem svcControls (yesWrite : fa [prog] 64 (fun i => BitVec.ofNat 64 ([1, 0, 1, 0, 0, 0].getD i.val 0)) = .allow)
    (vvar vdso : VA) (k : LinuxK) (tid : Nat) (u : UserSide)
    (installed : k.seccompFilters = [prog]) (mode : k.seccompStrict = false) :
    let O := linuxOS vvar vdso fa
    (∃ k', O.SvcEvent (rowPolicySvcInput u 64) k tid (.block k') ∧ k'.threads = k.threads ∧
      k'.seccompFilters = k.seccompFilters ∧ k'.seccompStrict = false) ∧
    O.SvcEvent (rowPolicySvcInput u 220) k tid (.terminal (.killed O.calls.sigsys true)) ∧
    O.SvcEvent (rowPolicySvcInput u 435) k tid (.terminal (.killed O.calls.sigsys true)) := by
  intro O
  have yes : O.calls.seccomp k (callNr (rowPolicySvcInput u 64)) (callArgs (rowPolicySvcInput u 64)) = .allow :=
    by
      have args : callArgs (rowPolicySvcInput u 64) = fun i => BitVec.ofNat 64 ([1,0,1,0,0,0].getD i.val 0) := by
        funext i
        simp only [callArgs, rowPolicySvcInput, ite_eq_right (show i.val ≠ 8 by omega)]
      rw [args]
      change linuxSeccomp fa k 64 _ = .allow
      simp only [linuxSeccomp, installed, mode, Bool.false_eq_true, ↓reduceIte, List.cons_ne_nil]
      exact yesWrite
  have no (n : BitVec 64) (h : callNr (rowPolicySvcInput u n) = nrClone ∨ callNr (rowPolicySvcInput u n) = nrClone3) :
      O.SvcEvent (rowPolicySvcInput u n) k tid (.terminal (.killed O.calls.sigsys true)) := by
    have d := denied deny k installed (callArgs (rowPolicySvcInput u n)) _ h
    rw [mode] at d
    change O.calls.seccomp k (callNr (rowPolicySvcInput u n)) (callArgs (rowPolicySvcInput u n)) = _ at d
    unfold OSContract.SvcEvent
    rw [d]
    rfl
  refine ⟨?_, no _ (.inl rfl), no _ (.inr rfl)⟩
  let key := 0
  refine ⟨O.threads.save (O.threads.park k tid key) tid (rowPolicySvcInput u 64).regs, ?_, rfl, rfl, mode⟩
  unfold OSContract.SvcEvent
  rw [yes]
  change ∃ r, writeRow ⟨callArgs (rowPolicySvcInput u 64), rowPolicySvcInput u 64, k, tid⟩ r ∧ O.CallOutcome _ _ _ r _
  exact ⟨.block key, .inr (.inl ⟨key, rfl⟩), .inl rfl⟩

end OSWitness.Standard.V1ProcessFrame
end
