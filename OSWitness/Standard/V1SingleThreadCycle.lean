/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CutReceipts
public import OSWitness.Standard.V1CutStop

/-! D2636/D2637 · the single-thread slice with one real user cycle and a real
system-call stop. The OSW side is generic: the cycle and the entry facts are
hypotheses, and the program instance (signer state, filter certificate, kill)
supplies them downstream. No claim of physical execution and no `D.Executes x`: the
run is the synthetic `cycleRun`. The stop is a synthetic no-write stop (`KillEffects`). The stop's cause
receipt is premise evidence (V caution on `Narrow.seccompKill`). -/
@[expose] public noncomputable section
namespace OSWitness.Standard.V1ProcessFrame
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

/-- A synthetic no-write stop: no memory write and no new output. This is not the net
execution effect of the SVC: `finalMem` is the pre-entry memory by construction, so a fetch
access-flag update on the SVC cycle (`t.mem ≠ s1.mem`) or teardown writes are outside it (V 6559). -/
def KillEffects (O : OSContract) (k : O.K) (_ : O.Tid) (z : Stop) : Prop :=
  (∀ a, ¬ z.writes a) ∧ z.output = O.Output k

/-- The run that starts at `s`, records `s1` as its only own post and keeps the
output of `k`. -/
def cycleRun (O : OSContract) (s s1 : State) (k : O.K) : RealRun where
  init := s.mem
  start := fun n => if n = 0 then some s else none
  states := fun n => if n = 0 then [s1] else []
  output := O.Output k

/-- One real EL0 cycle `s → s1` as the single own action, then the SVC entry
`s1 → t` stops the run by a seccomp kill. Same projection conclusions as
`oneEnvironment`, plus the terminal endpoint, its narrowed cause and the callee
steps for both actions. -/
theorem oneCycleSvcStop (vvar vdso : VA) (fa) (real : Type) [SailReal real]
    (D : DeploymentConstraints (linuxOS vvar vdso fa))
    (filters : List (List Nat)) (pol : Policy fa filters) (atomicOK : Nat → RunStep → Prop)
    (k : LinuxK) (thr : k.threads = [0]) (inst : k.seccompFilters = filters)
    (mode : k.seccompStrict = false) {s s1 t : State}
    (cyc : SailCycleV42 real s s1) (el0 : s.regs.PSTATE.EL = 0#2)
    (el1 : s1.regs.PSTATE.EL = 0#2) (entry : EntryStep real s1 t)
    (sync : (entryOf s1 t).kind = .sync) (ec : (entryOf s1 t).ec = 0x15#6)
    (kill : linuxSeccomp fa k (callNr (userSide t)) (callArgs (userSide t)) = .killThread ∨
      linuxSeccomp fa k (callNr (userSide t)) (callArgs (userSide t)) = .killProcess) :
    ∃ (x : RealRun) (h : History) (z : Stop),
      x = cycleRun (linuxOS vvar vdso fa) s s1 k ∧ h.seq = [⟨0, false, .cycle, s, s1⟩] ∧
      z.pre = s1 ∧ z.reason = .killed (linuxOS vvar vdso fa).calls.sigsys true ∧
      z.cause = .seccompKill ∧ z.termOut = ([], []) ∧
      (linuxOS vvar vdso fa).SvcEvent (userSide t) k (0 : Nat) (.terminal z.reason) ∧
      Cut id 0 filters x k h.seq ∧
      Observed real atomicOK s k 0 x h ∧ Ystep vvar vdso fa real D id h ∧
      h.seq.length = 1 ∧ (∀ (i : Nat) (a : RunStep), h.seq[i]? = some a → a.kind = .cycle) ∧
      SingleThread 0 x ∧ (∀ i m, ¬ h.birth i m) ∧ h.ks[h.seq.length]? = some k ∧
      Endpoint (linuxOS vvar vdso fa) real (0 : Nat) (KillEffects (linuxOS vvar vdso fa)) k s1 x (some z) ∧ z.via = .entry t ∧
      Narrow (linuxOS vvar vdso fa) k (0 : Nat) z t .seccompKill ∧
      Call.CallStep (linuxOS vvar vdso fa) real D (0 : Nat) (.running k s) (.running k s1) ∧
      Call.CallStep (linuxOS vvar vdso fa) real D (0 : Nat) (.running k s1) (.ended .seccompKill) := by
  let x := cycleRun (linuxOS vvar vdso fa) s s1 k
  let st : RunStep := ⟨0, false, .cycle, s, s1⟩
  let h : History := ⟨[st], [k, k], fun _ => .user, fun _ _ => False⟩
  let z : Stop := ⟨s1, .entry t, .killed (linuxOS vvar vdso fa).calls.sigsys true, s1.mem, fun _ => False, (linuxOS vvar vdso fa).Output k, .seccompKill, ([], [])⟩
  have law : Ystep vvar vdso fa real D id h := by
    intro i a m n ha hm hn
    cases i <;> simp [h] at ha
    simp [h] at hm hn
    subst a m n
    exact ⟨rfl, rfl, el0, el1⟩
  have obs : Observed real atomicOK s k 0 x h := by
    refine ⟨rfl, by simp [x, cycleRun], ?_, rfl, rfl, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro i a ha
        cases i <;> simp [h] at ha
        subst a
        exact ⟨rfl, cyc⟩
      · intro a ha
        simp [h] at ha
        subst a
        rfl
      · intro i a b _ hb
        simp [h] at hb
      · intro i j a b _ hb ne
        cases j
        · omega
        · simp [h] at hb
    · intro i m
      cases i <;> simp [h, RunStep.spawns, st]
  have cut : Cut id 0 filters x k [st] := by
    refine ⟨thr, inst, mode, ⟨s, by simp [x, cycleRun]⟩, ?_, ?_, ?_, ?_⟩
    · intro i u hu
      by_cases hi : i = 0
      · simp [thr, hi]
      · simp [x, cycleRun, hi] at hu
    · exact fun _ _ _ _ _ _ eq => eq
    · constructor
      · intro i a u ha hu _
        cases i <;> simp [st] at ha
        subst a
        simp [x, cycleRun] at hu
        subst u
        rfl
      · intro i a ha hu
        cases i <;> simp [st] at ha
        subst a
        simp [x, cycleRun] at hu
    · intro n
      by_cases hn : n = 0
      · subst hn
        simp [threadStates, st, x, cycleRun]
      · simp [threadStates, st, x, cycleRun, hn, Ne.symm hn]
  have dec : (linuxOS vvar vdso fa).calls.seccomp k (callNr (userSide t)) (callArgs (userSide t)) = .killThread ∨
      (linuxOS vvar vdso fa).calls.seccomp k (callNr (userSide t)) (callArgs (userSide t)) = .killProcess := kill
  have ev : (linuxOS vvar vdso fa).Event s1 t k (0 : Nat) (.terminal (.killed (linuxOS vvar vdso fa).calls.sigsys true)) := by
    refine .inr ?_
    simp only [sync, ec, ↓reduceIte]
    unfold OSContract.SvcEvent
    rcases dec with e | e <;> rw [e]
  have svcev : (linuxOS vvar vdso fa).SvcEvent (userSide t) k (0 : Nat)
      (.terminal (.killed (linuxOS vvar vdso fa).calls.sigsys true)) := by
    unfold OSContract.SvcEvent
    rcases dec with e | e <;> rw [e]
  have endp : Endpoint (linuxOS vvar vdso fa) real (0 : Nat) (KillEffects (linuxOS vvar vdso fa)) k s1 x (some z) :=
    ⟨⟨rfl, rfl⟩, ⟨entry, ev⟩, ⟨fun _ hc => hc, rfl⟩, fun _ _ => rfl, rfl⟩
  have narrow : Narrow (linuxOS vvar vdso fa) k (0 : Nat) z t .seccompKill := ⟨rfl, rfl, ⟨sync, ec⟩, svcev, dec.imp id Or.inl⟩
  have own : OwnStep (linuxOS vvar vdso fa) real D (0 : Nat) k s k s1 := ⟨k, s, .done ⟨rfl, rfl⟩, .inl ⟨cyc, el0, el1, rfl⟩⟩
  exact ⟨x, h, z, rfl, rfl, rfl, rfl, rfl, rfl, svcev, cut, obs, law, rfl, fun i a ha => by cases i <;> simp [h] at ha; subst a; rfl,
    cut.single (obs.path law) pol, obs.noBirth law pol inst mode, rfl, endp, rfl, narrow,
    .own own, Endpoint.call endp (.done ⟨rfl, rfl⟩) rfl narrow⟩

end OSWitness.Standard.V1ProcessFrame
end
