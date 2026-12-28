/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CutStop
public import OSWitness.Standard.V1RowPolicy
public import OSWitness.Standard.V1CutEnvironment

/-!
# Controls for the D2642 contract fixes (F1–F5, Doug D2642; text confirmed as OSW 917fef8)

F1 (`Deploy.SvcEntry` in `KernelStep`), F2 (`Deploy.ReparkStep`), F3 (`Deploy.Stop`,
`TerminalLaw`, `EndpointF`, `SeqAArch64`, `Trust`, `EndingCovers`) and F5 (`V1ProcessFrame.Narrow`)
are in place. This module holds their controls and F4.

F4 is a theorem, not a contract change. Under the deployed filter (`fourRows` hypothesis),
number 128 (`restart_syscall`, including kernel-generated restarts that re-enter through SVC)
is killed by seccomp and never reaches the all-memory row.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard.V1ProcessFrame
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open OSWitness.Standard.V1ProcessFrame
open IsaWitness.Std (State)
set_option autoImplicit false

variable (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
  (tidOf : Nat → O.Tid)

/-! ## F1 · in place (D2642)

`Deploy.KernelStep` now selects the call footprint only for `Deploy.SvcEntry`. The control
below states the effect. -/

/-- F1 control: on an asynchronous entry the footprint is exactly the changed bytes, with no
synchronization set, whatever EC the stale ESR carries. -/
theorem KernelStep.async {k k' : O.K} {st : RunStep} (h : KernelStep O real tidOf k k' st) :
    ∃ reads writes sync spawns t, st.kind = .atomic reads writes sync spawns ∧
      EntryStep real st.pre t ∧ ((entryOf st.pre t).kind ≠ .sync →
        (∀ p, reads p ↔ Changed st p) ∧ (∀ p, writes p ↔ Changed st p) ∧ ∀ p, ¬ sync p) := by
  obtain ⟨_, r, w, y, sp, hk, t, he, _, hr, hw, hy, _⟩ := h
  refine ⟨r, w, y, sp, t, hk, he, fun hne => ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩⟩
  · rw [hr p]; simp [SvcEntry, hne]
  · rw [hw p]; simp [SvcEntry, hne]
  · rw [hy p]; simp [SvcEntry, hne]

/-! ## F2 · repark as its own raw step (`Deploy.ReparkStep`) -/

/-- F2 control: a repark changes neither the kernel record nor the state. -/
theorem ReparkStep.stutter {k k' : O.K} {st : RunStep} (h : ReparkStep O tidOf k k' st) :
    k' = k ∧ st.post = st.pre := by
  obtain ⟨_, _, _, _, _, _, _, _, hk, hs, _⟩ := h
  exact ⟨hk, hs⟩

/-- F2: the raw view folds a repark as the existing stuttering own step (`V1CutStop.repark`). -/
theorem ReparkStep.own {k k' : O.K} {st : RunStep} (h : ReparkStep O tidOf k k' st) :
    OwnStep O real D (tidOf st.n) k st.pre k' st.post := by
  obtain ⟨_, _, _, _, _, hel, _, ⟨r, saved⟩, hk, hs, _⟩ := h
  rw [hk, hs]
  exact repark (D := D) (real := real) hel saved

/-! ## F3 · the terminal receipt, its cause and its output (`Deploy.EndpointF`) -/

/-- F3: with no terminal stop the new conclusion is the old one. -/
theorem endpointF_none {termFP : O.K → O.Tid → Nat → Prop} {tid : O.Tid} {k : O.K}
    {s : State} {x : RealRun} :
    EndpointF O real termFP tid k s x none ↔ O.Output k = x.output :=
  Iff.rfl

/-- F3 control: the observed output is the prefix output plus exactly the recorded terminal
writes. Dropped final writes or invented output fail. -/
theorem EndpointF.output {termFP : O.K → O.Tid → Nat → Prop} {tid : O.Tid} {k : O.K}
    {s : State} {x : RealRun} {z : Stop} (h : EndpointF O real termFP tid k s x (some z)) :
    x.output = ((O.Output k).1 ++ z.termOut.1, (O.Output k).2 ++ z.termOut.2) := by
  obtain ⟨e, law, _⟩ := h
  rw [← e.2.2.2.2]
  exact law

/-- F3 control: every terminal memory write lies in the OS terminal footprint, and memory
outside the recorded writes is unchanged. -/
theorem EndpointF.frame {termFP : O.K → O.Tid → Nat → Prop} {tid : O.Tid} {k : O.K}
    {s : State} {x : RealRun} {z : Stop} (h : EndpointF O real termFP tid k s x (some z)) :
    (∀ p, z.writes p → termFP k tid p) ∧ ∀ a, ¬ z.writes a → z.finalMem[a]? = z.pre.mem[a]? :=
  ⟨h.2.2.1, h.1.2.2.2.1⟩

/-- If a program ends by its own exit or by a seccomp kill, its whole output was there before the end. -/
theorem EndpointF.quiet_exit {termFP : O.K → O.Tid → Nat → Prop} {tid : O.Tid} {k : O.K}
    {s : State} {x : RealRun} {z : Stop} (h : EndpointF O real termFP tid k s x (some z))
    (c : z.cause = .exitCall ∨ z.cause = .seccompKill) : x.output = O.Output k := by
  have q : z.termOut = ([], []) := by
    have hc := h.2.2.2
    unfold CauseOK at hc
    rcases c with c | c <;> simp only [c] at hc
    · exact hc.2.2
    · obtain ⟨_, -, -, -, -, q⟩ := hc; exact q
  rw [EndpointF.output O real h, q]; simp

/-- If a signal ends the program at an entry that is no system call, its whole output was there before. -/
theorem EndpointF.quiet_signal {termFP : O.K → O.Tid → Nat → Prop} {tid : O.Tid} {k : O.K}
    {s t : State} {x : RealRun} {z : Stop} (h : EndpointF O real termFP tid k s x (some z))
    (c : z.cause = .externalKill ∨ z.cause = .fatalSignal) (via : z.via = .entry t) (no : ¬ SvcEntry z.pre t) :
    x.output = O.Output k := by
  have q : z.termOut = ([], []) := by
    have hc := h.2.2.2
    unfold CauseOK at hc
    rcases c with c | c <;> simp only [c] at hc <;> exact hc.2 t via no
  rw [EndpointF.output O real h, q]; simp

/-- Fixed test. A signal that ends the program in a system call may leave bytes that the call has printed already. -/
theorem CauseOK.bytes_in_call {k : O.K} {tid : O.Tid} {z : Stop} {t : State} (b : List (BitVec 8) × List (BitVec 8))
    (h : CauseOK O k tid z) (c : z.cause = .fatalSignal) (via : z.via = .entry t) (svc : SvcEntry z.pre t) :
    CauseOK O k tid { z with termOut := b } := by
  unfold CauseOK at h ⊢
  simp only [c] at h ⊢
  refine ⟨h.1, fun t' via' no => ?_⟩
  have e : StopSource.entry t = .entry t' := via.symm.trans via'
  cases e
  exact absurd svc no

/-! ## F4 · `restart_syscall` cannot reach its row under the deployed filter -/

variable {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction} {prog : List Nat}

/-- F4: with the deployed singleton filter (the `fourRows` hypothesis), seccomp kills number 128
in both modes. A kernel-generated restart re-enters through SVC with X8 = 128, so it is
covered as well. Strict mode kills it with SIGKILL, the filter with SIGSYS. -/
theorem restartKilled
    (only : ∀ n : Nat, n < 2^32 → ∀ args, fa [prog] n args ≠ .killProcess →
      n ∈ ([94, 64, 98, 22] : List Nat))
    (k : LinuxK) (installed : k.seccompFilters = [prog]) (args : Fin 6 → BitVec 64) :
    linuxSeccomp fa k nrRestartSyscall args = .killBySignal SIGKILL ∨
      linuxSeccomp fa k nrRestartSyscall args = .killProcess := by
  cases mode : k.seccompStrict with
  | true =>
    left
    simp only [linuxSeccomp, mode, ↓reduceIte]
    simp [seccompStrictAllowed, nrRestartSyscall, nrRead, nrWrite, nrExit, nrRtSigreturn]
  | false =>
    right
    simp only [linuxSeccomp, installed, mode, Bool.false_eq_true, ↓reduceIte, List.cons_ne_nil]
    by_cases h : fa [prog] nrRestartSyscall args = .killProcess
    · exact h
    · exact absurd (only nrRestartSyscall (by decide) args h) (by decide)

/-- In strict mode a call outside the four allowed ones ends the run by SIGKILL without a core, and nothing
else can happen (kernel/seccomp.c:1084, D4701). -/
theorem strictKills (vvar vdso : VA) (k : LinuxK) (u : UserSide) (tid : Nat) (o : EventOutcome LinuxK Nat)
    (strict : k.seccompStrict = true) (nr : callNr u ∉ seccompStrictAllowed) :
    (linuxOS vvar vdso fa).SvcEvent u k tid o ↔ o = .terminal (.killed SIGKILL false) := by
  have eq : (linuxOS vvar vdso fa).calls.seccomp k (callNr u) (callArgs u) = .killBySignal SIGKILL := by
    show linuxSeccomp fa k _ _ = _
    simp [linuxSeccomp, strict, nr]
  unfold OSContract.SvcEvent
  rw [eq]
  exact Iff.rfl

/-- F4: an SVC whose number is 128 ends the run with SIGSYS, or in strict mode with SIGKILL. It never dispatches to the
all-memory row. -/
theorem restartTerminal
    (only : ∀ n : Nat, n < 2^32 → ∀ args, fa [prog] n args ≠ .killProcess →
      n ∈ ([94, 64, 98, 22] : List Nat))
    (vvar vdso : VA) (k : LinuxK) (u : UserSide) (tid : Nat) (o : EventOutcome LinuxK Nat)
    (installed : k.seccompFilters = [prog]) (nr : callNr u = nrRestartSyscall)
    (h : (linuxOS vvar vdso fa).SvcEvent u k tid o) :
    o = .terminal (.killed SIGKILL false) ∨
      o = .terminal (.killed (linuxOS vvar vdso fa).calls.sigsys true) := by
  have eq := restartKilled only k installed (callArgs u)
  rw [← nr] at eq
  change (linuxOS vvar vdso fa).calls.seccomp k (callNr u) (callArgs u) = _ ∨
    (linuxOS vvar vdso fa).calls.seccomp k (callNr u) (callArgs u) = _ at eq
  unfold OSContract.SvcEvent at h
  rcases eq with eq | eq <;> rw [eq] at h
  · exact Or.inl h
  · exact Or.inr h

end OSWitness.Standard.V1ProcessFrame
end
