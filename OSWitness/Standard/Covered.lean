/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.StatementsDefs
public import OSWitness.Linux.Calls.UnmodelledFacts
public import OSWitness.Linux.OSDefs
public import OSWitness.Linux.Calls.TableLawsLift
public import OSWitness.Linux.Calls.Table
/-!
# No run ends as not covered (D4769)

For 32 Linux calls our rules don't say everything that Linux does (`uncoveredCalls`). The record of a run may end
at such a call as `Termination.notCovered`. `Covered` is the separate statement that this can't happen to a program:
no reachable state has an event that ends as not covered. It belongs beside every claim about runs with system
calls. The claims themselves don't say it.
A program that starts another one in its place (`execve`) is covered; its record ends there (`Termination.replaced`).

* `event_notCovered`: such an event is an SVC with one of the 32 numbers that seccomp allows or logs.
* `covered_iff`: so a program is covered exactly if it reaches no such SVC.
* `Covered.ending`: then no observed ending of the program is "not covered".
* `Covered.ending_from`: the same, if only the run's own launch record has to satisfy `P`.
* `svc_notCovered`: at each of the 32 numbers, `ptrace` for example, the record can end so if seccomp allows or logs
  the call.
* `cause_notCovered`: the receipt of a record that ends so says it, and only then.
* `covered_of_filter`: for example, if at every reachable state the seccomp filter lets none of the 32 through.
-/
@[expose] public section
namespace OSWitness.Standard
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

section
variable (O : OSContract) (real : Type) [Sail.SailReal real] (D : DeploymentConstraints O) (tidOf : Nat → O.Tid)

/-- The registers and the memory of `s`, with the kernel record `k`, are those at a boundary of a sequential run of
`main` whose real run and launch record satisfy `P` (the program and how it is started). An observed ending shares only
registers and memory with the last boundary (`Endpoint`), so the rest of `s` is free. -/
def ReachedAt (P : RealRun → O.K → Prop) (main : Nat) (k : O.K) (s : State) : Prop :=
  ∃ x k0 seq ks s0 i b, P x k0 ∧ LaunchK O tidOf main x k0 ∧ SeqRunK O real D tidOf main x k0 seq ks ∧
    x.start main = some s0 ∧ ks[i]? = some k ∧ cutBoundary { s0 with mem := x.init } seq i = some b ∧
    b.regs = s.regs ∧ b.mem = s.mem

/-- No reachable state has an event that ends as not covered.

It speaks only of runs of one thread (`SeqRunK` has only steps of `main`), not of the calls of other threads. `P` must
be the one of the claim beside it: if no run satisfies `P`, this is true for no reason.

Only the 32 calls of `uncoveredCalls` are meant. Other gaps are not in it, for example `ppoll` (73) and `epoll_pwait`
(22) with a signal mask, where Linux can deliver a signal that is blocked outside the call. The lists in Linux/Ledger name more. -/
def Covered (P : RealRun → O.K → Prop) (main : Nat) : Prop :=
  ∀ k s t, ReachedAt O real D tidOf P main k s → EntryStep real s t →
    ¬ O.Event s t k (tidOf main) (.terminal .notCovered)
end

namespace Covered

private theorem delivery {O : OSContract} {u : UserSide} {k : O.K} {tid : O.Tid} {sig : Signal} {f : Bool} :
    ¬ O.DeliverCore u k tid sig f (.terminal .notCovered) := by
  rintro (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩) <;> cases h

private theorem deliver {O : OSContract} {u : UserSide} {k : O.K} {tid : O.Tid} {sig : Signal} {f : Bool} :
    ¬ O.Deliver u k tid sig f (.terminal .notCovered) := by
  intro h
  generalize ho : EventOutcome.terminal .notCovered = o at h
  induction h with
  | one h => subst ho; rcases h with ⟨_, _, _, _, _, h⟩ | ⟨_, h⟩ <;> exact delivery h
  | more _ _ _ ih => exact ih ho

private theorem returnAs {O : OSContract} {u : UserSide} {k : O.K} {tid : O.Tid} :
    ¬ O.ReturnAs u k tid (.terminal .notCovered) := by
  rintro (⟨_, _, _, _, h⟩ | ⟨_, _, h⟩)
  · cases h
  · exact deliver h

private theorem switchFrom {O : OSContract} {u : UserSide} {k : O.K} {tid : O.Tid} :
    ¬ O.SwitchFrom u k tid (.terminal .notCovered) := by
  rintro (h | ⟨_, _, _, _, _, h⟩)
  · cases h
  · exact returnAs h

private theorem toUser {O : OSContract} {u : UserSide} {k : O.K} {tid : O.Tid} :
    ¬ O.ReturnToUser u k tid (.terminal .notCovered) := by
  rintro (h | h)
  · exact returnAs h
  · exact switchFrom h

/-- Only a row that says so ends a call as not covered. -/
private theorem outcome {O : OSContract} {u : UserSide} {k : O.K} {tid : O.Tid} {r : CallResult O.K}
    (h : O.CallOutcome u k tid r (.terminal .notCovered)) : r = .terminal .notCovered := by
  cases r with
  | done e u' => exact absurd h.2.2.2 toUser
  | block key => exact absurd h switchFrom
  | restart kind ws u' =>
    rcases h.2.2.2.2 with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩
    · exact absurd h toUser
    · exact absurd h deliver
    · cases h
  | terminal t => cases h; rfl

/-! ## Linux -/

private theorem idNever : ∀ p ∈ idRowList, ∀ i, ¬ p.2 i (.terminal .notCovered) := by
  simp only [idRowList, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => nomatch h⟩ <;> intro i h
  all_goals simp [namespaceRow, CallRow.andThen, unmodelledRow, setregidRow, setgidRow, setreuidRow, setuidRow, setresuidRow,
    setresgidRow, setgroupsRow, setIdsRow, setfsuidRow, setfsgidRow, setFsRow, getThreeRow, getgroupsRow, getIdRow] at h

private theorem execNever : ∀ i, ¬ execveRow i (.terminal .notCovered) := by
  rintro i (⟨_, _, _, -, -, h⟩ | ⟨-, h⟩)
  · cases h
  · rcases h with ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | h <;> cases h

private theorem rowNever : ∀ p ∈ linuxRowList, ∀ i, ¬ p.2 i (.terminal .notCovered) := by
  rw [linuxRowList, List.forall_mem_append, List.forall_mem_append]
  refine ⟨⟨?_, idNever⟩, List.forall_mem_singleton.mpr execNever⟩
  simp only [afterRowList, List.cons_append, List.nil_append, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => nomatch h⟩ <;> intro i h
  all_goals first
    | (cases h; done)
    | (obtain ⟨_, _, h, _⟩ := h; cases h; done)
    | (rcases h with ⟨_, _, h, _⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h; done)
    | (rcases h with ⟨_, _, _, _, _, h⟩ | ⟨_, h⟩ <;> cases h; done)
    | (simp [CallRow.andThen, readRow, outRead, openatRow, fdCreate, closeRow, clockNanosleepRow, getpidRow, gettidRow,
        schedYieldRow, identity, plainDone, dupRow, eventfd2Row, epollCreate1Row, fcntlRow, ioctlRow, unmodelledRow,
        getdents64Row, opaqueKeep, shutdownRow, keepRow, madviseRow, tgkillRow, threadKill,
        setTidAddressRow, setRobustListRow, wait4Row, waitidRow, WaitShape, cloneRow, clone3Row, cloneEffect,
        futexRow, timerChangeRow, sigtimedwaitRow, sigqueueRow, unlockRow] at h; done)

private theorem unmodelledNever {o : Bool} {i : CallInput LinuxK Nat} :
    ¬ unmodelledRow o i (.terminal .notCovered) := by
  rintro (⟨_, _, h, _⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩) <;> cases h

theorem row_notCovered {n : Nat} {row : CallRow LinuxK Nat} {i : CallInput LinuxK Nat} (h : linuxRow n = some row)
    (hr : row i (.terminal .notCovered)) : ∃ c ∈ uncoveredCalls, c.nr = n := by
  unfold linuxRow at h
  split at h
  · rename_i row' hl
    cases h
    exact absurd hr (rowNever _ (TableLaws.lookup_mem _ _ _ hl) i)
  · split at h
    · cases h
      exact absurd hr unmodelledNever
    · obtain ⟨c, hc, -⟩ := Option.map_eq_some_iff.mp h
      exact ⟨c, List.mem_of_find?_eq_some hc, by simpa using List.find?_some hc⟩

variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}

/-- The event ends as not covered only at an SVC with one of the 32 numbers that seccomp allows or logs. -/
theorem event_notCovered {s t : State} {k : LinuxK} {tid : Nat}
    (h : (linuxOS vvar vdso fa).Event s t k tid (.terminal .notCovered)) :
    (entryOf s t).kind = .sync ∧ (entryOf s t).ec = 0x15#6 ∧
      (∃ c ∈ uncoveredCalls, c.nr = callNr (userSide t)) ∧
      (linuxSeccomp fa k (callNr (userSide t)) (callArgs (userSide t)) = .allow ∨
        linuxSeccomp fa k (callNr (userSide t)) (callArgs (userSide t)) = .log) := by
  rcases h with ⟨_, _, h⟩ | h
  · cases h
  split at h
  · rename_i hk
    split at h
    · rename_i he
      refine ⟨hk, he, ?_⟩
      unfold OSContract.SvcEvent at h
      split at h
      case h_1 hs | h_2 hs =>
        refine ⟨?_, by first | exact .inl hs | exact .inr hs⟩
        split at h
        · rcases h with ⟨_, _, _, h⟩ | ⟨_, h⟩
          · exact absurd h toUser
          · exact absurd h deliver
        · split at h
          · rename_i hrow
            obtain ⟨res, hr, ho⟩ := h
            cases outcome ho
            exact row_notCovered hrow hr
          · obtain ⟨_, h⟩ := h
            cases outcome h
      · obtain ⟨_, h⟩ := h; cases outcome h
      · cases h
      · cases h
      · cases h
      · exact absurd h deliver
    · obtain ⟨cls, -, h⟩ := h
      cases cls with
      | resolved => obtain ⟨_, _, _, _, _, _, h⟩ := h; exact absurd h toUser
      | emulated => obtain ⟨_, _, h⟩ := h; exact absurd h toUser
      | unresolved sig => exact absurd h deliver
      | silent => obtain ⟨_, _, _, h⟩ := h; exact absurd h toUser
  · obtain ⟨cls, -, h⟩ := h
    cases cls with
    | silent => obtain ⟨_, _, _, h⟩ := h; exact absurd h toUser
    | unresolved sig => exact absurd h deliver
    | resolved => exact h.elim
    | emulated => exact h.elim

theorem linuxRow_uncovered : ∀ c ∈ uncoveredCalls, linuxRow c.nr = some (uncoveredRow c) := by
  simp only [uncoveredCalls, List.forall_mem_cons]
  repeat' apply And.intro
  all_goals first | rfl | exact fun _ h => nomatch h

/-- The new ending is not empty: an SVC with one of the 32 numbers can end so if seccomp allows or logs the call. -/
theorem svc_notCovered {c : UnmodelledCall} (hc : c ∈ uncoveredCalls) {u : UserSide} {k : LinuxK} {tid : Nat}
    (hn : callNr u = c.nr) (hs : linuxSeccomp fa k (callNr u) (callArgs u) = .allow ∨
      linuxSeccomp fa k (callNr u) (callArgs u) = .log) :
    (linuxOS vvar vdso fa).SvcEvent u k tid (.terminal .notCovered) := by
  have hr : linuxRow (callNr u) = some (uncoveredRow c) := hn ▸ linuxRow_uncovered c hc
  have h9 : callNr u ≠ nrRtSigreturn := fun h => by rw [h, linuxRow_sigreturn] at hr; cases hr
  have h2 : callNr u ≠ (linuxOS vvar vdso fa).calls.nrSigreturn := h9
  have h3 : (linuxOS vvar vdso fa).calls.row (callNr u) = some (uncoveredRow c) := hr
  rcases hs with hs | hs
  all_goals
    have h1 : (linuxOS vvar vdso fa).calls.seccomp k (callNr u) (callArgs u) = _ := hs
    simp only [OSContract.SvcEvent, h1, ite_eq_right h2, h3]
    exact ⟨_, uncoveredRow_notCovered c _, rfl⟩

/-- The receipt says "not covered" exactly for a record that ends so. -/
theorem cause_notCovered {O : OSContract} {k : O.K} {tid : O.Tid} {z : Stop} (h : CauseOK O k tid z) :
    z.cause = .notCovered ↔ z.reason = .notCovered := by
  unfold CauseOK at h
  split at h <;> rename_i hc <;> rw [hc]
  · obtain ⟨-, ⟨_, hr⟩, -⟩ := h; simp [hr]
  · obtain ⟨t, -, -, he, hs, -⟩ := h
    refine ⟨nofun, fun hr => ?_⟩
    rw [hr] at he
    unfold OSContract.SvcEvent at he
    rcases hs with hs | hs | ⟨_, hs⟩ <;> rw [hs] at he <;> cases he
  · obtain ⟨⟨_, -, hr⟩, -⟩ := h; simp [hr, OSContract.killedBy]
  · obtain ⟨⟨_, _, hr⟩, -⟩ := h; simp [hr]
  · obtain ⟨_, -, -, hr, -⟩ := h; simp [hr]
  · obtain ⟨_, -, -, ⟨_, _, _, hr⟩, -⟩ := h; simp [hr]

/-- The statement of `SeqAArch64`, and the launch record of that run satisfies `P`. This says more than `SeqAArch64`, so
`Trust` alone doesn't give it. That a run starts with such a record, for example with the filters of `LaunchCfgK`, is a
fact about the deployment. -/
def RunFrom (O : OSContract) (real : Type) [Sail.SailReal real] (D : DeploymentConstraints O) (tidOf : Nat → O.Tid)
    (P : RealRun → O.K → Prop) (termFP : O.K → O.Tid → Nat → Prop) (z : Option Stop) (main : Nat) (x : RealRun) : Prop :=
  SingleThread main x →
  ∃ k0 seq ks kf, P x k0 ∧ LaunchK O tidOf main x k0 ∧ LaunchGround O D tidOf main x k0 ∧
    SeqRunK O real D tidOf main x k0 seq ks ∧
    (threadStates seq main).map userSide = (x.states main).map userSide ∧
    ks.getLast? = some kf ∧
    ∃ s0 sEnd, x.start main = some s0 ∧
      cutBoundary { s0 with mem := x.init } seq seq.length = some sEnd ∧
      EndpointF O real termFP (tidOf main) kf sEnd x z

/-- `RunFrom` contains `SeqAArch64`. -/
theorem RunFrom.seq {O : OSContract} {real : Type} [Sail.SailReal real] {D : DeploymentConstraints O} {tidOf : Nat → O.Tid}
    {P : RealRun → O.K → Prop} {termFP : O.K → O.Tid → Nat → Prop} {z : Option Stop} {main : Nat} {x : RealRun}
    (run : RunFrom O real D tidOf P termFP z main x) : SeqAArch64 O real D tidOf termFP z main x := fun one =>
  have ⟨k0, seq, ks, kf, _, rest⟩ := run one
  ⟨k0, seq, ks, kf, rest⟩

/-- No observed ending of a covered program is "not covered", if the launch record of the run itself satisfies `P`. Use
this one for a program that is covered only because of its filter. -/
theorem ending_from {O : OSContract} {real : Type} [Sail.SailReal real] {D : DeploymentConstraints O} {tidOf : Nat → O.Tid}
    {P : RealRun → O.K → Prop} {main : Nat} (h : Covered O real D tidOf P main)
    {termFP : O.K → O.Tid → Nat → Prop} {x : RealRun} {z : Stop} (one : SingleThread main x)
    (run : RunFrom O real D tidOf P termFP (some z) main x) : z.reason ≠ .notCovered ∧ z.cause ≠ .notCovered := by
  obtain ⟨k0, seq, ks, kf, hp, hl, -, hr, -, hk, s0, b, hs, hb, ⟨⟨hregs, hmem⟩, adm, -⟩, -, -, hc⟩ := run one
  have no : z.reason ≠ .notCovered := by
    intro hz
    unfold Stop.Admitted at adm
    rw [hz] at adm
    split at adm
    · refine h kf z.pre _ ⟨x, k0, seq, ks, s0, seq.length, b, hp, hl, hr, hs, ?_, hb, hregs, hmem⟩ adm.1 adm.2
      rw [← hk, List.getLast?_eq_getElem?, hr.1, Nat.add_sub_cancel]
    · exact returnAs adm.2.2.2
    · cases adm.2
  exact ⟨no, fun h => no ((cause_notCovered hc).mp h)⟩

/-- No observed ending of a covered program is "not covered". `h0` ties the launch records of the run to `P`. -/
theorem ending {O : OSContract} {real : Type} [Sail.SailReal real] {D : DeploymentConstraints O} {tidOf : Nat → O.Tid}
    {P : RealRun → O.K → Prop} {main : Nat} (h : Covered O real D tidOf P main)
    {termFP : O.K → O.Tid → Nat → Prop} {x : RealRun} {z : Stop} (one : SingleThread main x)
    (h0 : ∀ k0, LaunchK O tidOf main x k0 → LaunchGround O D tidOf main x k0 → P x k0)
    (run : SeqAArch64 O real D tidOf termFP (some z) main x) : z.reason ≠ .notCovered ∧ z.cause ≠ .notCovered :=
  ending_from h one fun one =>
    have ⟨k0, seq, ks, kf, hl, hg, rest⟩ := run one
    ⟨k0, seq, ks, kf, h0 k0 hl hg, hl, hg, rest⟩

end Covered

section
variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {real : Type} [Sail.SailReal real] {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat}
  {P : RealRun → LinuxK → Prop} {main : Nat}

/-- A program is covered exactly if it reaches no SVC with one of the 32 numbers that seccomp allows or logs. -/
theorem covered_iff : Covered (linuxOS vvar vdso fa) real D tidOf P main ↔
    ∀ k s t, ReachedAt (linuxOS vvar vdso fa) real D tidOf P main k s → EntryStep real s t → SvcEntry s t →
      (∃ c ∈ uncoveredCalls, c.nr = callNr (userSide t)) →
      linuxSeccomp fa k (callNr (userSide t)) (callArgs (userSide t)) ≠ .allow ∧
        linuxSeccomp fa k (callNr (userSide t)) (callArgs (userSide t)) ≠ .log := by
  constructor
  · intro h k s t hs he hsvc ⟨c, hc, hn⟩
    have no : ∀ a, linuxSeccomp fa k (callNr (userSide t)) (callArgs (userSide t)) = a → a = .allow ∨ a = .log →
        False := fun a ha hal => h k s t hs he (.inr (by
      rw [ite_eq_left hsvc.1, ite_eq_left hsvc.2]
      exact Covered.svc_notCovered hc hn.symm (ha ▸ hal)))
    exact ⟨fun e => no _ e (.inl rfl), fun e => no _ e (.inr rfl)⟩
  · intro h k s t hs he hev
    obtain ⟨hk, hec, hc, ha⟩ := Covered.event_notCovered hev
    exact ha.elim (h k s t hs he ⟨hk, hec⟩ hc).1 (h k s t hs he ⟨hk, hec⟩ hc).2

/-- A program is covered if the filter lets none of the 32 calls through at any reachable state. To use this with
`Covered.ending`, `P` must hold for every start record that `LaunchK` and `LaunchGround` allow, also for one without
filters. `Covered.ending_from` asks only for the start record of the run. -/
theorem covered_of_filter
    (h : ∀ k s, ReachedAt (linuxOS vvar vdso fa) real D tidOf P main k s → ∀ c ∈ uncoveredCalls, ∀ args,
      linuxSeccomp fa k c.nr args ≠ .allow ∧ linuxSeccomp fa k c.nr args ≠ .log) :
    Covered (linuxOS vvar vdso fa) real D tidOf P main :=
  covered_iff.mpr fun k s _ hs _ _ ⟨c, hc, hn⟩ => hn ▸ h k s hs c hc _
end
end OSWitness.Standard
end
