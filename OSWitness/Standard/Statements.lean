/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Premise
/-!
# Statements the Standard layer proves in Phase B (DESIGN §13 A-F7b item 7). Statements only.

`SeqViewSound` (D1678): under the two trusted premises (`ExecSingleThread`, `Trust`), every
execution has a sequential view of its one thread (`SeqViewV1`). The view is over model states
whose user sides are the execution's. Each own step is: environment steps (`EnvChain`, each a named
effect that keeps the registers), then one EL0 Sail cycle, or one kernel event that resumes or
blocks the thread. After the last own step, the environment steps end in a kernel state whose
output is the execution's. This is what makes the per-thread contract reasoning sound.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false

variable (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
  (tidOf : Nat → O.Tid)

/-- Same registers and physical memory: what `SCRun` carries from one step to the next. -/
def SameRM (a b : State) : Prop := a.regs = b.regs ∧ a.mem = b.mem

/-- Environment steps on thread `tid`'s view, from `(k, s)` to `(k', p)`. Each step starts from the
current state (`SameRM`), is one of the deployment's named effects, keeps the registers (premise
gap G2: an environment effect writes no register of the thread), and keeps the thread's saved
registers (Doug spine change 2: no ptrace or debugger attach; row D-NOPTRACE). -/
inductive EnvChain (tid : O.Tid) : O.K → State → O.K → State → Prop
  | done {k s p} : SameRM s p → EnvChain tid k s k p
  | env {k s q k₁ q' k' p} : SameRM s q → D.envEffects k tid (userSide q) k₁ (userSide q') →
      q'.regs = q.regs → O.threads.saved k₁ tid = O.threads.saved k tid →
      EnvChain tid k₁ q' k' p → EnvChain tid k s k' p

/-- One own step of thread `tid`, from state `s` (after its previous own step, or its start) with
kernel state `k`, to state `s'` with `k'`. First environment steps, then one of:
- a whole Sail cycle from EL0 to EL0 (kernel state kept); a cycle that takes an exception is an
  `EntryStep` and its event (Doug spine change 2, item 4);
- a kernel event that resumes the thread at `s'`, or blocks it (`s'` the entry state);
- a wake: the thread is blocked (at EL ≠ 0, its registers saved in the kernel state after the
  environment steps; environment steps keep registers, so it was at EL ≠ 0 at the start); the kernel
  returns to it at `WakeRegs` of the saved registers, with the current mappings and memory, or it
  stays blocked (a wake that re-parks) (item 4). In a view, the only state at EL ≠ 0 that starts an
  own step is the entry state a block left. -/
def OwnStep (tid : O.Tid) (k : O.K) (s : State) (k' : O.K) (s' : State) : Prop :=
  ∃ kp p, EnvChain O D tid k s kp p ∧
    ((SailCycleV42 real p s' ∧ p.regs.PSTATE.EL = 0#2 ∧ s'.regs.PSTATE.EL = 0#2 ∧ k' = kp) ∨
     (∃ t, EntryStep real p t ∧ O.Event p t kp tid (.resume s' tid k')) ∨
     (∃ t, EntryStep real p t ∧ O.Event p t kp tid (.block k') ∧ s' = t) ∨
     (p.regs.PSTATE.EL ≠ 0#2 ∧ ∃ r, O.threads.saved kp tid = some r ∧
       ((∃ r', WakeRegs r r' ∧
          O.ReturnAs ⟨r', (userSide p).map, (userSide p).mem⟩ kp tid (.resume s' tid k')) ∨
        (s' = p ∧ k' = kp))))

/-- The state before own step `i`: the start state with the run's initial physical memory (`SCRun`
starts from `x.init`; the start state fixes only the registers), then the state after step `i - 1`. -/
def prevState (x : RealRun) (main : Nat) (ys : List State) : Nat → Option State
  | 0 => (x.start main).map fun s => { s with mem := x.init }
  | i + 1 => ys[i]?

/-- v1 sequential view of `x`: model states `ys` with `x.states main`'s user sides, kernel states
`ks` from a launch state, each own step an `OwnStep`, and, after the environment steps that follow
the last own step, a kernel state whose output is `x.output` (burn-3 W1).

A blocked step (`.block`, `s'` the entry state at EL1) is followed by the next own step from that
entry state: its event (a kernel resume) carries the wake-up (burn-3 W2). In v1 there is no other
thread, so a block is final or the kernel resumes it. -/
abbrev SeqViewV1Data (main : Nat) (x : RealRun) (k0 : O.K) (ys : List State) (ks : List O.K) :
    Prop :=
    LaunchK O tidOf main x k0 ∧ ys.map userSide = (x.states main).map userSide ∧
    ks.length = ys.length + 1 ∧ ks[0]? = some k0 ∧
    (∀ i s s' k k', prevState x main ys i = some s → ys[i]? = some s' → ks[i]? = some k →
      ks[i + 1]? = some k' → OwnStep O real D (tidOf main) k s k' s') ∧
    (∃ kl sl kf p, ks[ys.length]? = some kl ∧ prevState x main ys ys.length = some sl ∧
      EnvChain O D (tidOf main) kl sl kf p ∧ O.Output kf = x.output)

/-- v1 sequential view of `x` (see `SeqViewV1Data`). -/
def SeqViewV1 (main : Nat) (x : RealRun) : Prop :=
  ∃ (k0 : O.K) (ys : List State) (ks : List O.K), SeqViewV1Data O real D tidOf main x k0 ys ks


/-- Phase B obligation (v1; Doug D1678, replacing the earlier `ThreadView` shape): under the two
trusted premises, every execution of the deployment has a v1 sequential view of its one thread.
Statement only. -/
def SeqViewSound (main : Nat) : Prop :=
  ExecSingleThread O D main → Trust O real D tidOf main →
    ∀ x : RealRun, D.Executes x → SeqViewV1 O real D tidOf main x

/-- `SeqViewV1Data` gives the v1 sequential view (for a trusted view strengthening stated on its
data, e.g. the card's `TrustV`, Doug 16:28Z). -/
theorem seqViewV1_of_data {main : Nat} {x : RealRun} {k0 : O.K} {ys : List State} {ks : List O.K}
    (h : SeqViewV1Data O real D tidOf main x k0 ys ks) : SeqViewV1 O real D tidOf main x :=
  ⟨k0, ys, ks, h⟩

end OSWitness.Standard
end
