/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.Statements
public import OSWitness.Deploy.V1
public import OSWitness.Linux.OSLaws
/-!
# v1 sequential view: corrected statement shape (B6 draft for burn-3; boss 2026-12-16)

`Standard.SeqViewSound` (spine, Statements.lean) is not provable from `Trust` as stated:
1. **States.** `ThreadView` asks for `SailCycleV42 real s s''` on the states of `x.states`. `Trust`
   (`SeqAArch64`) relates `x.states main` to the model run only through `userSide` (probe 5a). The
   rest of a recorded state is unconstrained, so no Sail relation on it follows.
2. **Order.** `ThreadView`'s cycle case is "a cycle from `s`, then rely". In `SeqRunK`, environment
   steps come between `main`'s steps, so the order is "environment steps from `s`, then the cycle (or
   kernel event)", and the cycle starts at the environment-updated state.
3. **Block.** `KernelStep` admits `.block k'` outcomes (`post = t`, at EL1). `ThreadView` has no case
   for them.

`SeqViewV1` states the view on the model run's own states (`ys`), which agree with `x.states main` in
`userSide`. Each own step is: environment steps (`EnvChain`), then a Sail cycle, or a kernel event
that resumes or blocks. `SeqViewSoundV1` is the obligation. Below, it is instantiated at the real v1
instance (`linuxOS`, `v1Deploy`), and a consumer (`seqViewV1_resume_linux`) is proved from it.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Deploy.V1 OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

variable (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
  (tidOf : Nat → O.Tid)

/-- Same registers and physical memory: what `SCRun` carries from one step to the next. -/
def SameRM (a b : State) : Prop := a.regs = b.regs ∧ a.mem = b.mem

/-- Environment steps on thread `tid`'s view, from `(k, s)` to `(k', p)`. Each step starts from the
current state (`SameRM`), is one of the deployment's named effects, and keeps the registers (premise
gap G2: an environment effect writes no register of the thread). -/
inductive EnvChain (tid : O.Tid) : O.K → State → O.K → State → Prop
  | done {k s p} : SameRM s p → EnvChain tid k s k p
  | env {k s q k₁ q' k' p} : SameRM s q → D.envEffects k tid (userSide q) k₁ (userSide q') →
      q'.regs = q.regs → EnvChain tid k₁ q' k' p → EnvChain tid k s k' p

/-- One own step of thread `tid`, from state `s` (after its previous own step, or its start) with
kernel state `k`, to state `s'` with `k'`. First environment steps, then a whole Sail cycle (kernel
state kept), or a kernel event that resumes the thread at `s'` or blocks it (`s'` the entry state). -/
def OwnStep (tid : O.Tid) (k : O.K) (s : State) (k' : O.K) (s' : State) : Prop :=
  ∃ kp p, EnvChain O D tid k s kp p ∧
    ((SailCycleV42 real p s' ∧ k' = kp) ∨
     (∃ t, EntryStep real p t ∧ O.Event p t kp tid (.resume s' tid k')) ∨
     (∃ t, EntryStep real p t ∧ O.Event p t kp tid (.block k') ∧ s' = t))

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
def SeqViewV1 (main : Nat) (x : RealRun) : Prop :=
  ∃ (k0 : O.K) (ys : List State) (ks : List O.K),
    LaunchK O tidOf main x k0 ∧ ys.map userSide = (x.states main).map userSide ∧
    ks.length = ys.length + 1 ∧ ks[0]? = some k0 ∧
    (∀ i s s' k k', prevState x main ys i = some s → ys[i]? = some s' → ks[i]? = some k →
      ks[i + 1]? = some k' → OwnStep O real D (tidOf main) k s k' s') ∧
    (∃ kl sl kf p, ks[ys.length]? = some kl ∧ prevState x main ys ys.length = some sl ∧
      EnvChain O D (tidOf main) kl sl kf p ∧ O.Output kf = x.output)

/-- The v1 Phase B obligation, corrected shape (proposed to replace `SeqViewSound`). -/
def SeqViewSoundV1 (main : Nat) : Prop :=
  ExecSingleThread O D main → Trust O real D tidOf main →
    ∀ x : RealRun, D.Executes x → SeqViewV1 O real D tidOf main x

/-- Consumer, generic: in a sequential view, every own step that ends in a resume ends in a state
satisfying the contract's resume invariant (R1, `resumesNamed_holds`). -/
theorem ownStep_resume_inv {tid : O.Tid} {k' : O.K} {s' : State}
    {kp : O.K} {p t : State} (h : O.Event p t kp tid (.resume s' tid k')) :
    O.resumeInv s' k' tid :=
  event_resume h

/-! ## At the real v1 instance -/

section V1
variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
  (path : List UInt8) (fp : State → List Buffer)
  (lf : ∀ s k tid, (linuxOS vvar vdso fa).launch.init s k tid →
      (∀ va, (linuxOS vvar vdso fa).threads.footprint k tid va ↔
        InBuffers ((v1LaunchCfg path fp).footprint0 s) va) ∧
      (∀ tid' va, tid' ≠ tid → ¬ (linuxOS vvar vdso fa).threads.footprint k tid' va) ∧
      (∀ va, (linuxOS vvar vdso fa).threads.syncLocs k va ↔
        InBuffers ((v1LaunchCfg path fp).syncLocs0 s) va))
  (chip : OSWitness.Chip.ChipAssumptions) (agree : chip.AgreeOn v1Placement.cpus)
  (mt : ∀ s k tid, (linuxOS vvar vdso fa).resumeInv s k tid → v1Observers.Quiet s →
      IsaWitness.Std.Release.OsMaintainedPremises s)
  (Executes : RealRun → Prop)

/-- The v1 obligation at the real instance: `linuxOS`, `v1Deploy`, thread ids = hardware thread
numbers. It typechecks: this is the statement Phase B proves. -/
abbrev v1SeqViewSound (main : Nat) : Prop :=
  SeqViewSoundV1 (linuxOS vvar vdso fa) real
    (v1Deploy (linuxOS vvar vdso fa) path fp lf chip agree mt Executes) id main

/-- Consumer at the real instance: under the obligation and both trusted premises, in every
execution, every kernel event of the v1 view that resumes `main` resumes it at EL0 AArch64 with
single-step clear, mappings inside the region set, and its own PAC keys (`linuxResumeInv`). -/
theorem seqViewV1_resume_linux (main : Nat)
    (sound : v1SeqViewSound real vvar vdso fa path fp lf chip agree mt Executes main)
    (single : ExecSingleThread (linuxOS vvar vdso fa)
      (v1Deploy (linuxOS vvar vdso fa) path fp lf chip agree mt Executes) main)
    (trust : Trust (linuxOS vvar vdso fa) real
      (v1Deploy (linuxOS vvar vdso fa) path fp lf chip agree mt Executes) id main)
    (x : RealRun) (hx : Executes x) :
    ∃ (k0 : LinuxK) (ys : List State) (ks : List LinuxK),
      ys.map userSide = (x.states main).map userSide ∧ ks[0]? = some k0 ∧
      ∀ i s s' k k', prevState x main ys i = some s → ys[i]? = some s' → ks[i]? = some k →
        ks[i + 1]? = some k' → ∀ kp p t,
          (linuxOS vvar vdso fa).Event p t kp main (.resume s' main k') →
          linuxResumeInv s' k' main := by
  obtain ⟨k0, ys, ks, -, hys, -, hk0, -⟩ := sound single trust x hx
  exact ⟨k0, ys, ks, hys, hk0, fun _ _ _ _ _ _ _ _ _ _ _ _ h => event_resume h⟩

end V1

end OSWitness.Standard
end
