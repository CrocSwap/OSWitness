/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Premise
/-!
# Statements the Standard layer proves in Phase B (DESIGN §13 A-F7b item 7). Statements only.

`PerThreadViewSound`: under the DRF-SC premise for a real run, and the threads' guarantees, each
thread's state sequence is its own view. Each step is either one EL0 Sail cycle followed by peer
writes and named environment effects (`PeerWrite`, `envEffects`), or one of its own kernel events.
This is what makes the per-thread contract reasoning sound.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false

variable (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
  (tidOf : Nat → O.Tid)

/-- Peer writes and named environment effects, any number of them (thread `tid`'s rely). -/
inductive RelyStar (tid : O.Tid) : O.K → UserSide → O.K → UserSide → Prop
  | refl {k u} : RelyStar tid k u k u
  | peer {k u u' k'' u''} : O.PeerWrite k tid u u' → RelyStar tid k u' k'' u'' →
      RelyStar tid k u k'' u''
  | env {k u k' u' k'' u''} : D.envEffects k tid u k' u' → RelyStar tid k' u' k'' u'' →
      RelyStar tid k u k'' u''

/-- Thread `n`'s view of `x`: along a kernel-state sequence, each of its consecutive states is a
cycle plus rely, or one of its kernel events. -/
def ThreadView (x : RealRun) (n : Nat) : Prop :=
  ∃ ks : List O.K, ks.length = (x.states n).length ∧
    ∀ i s s' k k', (x.states n)[i]? = some s → (x.states n)[i + 1]? = some s' →
      ks[i]? = some k → ks[i + 1]? = some k' →
      (∃ s'', SailCycleV42 real s s'' ∧ RelyStar O D (tidOf n) k (userSide s'') k' (userSide s')) ∨
      (∃ t, EntryStep real s t ∧ O.Event s t k (tidOf n) (.resume s' (tidOf n) k'))

/-- Phase B obligation. -/
-- TODO(V5'-witness, Phase B, Standard lane; boss 17:51): a TWO-thread non-vacuity witness for
-- `RunGuarantees` (disjoint per-thread footprints, stack-only writes) is an explicit obligation,
-- required before any proof of `PerThreadViewSound` is accepted. `Deploy.runGuarantees_of_owner` is
-- the one-thread case only.
def PerThreadViewSound (main : Nat) : Prop :=
  ∀ x : RealRun, DrfScAArch64 O real D tidOf main x →
    RunGuarantees O real D tidOf main x →
    ∀ n, ThreadView O real D tidOf x n

end OSWitness.Standard
end
