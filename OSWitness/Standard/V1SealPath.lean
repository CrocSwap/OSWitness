/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.State
public import OSWitness.Machine.MultiCore

/-! Paths of any step relation over the kernel record and the machine state, and the source of an action.
Both name no system call, so this file imports none: a file about plain instructions can use them and is not
built again when a rule of a call changes. -/
@[expose] public noncomputable section
namespace OSWitness.Standard.V1ProcessFrame
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Source of an action. An entry retains the actual intermediate machine
state, and a wake retains the selected saved and replacement register sets. -/
inductive Source where
  | user
  | entry (t : State)
  | wake (saved restored : UserRegs)
  | environment
  | repark

end OSWitness.Standard.V1ProcessFrame

namespace OSWitness.Standard.SealStep
open OSWitness.Machine OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Finite paths over any step relation `R`, from `(k, s)` to `(kf, sf)`, with raw actions,
the records before each action and at the end, and the labels. -/
inductive PathOf {L : Type} (R : LinuxK → RunStep → L → LinuxK → Prop) :
    LinuxK → State → List RunStep → List LinuxK → List L → LinuxK → State → Prop
  | nil (k : LinuxK) (s : State) : PathOf R k s [] [k] [] k s
  | cons {k k' kf : LinuxK} {s sf : State} {st : RunStep} {o : L}
      {rest : List RunStep} {ks : List LinuxK} {os : List L} :
      st.pre = s → R k st o k' → PathOf R k' st.post rest ks os kf sf →
      PathOf R k s (st :: rest) (k :: ks) (o :: os) kf sf

end OSWitness.Standard.SealStep
end
