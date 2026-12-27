/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Spec
/-!
# Family fields the spine uses (boss D1563 field caveat)

Each `example` type-ascribes one family field, constructor or helper that a spine file uses. This
file is hash-locked with the spine. Renaming or retyping one of these breaks the build; adding new
fields or helpers to a family does not.
-/
@[expose] public section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

variable {K Tid : Type}

/-! ## C1 Space -/
example : AddrSpaceSpec K → K → VA → Option Region := fun S => S.region
example : AddrSpaceSpec K → K → VA → Prop := fun S => S.execAllowed
example : AddrSpaceSpec K → K → VA → Option (BitVec 8) := fun S => S.stored
example : AddrSpaceSpec K → K → VA → Prop := fun S => S.lazyFree
example : AddrSpaceSpec K → K → (VA → Option (BitVec 8)) → (VA → Prop) → K := fun S => S.setResidency
example : AddrSpaceSpec K → K → UserSide → VA → Option (BitVec 8) := fun S => S.content
example : AddrSpaceSpec K → K → CallEffect K → Prop := fun S => S.RegionsConfined
example : (VA → Option Region) → State → Prop := MapWithin
example : Region → Perms := fun r => r.perms
example : Region → Backing := fun r => r.backing

/-! ## C3 Faults -/
example : FaultSpec K Tid → Entry → K → Tid → FaultClass → Prop := fun S => S.classify
example : FaultSpec K Tid → Entry → K → BitVec 64 → Prop := fun S => S.emulatedValue
example : FaultSpec K Tid → Entry → K → Tid → K → Prop := fun S => S.resolve
example : FaultSpec K Tid → UserSide → K → Tid → UserSide → K → Prop := fun S => S.silent
example : List FaultClass := [.resolved, .emulated, .unresolved ⟨0⟩, .silent]

/-! ## C4 Signals -/
example : SignalSpec K Tid → K → Signal → Disposition := fun S => S.action
example : SignalSpec K Tid → K → Tid → Signal → Prop := fun S => S.pending
example : SignalSpec K Tid → K → Tid → Signal → Prop := fun S => S.blocked
example : SignalSpec K Tid → Signal → DefaultAction := fun S => S.defaultAction
example : SignalSpec K Tid → UserSide → K → Tid → Signal → UserSide → K → Prop := fun S => S.deliver
example : SignalSpec K Tid → UserSide → K → Tid → Signal → Prop := fun S => S.frameFails
example : SignalSpec K Tid → Signal := fun S => S.frameFailSig
example : SignalSpec K Tid → K → Tid → Signal → K → Prop := fun S => S.dequeue
example : SignalSpec K Tid → UserSide → K → Tid → Signal → UserSide → Prop := fun S => S.frameFailWrites
example : SignalSpec K Tid → RestartKind → Option Disposition → UserSide → UserSide :=
  fun S => S.restart
example : SignalSpec K Tid → K → K → Prop := fun S => S.arrive
example : Disposition → BitVec 64 := fun d => d.handler
example : List DefaultAction := [.terminate, .core]

/-! ## C5 Provided -/
example : ProvidedCode K → K → List Buffer := fun S => S.kernelRegions
example : ProvidedCode K → K → UserSide → UserSide → Prop := fun S => S.timeOK

/-! ## C6 Threads -/
example : ThreadSpec K Tid → K → List Tid := fun S => S.threads
example : ThreadSpec K Tid → K → Tid → Option UserRegs := fun S => S.saved
example : ThreadSpec K Tid → K → Tid → UserRegs → K := fun S => S.save
example : ThreadSpec K Tid → K → Tid → BitVec 64 → K := fun S => S.park
example : ThreadSpec K Tid → K → Tid → PacKeys := fun S => S.pacKeys
example : ThreadSpec K Tid → K → Tid → BitVec 64 := fun S => S.taggedAddrCtrl
example : ThreadSpec K Tid → K → Tid → Option RseqReg := fun S => S.rseq
example : ThreadSpec K Tid → K → Tid → VA → Prop := fun S => S.footprint
example : ThreadSpec K Tid → K → VA → Prop := fun S => S.syncLocs
example : ThreadSpec K Tid → List Nat := fun S => S.footprintCalls
example : ThreadSpec K Tid → K → Tid → List Buffer → K := fun S => S.declare
example : ThreadSpec K Tid → K → Tid → List Buffer → K := fun S => S.retire
example : ThreadSpec K Tid → K → VA → Option Tid := fun S => S.declaredBy

/-! ## C7 Launch -/
example : LaunchSpec K Tid → State → K → Tid → Prop := fun S => S.init

/-! ## C8 Exits -/
example : ExitSpec K → K → List (BitVec 8) := fun S => S.stdout
example : ExitSpec K → K → List (BitVec 8) := fun S => S.stderr
example : ExitSpec K → List Nat := fun S => S.outputCalls
example : ExitSpec K → K → Signal → Prop := fun S => S.externalKill

end OSWitness.Contract
end
