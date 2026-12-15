/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Row
/-!
# Clause family C4. Signals. Definitions only (spine split, D1563).
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

/-! ## C4. Signals -/

structure Disposition where
  handler : BitVec 64
  flags : BitVec 64
  mask : BitVec 64
  restorer : BitVec 64

inductive DefaultAction where
  | terminate
  | core
  | ignore
  | stop
  | cont

/-- Phase A placeholder: `deliver` and `sigreturn` are free relations. TODO(C4, A-F4/A-F9): the
rt_sigframe layout, the forced-fault rule, the vDSO restorer, the mask and the rseq abort on
delivery. -/
-- TODO(ledger F5, C4 Phase B): on GB10 every rt_sigframe carries a 16-byte sve_context header.
structure SignalSpec (K Tid : Type) where
  action : K → Signal → Disposition
  blocked : K → Tid → Signal → Prop
  pending : K → Tid → Signal → Prop
  altStack : K → Tid → Option Buffer
  defaultAction : Signal → DefaultAction
  /-- Delivery at a return to user: the frame written and the handler entry. -/
  deliver : UserSide → K → Tid → Signal → UserSide → K → Prop
  /-- `rt_sigreturn`: restore from the frame, with the kernel's checks. -/
  sigreturn : UserSide → K → Tid → UserSide → K → Prop
  /-- Doug D1596: the handler frame for `sig` cannot be written at `u` (Linux: `setup_rt_frame`
  fails, so `signal_setup_done` calls `force_sigsegv`, kernel/signal.c). F11: for `frameFailSig`
  itself the event ends in a kill by it; for another signal, `frameFailSig` is forced instead. -/
  frameFails : UserSide → K → Tid → Signal → Prop
  /-- The signal of a failed frame setup (Linux: SIGSEGV). -/
  frameFailSig : Signal
  /-- F11: `sig` is taken off `tid`'s pending sets with nothing else changed, as when its frame setup
  fails before `frameFailSig` is forced (Linux: `get_signal` dequeued it; `signal_setup_done` with
  `failed` neither runs `signal_delivered` nor re-queues it). -/
  dequeue : K → Tid → Signal → K → Prop

end OSWitness.Contract
end
