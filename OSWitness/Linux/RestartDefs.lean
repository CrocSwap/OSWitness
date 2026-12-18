/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Signals

@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrRestartSyscall : Nat := 128

/-- PC back on the `SVC` (X0 = `orig_x0` is the first argument, already in `u`). -/
def svcRewound (u : UserSide) : UserSide := { u with regs := { u.regs with pc := u.regs.pc - 4#64 } }

/-- The call returns `-EINTR` (PC already after the `SVC`). -/
def eintrUser (u : UserSide) : UserSide :=
  { u with regs := { u.regs with gpr := fun j => if j.val = 0 then -(BitVec.ofNat 64 EINTR) else u.regs.gpr j } }

def restartUser (kind : RestartKind) (handler : Option Disposition) (u : UserSide) : UserSide :=
  match handler, kind with
  | none, .restartBlock =>
      let r := svcRewound u
      { r with regs := { r.regs with gpr := fun j => if j.val = 8 then BitVec.ofNat 64 nrRestartSyscall else r.regs.gpr j } }
  | none, _ => svcRewound u
  | some _, .restartNoHand => eintrUser u
  | some _, .restartBlock => eintrUser u
  | some d, .restartSys => if hasRestart d then svcRewound u else eintrUser u
  | some _, .restartNoIntr => svcRewound u
where
  hasRestart (d : Disposition) : Bool := d.flags &&& 0x10000000#64 != 0#64

end OSWitness.Linux
end
