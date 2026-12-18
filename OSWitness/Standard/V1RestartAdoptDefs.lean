/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Event
public import OSWitness.Linux.SigReturn
public import OSWitness.Linux.OSDefs

@[expose] public section
namespace OSWitness.Standard.RestartAdopt
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Linux
set_option autoImplicit false

variable (O : OSContract)

/-- The pre-D2269 `.restart` arm of `CallOutcome`. -/
def RestartArmPre (u : UserSide) (k : O.K) (tid : O.Tid) (ws : List Buffer) (u' : UserSide)
    (o : EventOutcome O.K O.Tid) : Prop :=
  u'.regs = u.regs ∧ MemConfinedRes ws u.mem u'.mem ∧ MapConfinedRes [] u.map u'.map ∧
    (∀ va, ¬ InBuffersT ws va → O.space.content k u' va = O.space.content k u va) ∧
    (O.ReturnToUser (rewound u') k tid o ∨
      O.ReturnToUser { u' with regs := (Ret.err O.calls.eintr).regs u'.regs } k tid o)

/-- The pre-D2269 arm's two continuations. -/
def InSpine (u' v : UserSide) : Prop :=
  v = rewound u' ∨ v = { u' with regs := (Ret.err O.calls.eintr).regs u'.regs }

/-- `restart_syscall` (arch/arm64/kernel/signal.c:1654-1656 `regs[0] = orig_x0`,
`pc = restart_addr`; :1688-1690 `setup_restart_syscall` with no handler delivered; :1582
`regs[8] = __NR_restart_syscall`; include/uapi/asm-generic/unistd.h:358 `__NR_restart_syscall 128`):
the call rewound, with X8 := 128. -/
def restartSyscall (u' : UserSide) : UserSide :=
  { u' with regs := { (rewound u').regs with
      gpr := fun j => if j.val = 8 then 128#64 else u'.regs.gpr j } }

/-- The adopted arm's continuations for Linux: the old two, or `restart_syscall`. -/
def InSpineD2269 (u' v : UserSide) : Prop := InSpine O u' v ∨ v = restartSyscall u'

end OSWitness.Standard.RestartAdopt
end
