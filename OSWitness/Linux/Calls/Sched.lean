/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Fd
/-!
# Scheduler calls (lane B2, D1589)

`sched_setscheduler` (119), `sched_getscheduler` (120), `sched_getparam` (121),
`sched_setaffinity` (122), `sched_getaffinity` (123), `sched_yield` (124),
`sched_get_priority_max` (125), `sched_get_priority_min` (126).

Scheduling policy, priority and affinity are not modelled, so every row keeps `K`. A placement change is invisible
to the user views, and grounding row Schedule covers physical placement separately. `sched_getaffinity` returns
`n ≤ cpusetsize` and declares writes within the full `cpusetsize` buffer (`outRead`).

Not covered: a system with SELinux. It can forbid the calls about scheduling with `EACCES`
(security/selinux/hooks.c:4560-4570). GB10 has none (/sys/kernel/security/lsm, D4701).
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrSchedSetscheduler : Nat := 119
def nrSchedGetscheduler : Nat := 120
def nrSchedGetparam : Nat := 121
def nrSchedSetaffinity : Nat := 122
def nrSchedGetaffinity : Nat := 123
def nrSchedYield : Nat := 124
def nrSchedGetPriorityMax : Nat := 125
def nrSchedGetPriorityMin : Nat := 126

/-- `struct sched_param`. -/
def schedParamSize : Nat := 4

def schedSetschedulerReads (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 2, schedParamSize⟩]
def schedSetschedulerRow : CallRow LinuxK Nat := keepRow (fun _ => []) (fun _ v => v = 0)
  [EACCES, EBUSY, EINVAL, EPERM, ESRCH, EFAULT]

def schedGetschedulerRow : CallRow LinuxK Nat := keepRow (fun _ => []) (fun _ _ => True)
  [EINVAL, EPERM, ESRCH]

def schedGetparamWrites (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 1, schedParamSize⟩]
def schedGetparamRow : CallRow LinuxK Nat := keepRow schedGetparamWrites (fun _ v => v = 0)
  [EINVAL, ESRCH, EFAULT]

def schedSetaffinityReads (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 2, (args 1).toNat⟩]
def schedSetaffinityRow : CallRow LinuxK Nat := keepRow (fun _ => []) (fun _ v => v = 0)
  [EBUSY, EFAULT, EINVAL, EPERM, ESRCH, ENOMEM]

def schedGetaffinityWrites (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 2, (args 1).toNat⟩]
def schedGetaffinityRow : CallRow LinuxK Nat := fun i r =>
  outRead 2 1 [EFAULT, EINVAL, ESRCH, EPERM, ENOMEM] i r

def schedYieldRow : CallRow LinuxK Nat := identity fun _ _ => 0

def schedGetPriorityMaxRow : CallRow LinuxK Nat := keepRow (fun _ => []) (fun _ _ => True) [EINVAL]
def schedGetPriorityMinRow : CallRow LinuxK Nat := keepRow (fun _ => []) (fun _ _ => True) [EINVAL]

end OSWitness.Linux
end
