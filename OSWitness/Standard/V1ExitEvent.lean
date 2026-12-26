/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Premise
public import OSWitness.Linux.OSDefs

/-! What `exit_group` (94) does at an `svc`, when no seccomp filter is installed and seccomp's strict mode is off: the process ends with the low byte of X0
as its status. In this model nothing else can happen, except that a kill from outside comes first (`externalKill`). -/
public section
namespace OSWitness.Standard.V1ExitEvent
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false

variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {k : LinuxK} {u : UserSide} {p t : State} {tid : Nat} {o : EventOutcome LinuxK Nat}

/-- The call itself: exactly one outcome, the exit. -/
theorem exitGroup_svc (free : k.seccompFilters = []) (loose : k.seccompStrict = false) (number : callNr u = nrExitGroup) :
    (linuxOS vvar vdso fa).SvcEvent u k tid o ↔ o = .terminal (.exited (exitStatus (callArgs u))) := by
  have allow : (linuxOS vvar vdso fa).calls.seccomp k nrExitGroup (callArgs u) = .allow := by
    show linuxSeccomp fa k _ _ = _
    unfold linuxSeccomp
    rw [free, loose]
    simp
  unfold OSContract.SvcEvent
  rw [number, allow]
  show (∃ res, exitGroupRow ⟨callArgs u, u, k, tid⟩ res ∧ (linuxOS vvar vdso fa).CallOutcome u k tid res o) ↔ _
  constructor
  · rintro ⟨res, rfl, h⟩; exact h
  · intro h; exact ⟨_, rfl, h⟩

/-- The whole event of the kernel, from the entry `t`: the exit is possible, and the only other outcome is a kill from outside. -/
theorem exitGroup_event (call : SvcEntry p t) (free : k.seccompFilters = []) (loose : k.seccompStrict = false)
    (number : callNr (userSide t) = nrExitGroup) :
    (linuxOS vvar vdso fa).Event p t k tid o ↔
      o = .terminal (.exited (exitStatus (callArgs (userSide t)))) ∨
      ∃ sig, linuxExits.externalKill k sig ∧ o = .terminal ((linuxOS vvar vdso fa).killedBy sig) := by
  unfold OSContract.Event
  rw [ite_eq_left call.1, ite_eq_left call.2, exitGroup_svc free loose number]
  exact Or.comm

end OSWitness.Standard.V1ExitEvent
end
