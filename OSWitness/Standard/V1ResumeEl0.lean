/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.OS
public import OSWitness.Standard.V1CallLinuxA
/-!
# A Linux resume targets an EL0 state (card resume step, l6-prove option (b), boss 18:27Z)

A `linuxOS` kernel event that resumes a thread resumes it at a `ResumeBase` state (EL0, AArch64, no
single step): from the resume invariant (`event_resume`) and `linuxOS_resumeShape`. A new non-frozen
file so that the card cites these two theorems by per-definition rows.
-/
@[expose] public section
namespace OSWitness.Standard.V1ResumeEl0
open OSWitness.Machine OSWitness.Contract OSWitness.Linux
set_option autoImplicit false

theorem linuxOS_resume_base {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction} {p t s' : IsaWitness.Std.State}
    {k k' : LinuxK} {tid tid' : Nat}
    (h : (linuxOS vvar vdso fa).Event p t k tid (.resume s' tid' k')) : ResumeBase s' :=
  (linuxOS_resumeShape vvar vdso fa s' k' tid' (event_resume h)).1

theorem linuxOS_resume_el0 {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction} {p t s' : IsaWitness.Std.State}
    {k k' : LinuxK} {tid tid' : Nat}
    (h : (linuxOS vvar vdso fa).Event p t k tid (.resume s' tid' k')) : s'.regs.PSTATE.EL = 0#2 :=
  (linuxOS_resume_base h).1

end OSWitness.Standard.V1ResumeEl0
end
