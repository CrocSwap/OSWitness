/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Mprotect
public import OSWitness.Contract.Effects
/-!
# `mprotect`: non-vacuity (A-F11). No `K` admits a successful mprotect over a range holding an
unrecorded page (the kernel returns ENOMEM).
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem mprotectRow_recorded (i : CallInput LinuxK Nat) (e : CallEffect LinuxK)
    (u' : UserSide) (v : BitVec 64) (h : e.ret = .ok v) (va : VA)
    (hit : (⟨i.args 0, pageRound (i.args 1).toNat⟩ : Buffer).Contains va)
    (hole : i.k.regions va = none) :
    ¬ mprotectRow i (.done e u') := by
  intro hm
  obtain ⟨e', u'', hr, -, -, -, rg, -, -, -, hc⟩ := hm
  cases hr
  rw [h] at hc
  obtain ⟨r, hr, -⟩ := hc.2.2.2 va (Buffer.containsT_of_contains hit)
  rw [hole] at hr
  cases hr

/-- sve-c (B3 vvar): no successful mprotect adds PROT_WRITE over a `[vvar]` page (EACCES). -/
theorem mprotectRow_vvar_write (i : CallInput LinuxK Nat) (e : CallEffect LinuxK)
    (u' : UserSide) (v : BitVec 64) (h : e.ret = .ok v) (hw : (i.args 2).getLsbD 1 = true) (va : VA)
    (hit : (⟨i.args 0, pageRound (i.args 1).toNat⟩ : Buffer).Contains va) (r : Region)
    (hr : i.k.regions va = some r) (hv : r.backing = .vvar) :
    ¬ mprotectRow i (.done e u') := by
  intro hm
  obtain ⟨e', u'', hd, -, -, -, rg, -, -, -, hc⟩ := hm
  cases hd
  rw [h] at hc
  obtain ⟨r', hr', -, hmay⟩ := hc.2.2.2 va (Buffer.containsT_of_contains hit)
  rw [hr] at hr'
  cases hr'
  exact (hmay (Or.inl hw)).1 hv

end OSWitness.Linux
end
