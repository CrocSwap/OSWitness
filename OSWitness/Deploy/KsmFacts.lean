/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Ksm

public section
namespace OSWitness.Deploy
set_option autoImplicit false

theorem Ksm.endpoints {Page : Type} {h : HostInterval (Ksm Page)}
    (ok : h.Throughout Ksm.Safe) :
    (h.launch.run, h.launch.pagesShared, h.launch.pagesSharing) = (0, 0, 0) ∧
    (h.finish.run, h.finish.pagesShared, h.finish.pagesSharing) = (0, 0, 0) := by
  simp only [ok.1.1, ok.1.2.1, ok.1.2.2.1, ok.2.2.1, ok.2.2.2.1,
    ok.2.2.2.2.1, and_self]

theorem ksmSat (page : Nat) :
    let p : Ksm Nat := ⟨0, 0, 0, [page], []⟩
    (HostInterval.mk p [p] p).Throughout Ksm.Safe := by
  simp [HostInterval.Throughout, Ksm.Safe]

theorem ksmFal (page : Nat) :
    let p : Ksm Nat := ⟨0, 0, 0, [page], []⟩
    ¬ (HostInterval.mk p [⟨1, 1, 1, [page], [page]⟩] p).Throughout Ksm.Safe := by
  simp [HostInterval.Throughout, Ksm.Safe]

/-- Raw evidence with a reported merge cannot be accepted solely on
zero counters. No claim that Linux produces this inconsistent record. -/
theorem ksm_merge (page : Nat) :
    ¬ Ksm.Safe (⟨0, 0, 0, [page], [page]⟩ : Ksm Nat) := by
  simp [Ksm.Safe]

end OSWitness.Deploy
end
