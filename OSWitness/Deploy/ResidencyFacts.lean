/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Residency
public import OSWitness.Deploy.Compaction
public import OSWitness.Deploy.Numa
public import OSWitness.Deploy.Ksm
public import OSWitness.Deploy.Hotplug

@[expose] public section
namespace OSWitness.Deploy
set_option autoImplicit false

/-- Project only the data available to the four endpoint readers. The caller
is responsible for using histories for the same layer and execution. -/
def ResidencySettings.ofIntervals {Page : Type}
    (c : HostInterval (Compaction Page)) (n : HostInterval (Numa Page))
    (k : HostInterval (Ksm Page)) (h : HostInterval (Hotplug Page)) : ResidencySettings where
  compaction := .sampled c.launch.compactUnevictableAllowed c.finish.compactUnevictableAllowed
  numa := .sampled ⟨n.launch.balancing, n.launch.nodes⟩ ⟨n.finish.balancing, n.finish.nodes⟩
  ksm := .sampled ⟨k.launch.run, k.launch.pagesShared, k.launch.pagesSharing⟩
    ⟨k.finish.run, k.finish.pagesShared, k.finish.pagesSharing⟩
  hotplug := .sampled h.launch.census h.finish.census

/-- The direction matters. Endpoint observations cannot establish protection
of live pages or exclude transient changes in the interior. -/
theorem ResidencySettings.of_safe {Page : Type}
    {c : HostInterval (Compaction Page)} {n : HostInterval (Numa Page)}
    {k : HostInterval (Ksm Page)} {h : HostInterval (Hotplug Page)}
    (hc : c.Throughout Compaction.Safe) (hn : n.Throughout Numa.Safe)
    (hk : k.Throughout Ksm.Safe) (hh : Hotplug.Safe h) :
    let s := ResidencySettings.ofIntervals c n k h
    s.CompactOK ∧ s.NumaOK ∧ s.KsmOK ∧ s.HotplugOK := by
  refine ⟨?_, ?_, ?_, hh.1⟩
  · simp only [CompactOK, ofIntervals, hc.1.1, hc.2.2.1]
  · simp only [NumaOK, ofIntervals, hn.1.1, hn.1.2.1, hn.2.2.1, hn.2.2.2.1]
  · simp only [KsmOK, ofIntervals, hk.1.1, hk.1.2.1, hk.1.2.2.1,
      hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1]

/-- A clean guest report cannot supply any missing host check. -/
theorem ResidencyPolicy.guest_needs_host {g h : ResidencySettings}
    {hostRule guestRule : ResidencySettings → Prop}
    (ok : (ResidencyPolicy.guest g h).Check hostRule guestRule) : hostRule h :=
  ok.2

end OSWitness.Deploy
end
