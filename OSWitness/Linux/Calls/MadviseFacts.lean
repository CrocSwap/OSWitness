/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Madvise
public import OSWitness.Contract.Effects
/-!
# `madvise`: non-vacuity (A-F11). No `K` admits a successful `MADV_DONTNEED` after which a
private anonymous page of the range reads as a nonzero byte, nor a successful madvise over an
unrecorded page.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem madviseRow_dontneed_zero (i : CallInput LinuxK Nat) (e : CallEffect LinuxK)
    (u' : UserSide) (v : BitVec 64) (h : e.ret = .ok v)
    (adv : ((i.args 2).setWidth 32).toNat = madvDontneed) (va : VA)
    (hit : (⟨i.args 0, pageRound (i.args 1).toNat⟩ : Buffer).Contains va)
    (r : Region) (hr : i.k.regions va = some r) (anon : r.backing = .anon)
    (b : BitVec 8) (nz : b ≠ 0#8) (reads : space.content e.k' u' va = some b) :
    ¬ madviseRow i (.done e u') := by
  intro hm
  rcases hm with ⟨e', u'', hd, -, -, -, st, lz, -, -, -, hc⟩ | ⟨-, _, hd⟩
  · cases hd
    rw [h] at hc
    have eff := (hc.2.2 va (Buffer.containsT_of_contains hit)).2
    unfold adviceEffect at eff
    rw [if_pos adv] at eff
    rw [eff.1 r hr anon] at reads
    exact nz (Option.some.inj reads).symm
  · cases hd

theorem madviseRow_recorded (i : CallInput LinuxK Nat) (e : CallEffect LinuxK)
    (u' : UserSide) (v : BitVec 64) (h : e.ret = .ok v) (va : VA)
    (hit : (⟨i.args 0, pageRound (i.args 1).toNat⟩ : Buffer).Contains va)
    (hole : i.k.regions va = none) :
    ¬ madviseRow i (.done e u') := by
  intro hm
  rcases hm with ⟨e', u'', hd, -, -, -, st, lz, -, -, -, hc⟩ | ⟨-, _, hd⟩
  · cases hd
    rw [h] at hc
    exact (hc.2.2 va (Buffer.containsT_of_contains hit)).1 hole
  · cases hd

end OSWitness.Linux
end
