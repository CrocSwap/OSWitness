/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Mremap
public import OSWitness.Contract.Effects
/-!
# `mremap`: non-vacuity (A-F11). No `K` admits a successful mremap whose moved page reads a byte
other than the one the old page held.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem mremapRow_moves (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (a : BitVec 64) (h : e.ret = .ok a) (j : Nat)
    (jo : j < pageRound (i.args 1).toNat) (jn : j < pageRound (i.args 2).toNat)
    (differs : space.content e.k' u' (a + BitVec.ofNat 64 j) ≠
      space.content i.k i.user (i.args 0 + BitVec.ofNat 64 j)) :
    ¬ mremapRow i (.done e u') := by
  intro hm
  obtain ⟨e', u'', hr, -, -, hc⟩ := hm
  cases hr
  rw [h] at hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, rg, st, -, -, mv, -⟩ := hc
  exact differs (mv j jo jn _ rfl).2

/-- sve-c (B3 vvar): no successful mremap grows a `[vvar]` mapping (EFAULT, mm/mremap.c:1740). -/
theorem mremapRow_vvar_grow (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (a : BitVec 64) (h : e.ret = .ok a)
    (grow : pageRound (i.args 1).toNat < pageRound (i.args 2).toNat) (va : VA)
    (hit : (⟨i.args 0, pageRound (i.args 1).toNat⟩ : Buffer).Contains va) (r : Region)
    (hr : i.k.regions va = some r) (hv : r.backing = .vvar) :
    ¬ mremapRow i (.done e u') := by
  intro hm
  obtain ⟨e', u'', hd, -, -, hc⟩ := hm
  cases hd
  rw [h] at hc
  obtain ⟨-, -, -, -, -, -, -, hx, -⟩ := hc
  exact (hx (Or.inl grow) va r (Buffer.containsT_of_contains hit) hr).2.1 hv

/-- Without `MREMAP_MAYMOVE` the call returns the old address without its top byte: the same byte of
memory, and for an address without a tag the same address (mm/mremap.c:1984). -/
theorem mremapRow_inPlace (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (a : BitVec 64) (h : e.ret = .ok a) (stay : (i.args 3).getLsbD 0 = false)
    (hm : mremapRow i (.done e u')) :
    TagAlias a (i.args 0) ∧ ((i.args 0).toNat < 2 ^ 56 → a = i.args 0) := by
  obtain ⟨e', u'', hr, -, -, hc⟩ := hm
  cases hr
  rw [h] at hc
  obtain ⟨-, -, -, hs, -⟩ := hc
  have hs := hs stay
  refine ⟨?_, fun lt => BitVec.eq_of_toNat_eq ?_⟩
  · unfold TagAlias; omega
  · omega

end OSWitness.Linux
end
