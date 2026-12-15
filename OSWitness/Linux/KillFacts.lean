/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Kill
/-!
# Signal sending: non-vacuity (A-F11). No `K` admits a `kill` that succeeds with a signal above 64,
nor one that makes a signal other than the one sent pending.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem killRow_invalid (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (bad : ¬ validSig (i.args 1)) (v : BitVec 64) (h : e.ret = .ok v) :
    ¬ killRow i (.done e u') := by
  intro hk
  obtain ⟨e', u'', hd, -, -, -, hm⟩ := hk
  cases hd
  rw [h] at hm
  exact bad hm.2.1

theorem sentProc_only (k k' : LinuxK) (sig s : Nat) (h : SentProc k k' sig)
    (new : k'.sigPendingProc s) (old : ¬ k.sigPendingProc s) : s = sig := by
  obtain ⟨pp, rfl, hpp, -⟩ := h
  exact (hpp s new).resolve_left old

end OSWitness.Linux
end
