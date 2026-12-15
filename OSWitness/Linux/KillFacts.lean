/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Kill
/-!
# Signal sending: non-vacuity (A-F11). No `K` admits a `kill` that succeeds with a signal above 64,
nor a process-directed send that touches a thread's private pending set.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem killRow_invalid (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (bad : ¬ killSigOk (i.args 1)) (v : BitVec 64) (h : e.ret = .ok v) :
    ¬ killRow i (.done e u') := by
  intro hk
  obtain ⟨e', u'', hd, -, -, -, hm⟩ := hk
  cases hd
  rw [h] at hm
  exact bad hm.2.1

/-- Sending to the process leaves every thread's private pending set alone. -/
theorem sentProc_thread (k k' : LinuxK) (sig t : Nat) (h : SentProc k k' sig) :
    k'.sig.pending t = k.sig.pending t := by
  rcases h with rfl | rfl <;> rfl

end OSWitness.Linux
end
