/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Kill
/-!
# Signal sending: non-vacuity (A-F11). No `K` admits a `kill` that succeeds with a signal above 64,
nor a process-directed send that adds to a thread's private pending set.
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

/-- `SentProc` leaves every thread's private pending set alone. -/
theorem sentProc_thread (k k' : LinuxK) (sig t : Nat) (h : SentProc k k' sig) :
    k'.sig.pending t = k.sig.pending t := by
  rcases h with rfl | rfl <;> rfl

/-- Fixed test. `kill` with SIGCONT may take a pending SIGTSTP away and leave SIGCONT pending (measured on GB10). -/
theorem kill_cont_takes_tstp (k : LinuxK) (h : k.sig.sharedPending = sigBit 20) :
    ∃ k', KillSentProc k k' 18 ∧ k'.sig.sharedPending = sigBit 18 := by
  refine ⟨_, .inr (.inr rfl), ?_⟩
  simp only [clearOpposite, withSig, h]
  decide

/-- Fixed test. `kill` of the process adds nothing to a thread's private pending set. -/
theorem killSentProc_thread (k k' : LinuxK) (sig t : Nat) (h : KillSentProc k k' sig) :
    k'.sig.pending t = k.sig.pending t ∨ k'.sig.pending t = k.sig.pending t &&& ~~~sigClears sig :=
  h.imp (sentProc_thread k k' sig t) (sentProc_thread _ k' sig t)

/-- Fixed test. A signal that is neither SIGCONT nor a stop signal takes nothing away. -/
theorem killSentProc_other (k k' : LinuxK) (sig : Nat) (h : sigClears sig = 0#64) :
    KillSentProc k k' sig ↔ SentProc k k' sig := by
  have keep (x : BitVec 64) : x &&& ~~~0#64 = x := by
    rw [show ~~~0#64 = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
  have same : clearOpposite k sig = k := by simp only [clearOpposite, withSig, h, keep]
  simp [KillSentProc, same]

end OSWitness.Linux
end
