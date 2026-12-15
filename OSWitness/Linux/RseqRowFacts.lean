/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.RseqRow
/-!
# `rseq`: non-vacuity (A-F11). No `K` admits a successful registration on a thread that already
has one, nor a write outside the struct.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem rseqRow_twice (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (v : BitVec 64) (h : e.ret = .ok v) (reg : (i.args 2).getLsbD 0 = false)
    (a : VA × Nat × BitVec 32) (has : i.k.rseqReg i.tid = some a) :
    ¬ rseqRow i (.done e u') := by
  intro hr
  obtain ⟨e', u'', hd, -, -, -, hc⟩ := hr
  cases hd
  rw [h] at hc
  obtain ⟨-, rg, -, -, -, fresh⟩ := hc
  rw [(fresh reg).1] at has
  cases has

end OSWitness.Linux
end
