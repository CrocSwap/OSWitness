/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Wait
/-!
# Waits: non-vacuity (A-F11). With no child, no `K` admits a `wait4` that succeeds or waits.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem waitShape_noChild_ok (i : CallInput LinuxK Nat) (outs errOuts : List Buffer) (e : CallEffect LinuxK)
    (u' : UserSide) (v : BitVec 64) (none : i.k.children = []) (h : e.ret = .ok v) :
    ¬ WaitShape i outs errOuts (.done e u') := by
  rintro (⟨ne, -⟩ | ⟨e', u'', hd, -, -, -, ch, -, -, hm⟩)
  · exact ne none
  · cases hd
    rw [h] at hm
    exact hm.1 none

theorem waitShape_noChild_block (i : CallInput LinuxK Nat) (outs errOuts : List Buffer)
    (key : BitVec 64) (none : i.k.children = []) : ¬ WaitShape i outs errOuts (.block key) := by
  rintro (⟨ne, -⟩ | ⟨e', u'', hd, -⟩)
  · exact ne none
  · cases hd

theorem wait4Row_noChild (i : CallInput LinuxK Nat) (none : i.k.children = []) (key : BitVec 64) :
    ¬ wait4Row i (.block key) := waitShape_noChild_block i _ _ key none

end OSWitness.Linux
end
