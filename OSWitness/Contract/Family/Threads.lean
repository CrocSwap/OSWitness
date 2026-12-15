/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Row
public import OSWitness.Contract.Rseq
/-!
# Clause family C6. Threads. Definitions only (spine split, D1563).
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

/-! ## C6. Threads -/

/-- C6 (A-F7, D1548: disjoint-footprint peers). Linux rows: clone/clone3 (`Linux/Clone.lean`), futex
(`Linux/Calls/Futex.lean`), exit/exit_group (`Linux/Exit.lean`). -/
-- Exit-time kernel writes (ledger F8): `Linux/ExitTid.lean` `exitWords` declares clear_child_tid and the
-- robust-list head. The robust-list entry words (futex/core.c `handle_futex_death`) are undeclared: a
-- ledger REJECT, harmless under ExecSingleThread.
structure ThreadSpec (K Tid : Type) where
  threads : K → List Tid
  saved : K → Tid → Option UserRegs
  /-- The thread's pointer-authentication keys, fresh per exec (A-F3). -/
  pacKeys : K → Tid → PacKeys
  /-- `PR_{GET,SET}_TAGGED_ADDR_CTRL` state (A-F3). -/
  taggedAddrCtrl : K → Tid → BitVec 64
  /-- The registered rseq area, a named kernel-written region (A-F4, C5). -/
  rseq : K → Tid → Option RseqReg
  /-- Record thread `tid`'s user registers when it stops running (switch, park). -/
  save : K → Tid → UserRegs → K
  /-- Thread `tid` waits on a key: changes only the thread's wait state (`ParkFrame`). -/
  park : K → Tid → BitVec 64 → K
  /-- A-F7 (D1548): the thread's declared footprint (stack, TLS, private structures). Footprints of
  distinct threads are disjoint (`FootprintsDisjoint`). -/
  footprint : K → Tid → VA → Prop
  /-- A-F7 (D1548): the declared synchronization locations, outside every footprint. -/
  syncLocs : K → VA → Prop
  /-- A-F7c (D1558): ghost declare/retire. `declare k tid bs` moves `bs` from `tid`'s own
  footprint into `syncLocs`; `retire k tid bs` moves locations `tid` declared back into its
  footprint. Nothing else changes (`SyncGhostFrame`). -/
  declare : K → Tid → List Buffer → K
  retire : K → Tid → List Buffer → K
  /-- The thread that declared a synchronization location (none for launch-declared ones). -/
  declaredBy : K → VA → Option Tid
  /-- The calls that may change footprints (mmap, munmap, clone3). Synchronization locations
  change only by launch and the ghost steps.
  No other event changes them (`FootprintsByCalls`, `StepsKeepFootprints`). -/
  footprintCalls : List Nat

end OSWitness.Contract
end
