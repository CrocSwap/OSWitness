/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.RseqRow
public import OSWitness.Linux.Clone
public import OSWitness.Linux.Calls.Mmap
public import OSWitness.Linux.Calls.Munmap
public import OSWitness.Linux.Calls.Mremap
public import OSWitness.Linux.Calls.Brk
public import OSWitness.Contract.Family.Threads
/-!
# C6 for Linux: threads (A-F7, D1548, D1558)

The thread list is `LinuxK.threads` (clone with `CLONE_THREAD` adds one). A thread's saved user
registers are recorded when it stops running (`cpu_switch_to`, arch/arm64/kernel/entry.S; the
user registers stay in `pt_regs`). The pointer-authentication keys are per thread
(`thread.keys_user`, arch/arm64/include/asm/pointer_auth.h; fresh per exec,
`ptrauth_thread_init_user`; copied on clone). The tagged-address control is per thread
(`PR_SET_TAGGED_ADDR_CTRL`, arch/arm64/kernel/process.c `set_tagged_addr_ctrl`). The rseq area is
the thread's registration (`linuxRseqOf`).

Footprints and synchronization locations are ghost (A-F7): one owner map and one sync set. A
thread's footprint is what it owns minus the sync set, so footprints of distinct threads are
disjoint and the sync set lies outside every footprint by construction. `declare` adds owned
locations to the sync set; `retire` takes them out and gives them back to the thread.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

open Classical in
def linuxDeclare (k : LinuxK) (tid : Nat) (bs : List Buffer) : LinuxK :=
  { k with syncSet := fun va => k.syncSet va ∨ InBuffers bs va
           declaredBy := fun va => if InBuffers bs va then some tid else k.declaredBy va }

open Classical in
def linuxRetire (k : LinuxK) (tid : Nat) (bs : List Buffer) : LinuxK :=
  { k with syncSet := fun va => k.syncSet va ∧ ¬ InBuffers bs va
           owner := fun va => if InBuffers bs va then some tid else k.owner va
           declaredBy := fun va => if InBuffers bs va then none else k.declaredBy va }

/-- The calls that change footprints: mmap, munmap, mremap, brk give or take pages; clone and
clone3 create a thread (with its stack and TLS). -/
def linuxFootprintCalls : List Nat := [nrMmap, nrMunmap, nrMremap, nrBrk, nrClone, nrClone3]

def linuxThreads : ThreadSpec LinuxK Nat where
  threads := LinuxK.threads
  saved := LinuxK.saved
  pacKeys := LinuxK.pacKeys
  taggedAddrCtrl := LinuxK.taggedAddrCtrl
  rseq := linuxRseqOf
  save := fun k tid r => { k with saved := fun t => if t = tid then some r else k.saved t }
  park := fun k tid w => { k with waiting := fun t => if t = tid then some w else k.waiting t }
  footprint := fun k tid va => k.owner va = some tid ∧ ¬ k.syncSet va
  syncLocs := LinuxK.syncSet
  declare := linuxDeclare
  retire := linuxRetire
  declaredBy := LinuxK.declaredBy
  footprintCalls := linuxFootprintCalls

end OSWitness.Linux
end
