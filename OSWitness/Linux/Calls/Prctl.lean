/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Fd
public import OSWitness.Linux.Rseq
/-!
# `prctl` (arm64 nr 167) and `seccomp` (nr 277) (lane B2, D1589)

The modelled options are `PR_SET_DUMPABLE` (4), `PR_SET_NO_NEW_PRIVS` (38), `PR_SET_THP_DISABLE` (41),
`PR_SET_SPECULATION_CTRL` (53), `PR_GET_TAGGED_ADDR_CTRL` (56), and `seccomp` (strict, filter, and query ops). Each
gets a specific branch in `prctlRow` or `seccompRow`. Any other `prctl` option may change only the fields in its
change set (`PrctlOther`). **Integration rule:** a lane that adds a `LinuxK` field some other `prctl` option changes
(e.g. the tagged-address control, A-F3) must add it to `PrctlOther`; otherwise the row claims the field is kept.

`seccomp` reads the `struct sock_fprog` and its filter from user memory, so its declared reads
are the whole address space. A filter install pushes the program onto `seccompFilters`; the
call table's seccomp decision evaluates them (B6).
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrPrctl : Nat := 167
def nrSeccomp : Nat := 277

def prSetDumpable : Nat := 4
def prSetNoNewPrivs : Nat := 38
def prSetThpDisable : Nat := 41
def prGetTaggedAddrCtrl : Nat := 56
/-- `PR_SET_SPECULATION_CTRL` and its `PR_SPEC_*` values (include/uapi/linux/prctl.h:222-233). -/
def prSetSpeculationCtrl : Nat := 53
def prSpecStoreBypass : Nat := 0
def prSpecEnable : Nat := 2
def prSpecDisable : Nat := 4
def prSpecForceDisable : Nat := 8
def prSpecDisableNoexec : Nat := 16

/-- PSTATE.SSBS after a successful `PR_SET_SPECULATION_CTRL(PR_SPEC_STORE_BYPASS, ctrl)`
(arch/arm64/kernel/proton-pack.c:690-751 `ssbd_prctl_set`, then
`spectre_v4_enable_task_mitigation` :656-666): speculation enabled sets SSBS = 1; any disable
sets TIF_SSBD, so SSBS = 0. Any other `ctrl` is ERANGE (none). -/
def ssbsAfter (ctrl : Nat) : Option (BitVec 1) :=
  if ctrl = prSpecEnable then some 1#1
  else if ctrl = prSpecDisable ∨ ctrl = prSpecForceDisable ∨ ctrl = prSpecDisableNoexec then some 0#1
  else none

/-- F-B7-1 (D1654): the only `prctl` result that edits SSBS is a successful option 53 on the store bypass. When it
returns `ok 0`, its edit is `ssbsAfter ctrl` (nonzero `ok` keeps SSBS). Every error, and every other option, keeps
SSBS (the kernel returns before `__update_pstate_ssbs`). On arm64 any other `which` is ENODEV
(`arch_prctl_spec_ctrl_set`). -/
def PrctlSsbs (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) : Prop :=
  (fdArg (i.args 0) = prSetSpeculationCtrl → e.ret = .ok 0#64 →
    (i.args 1).toNat = prSpecStoreBypass ∧ (ssbsAfter (i.args 2).toNat).isSome ∧
      e.ssbs = ssbsAfter (i.args 2).toNat) ∧
  (¬ (fdArg (i.args 0) = prSetSpeculationCtrl ∧ e.ret = .ok 0#64) → e.ssbs = none)

/-- 524 is `ENOTSUPP` (option 79, include/linux/rseq.h:198, D4701). -/
def prctlErrnos : List Nat := [EPERM, EBADF, EAGAIN, ENOMEM, EACCES, EFAULT, EBUSY, ENXIO, EINVAL,
  ERANGE, EOPNOTSUPP, ENODEV, 524]

/-- The fields an unmodelled `prctl` option may change (`PR_SET_SECCOMP`, `PR_SET_MM`, `PR_SET_VMA`,
`PR_PAC_RESET_KEYS` (54) and `PR_SET_TAGGED_ADDR_CTRL` (55), ...). Output, `noNewPrivs` and every other field are
kept. `PR_SET_SPECULATION_CTRL` (53) may also rewrite PSTATE.SSBS via `PrctlSsbs` and `FramedSsbs`. -/
def PrctlOther (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) : Prop :=
  space.RegionsConfined i.k e ∧
    ∃ fds regions stored lazyFree dumpable filters strict startBrk brk pacKeys tagged,
      e.k' =
        { i.k with
          fds := fds
          regions := regions
          stored := stored
          lazyFree := lazyFree
          dumpable := dumpable
          seccompFilters := filters
          seccompStrict := strict
          startBrk := startBrk
          brk := brk
          pacKeys := pacKeys
          taggedAddrCtrl := tagged }

def prctlReads (args : Fin 6 → BitVec 64) : List Buffer := unmodelledReads args
def prctlWrites (args : Fin 6 → BitVec 64) : List Buffer := unmodelledWrites args

def prctlRow : CallRow LinuxK Nat := fun i r =>
  let opt := fdArg (i.args 0)
  let a := fun (j : Fin 6) => i.args j
  ∃ e u', r = .done e u' ∧ e.FramedSsbs i.user u' ∧ PrctlSsbs i e ∧
    match e.ret with
    | .ok v =>
        if opt = prSetDumpable then
          v = 0 ∧ (a 1 = 0 ∨ a 1 = 1) ∧ e.writes = [] ∧ e.mapEdits = [] ∧
            e.k' = { i.k with dumpable := decide (a 1 = 1) }
        else if opt = prSetNoNewPrivs then
          v = 0 ∧ a 1 = 1 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ e.writes = [] ∧ e.mapEdits = [] ∧
            e.k' = { i.k with noNewPrivs := true }
        else if opt = prSetThpDisable then
          v = 0 ∧ e.writes = [] ∧ e.mapEdits = [] ∧ e.k' = i.k
        else if opt = prGetTaggedAddrCtrl then
          e.writes = [] ∧ e.mapEdits = [] ∧ e.k' = i.k
        else PrctlOther i e
    | .err n => n ∈ prctlErrnos ∧ e.k' = i.k ∧ e.mapEdits = [] ∧
        (opt = prSetDumpable ∨ opt = prSetNoNewPrivs ∨ opt = prSetThpDisable ∨
          opt = prGetTaggedAddrCtrl → e.writes = [])

/-! ## `seccomp` -/

def seccompSetModeStrict : Nat := 0
def seccompSetModeFilter : Nat := 1
def seccompGetNotifSizes : Nat := 3
/-- `BPF_MAXINSNS`. -/
def bpfMaxInsns : Nat := 4096

/-- 524 is `ENOTSUPP`: the filter can't be compiled (kernel/bpf/core.c:2635, D4701). -/
def seccompErrnos : List Nat := [EACCES, EBUSY, EFAULT, EINVAL, EMFILE, ENFILE, ENOMEM, EOPNOTSUPP, EPERM,
  ESRCH, 524]

/-- The `struct sock_fprog` at X2 (u16 length, u64 filter pointer at +8) names `prog`, whose
instructions are the 8-byte words at the filter pointer, read from the process's content. -/
def FprogAt (i : CallInput LinuxK Nat) (prog : List Nat) : Prop :=
  let m := space.content i.k i.user
  readLE m (i.args 2) 2 = some prog.length ∧
    ∃ p, readLE m (i.args 2 + 8#64) 8 = some p ∧
      ∀ j (h : j < prog.length),
        readLE m (BitVec.ofNat 64 p + BitVec.ofNat 64 (8 * j)) 8 = some prog[j]

def seccompReads (args : Fin 6 → BitVec 64) : List Buffer := unmodelledReads args
/-- `SECCOMP_GET_NOTIF_SIZES` writes a 6-byte `struct seccomp_notif_sizes`. -/
def seccompWrites (args : Fin 6 → BitVec 64) : List Buffer :=
  if fdArg (args 0) = seccompGetNotifSizes then [⟨args 2, 6⟩] else []

/-- A filter install pushes the program read from user memory. A filter install may also replace `fds` arbitrarily
(even without `NEW_LISTENER`), or return any nonzero value leaving `K` unchanged (even without `TSYNC`). Strict mode
sets `seccompStrict`. The query operations keep `K`. -/
def seccompRow : CallRow LinuxK Nat := fun i r =>
  let op := fdArg (i.args 0)
  ∃ e u', r = .done e u' ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧
    (∀ b ∈ e.writes, b ∈ seccompWrites i.args) ∧
    match e.ret with
    | .ok v =>
        if op = seccompSetModeFilter then
          (∃ prog fds, 1 ≤ prog.length ∧ prog.length ≤ bpfMaxInsns ∧ FprogAt i prog ∧
            e.k' = { i.k with seccompFilters := prog :: i.k.seccompFilters, fds := fds }) ∨
          (v ≠ 0 ∧ e.k' = i.k)
        else if op = seccompSetModeStrict then v = 0 ∧ e.k' = { i.k with seccompStrict := true }
        else e.k' = i.k ∧ e.writes = seccompWrites i.args
    | .err n => n ∈ seccompErrnos ∧ e.k' = i.k

end OSWitness.Linux
end
