/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Fd
public import OSWitness.Linux.Rseq
/-!
# `prctl` (arm64 nr 167) and `seccomp` (nr 277) (lane B2, D1589)

The census options are `PR_SET_DUMPABLE` (4), `PR_SET_NO_NEW_PRIVS` (38), `PR_SET_THP_DISABLE` (41)
and `PR_GET_TAGGED_ADDR_CTRL` (56), plus `seccomp(SECCOMP_SET_MODE_FILTER, TSYNC, fprog)` (the
signer's seal). Each gets an exact row. Any other `prctl` option may change only the fields in its
change set (`PrctlOther`). **Integration rule:** a lane that adds a `LinuxK` field some other
`prctl` option changes (e.g. the tagged-address control, A-F3) must add it to `PrctlOther`;
otherwise the row claims the field is kept.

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

def prctlErrnos : List Nat := [EPERM, EBADF, EAGAIN, ENOMEM, EACCES, EFAULT, EBUSY, ENXIO, EINVAL,
  ERANGE, EOPNOTSUPP]

/-- The fields an unmodelled `prctl` option may change (`PR_SET_SECCOMP`, `PR_SET_MM`,
`PR_SET_VMA`, `PR_PAC_RESET_KEYS` (54) and `PR_SET_TAGGED_ADDR_CTRL` (55), ...). Output,
`noNewPrivs` and every other field are kept. Not expressible here: `PR_SET_SPECULATION_CTRL` (53)
rewrites the caller's PSTATE.SSBS, a register the frame keeps (F-B7-1, outside v1 by DESIGN §7). -/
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
  ∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧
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

def seccompErrnos : List Nat := [EACCES, EBUSY, EFAULT, EINVAL, ENOMEM, EOPNOTSUPP, EPERM, ESRCH]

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

/-- A filter install pushes the program read from user memory. `NEW_LISTENER` may also install a
descriptor, and a `TSYNC` failure returns the id of the thread that could not sync, leaving `K`
unchanged. Strict mode sets `seccompStrict`. The query operations keep `K`. -/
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
