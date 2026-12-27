/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.EffectsDefs
/-!
# Call rows, the call table and row templates (DESIGN §5 C2). Definitions only.

A row relates the call's inputs (X0-X5, the user side, `K`, the thread) to its result. Numbering
and per-call rows live in the OS instance.
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
set_option autoImplicit false

structure CallInput (K Tid : Type) where
  args : Fin 6 → BitVec 64
  user : UserSide
  k : K
  tid : Tid

/-- A call's result. `block` and `restart` carry no kernel state: the generic event applies the
thread's park step (`ThreadSpec.park`) or leaves `K` unchanged, so a blocking or interrupted call
cannot change output, descriptors, regions or stored bytes (burn-3 R2). An interrupted call may
write user memory first (Doug D1596; e.g. `clock_nanosleep` writes `rem`): `restart` carries its
writes and the user side after them, framed like `done` with no register or mapping change. -/
inductive CallResult (K : Type) where
  /-- The call completes: named effects, and the user side after it. -/
  | done (e : CallEffect K) (user' : UserSide)
  /-- The thread waits on `key` (a futex word, a descriptor, ...). -/
  | block (key : BitVec 64)
  /-- Interrupted after writing `writes` (giving `user'`); continues per `RestartKind`. -/
  | restart (kind : RestartKind) (writes : List Buffer) (user' : UserSide)
  | terminal (o : Termination)

/-- A rule reads the program's memory as it is at the `svc`. Not covered: another thread that changes the arguments
in memory during the call (D4701). -/
abbrev CallRow (K Tid : Type) := CallInput K Tid → CallResult K → Prop

/-- Every `done` result obeys the frame rule. -/
def CallRow.Framed {K Tid : Type} (row : CallRow K Tid) : Prop :=
  ∀ i e u', row i (.done e u') → e.FramedSsbs i.user u'

/-- `row`, and after a completed call the kernel state may change once more by `R`, for example by a signal
that the call sends to its caller. For a blocked or interrupted call the rule doesn't allow
such a change, though Linux can make one (D4701). -/
def CallRow.andThen {K Tid : Type} (row : CallRow K Tid) (R : CallInput K Tid → K → K → Prop) :
    CallRow K Tid := fun i r =>
  (∃ e u' k', row i (.done e u') ∧ R i e.k' k' ∧ r = .done { e with k' := k' } u') ∨
  ((∀ e u', r ≠ .done e u') ∧ row i r)

/-- What a seccomp filter does with a call. -/
inductive SeccompAction where
  | allow
  /-- v1: ends the process (single-threaded deployments); thread-only kill is TODO(C6). -/
  | killThread
  | killProcess
  /-- Ends the process by `sig`, as its default action does (Linux strict mode: SIGKILL, no core). Like
  `killThread` it stands for the end of the process only in single-threaded deployments. -/
  | killBySignal (sig : Signal)
  | errno (e : Nat)
  | trap
  | log

/-- C2: the registry of rows by call number, and the optional seccomp filter decision. -/
structure CallTable (K Tid : Type) where
  row : Nat → Option (CallRow K Tid)
  seccomp : K → Nat → (Fin 6 → BitVec 64) → SeccompAction
  /-- A-F7b: the user buffers a call declares it reads, writes and synchronizes on (futex words),
  from its number and arguments. A completed call writes only inside its declared writes
  (`RowWritesDeclared`). -/
  readsOf : Nat → (Fin 6 → BitVec 64) → List Buffer
  writesOf : Nat → (Fin 6 → BitVec 64) → List Buffer
  syncOf : Nat → (Fin 6 → BitVec 64) → List Buffer
  /-- The calls that may declare synchronization words (Linux: futex). -/
  syncCalls : List Nat
  /-- The signal-return call (Linux arm64: 139, `rt_sigreturn`). It restores the user side from the
  signal frame (`SignalSpec.sigreturn`), not through a row (Doug D1598). -/
  nrSigreturn : Nat
  /-- The errno of an unknown call number, of an interrupted call, and the seccomp signal. -/
  enosys : Nat
  eintr : Nat
  sigsys : Signal

/-! ## Row templates -/

variable {K Tid : Type}

/-- A successful completion that writes nothing and edits no mapping. -/
def plainDone (ret : Ret) (k' : K) (u' : UserSide) : CallResult K :=
  .done ⟨ret, [], [], k', none⟩ u'

/-- `opaqueRead buf len fdStep`: any result or error; writes only into the buffer at `X[buf]`, up
to the returned length (an error may have written a prefix of the buffer first: F10, Doug D1596);
`K` changes only by `fdStep`: a fresh descriptor or the file offset advance (A-F6), or not at
all. -/
def opaqueRead (buf len : Fin 6) (fdStep : K → K → Prop) : CallRow K Tid := fun i r =>
  ∃ e u', r = .done e u' ∧ e.mapEdits = [] ∧ (e.k' = i.k ∨ fdStep i.k e.k') ∧ e.Framed i.user u' ∧
    match e.ret with
    | .ok n => n.toNat ≤ (i.args len).toNat ∧ e.writes = [⟨i.args buf, n.toNat⟩]
    | .err _ => e.writes = [] ∨ ∃ m, m ≤ (i.args len).toNat ∧ e.writes = [⟨i.args buf, m⟩]

/-- `opaqueReadNoFd buf len`: `opaqueRead` with no descriptor at all, so `K` is unchanged
(`getrandom`, A-F6). -/
def opaqueReadNoFd (buf len : Fin 6) : CallRow K Tid := opaqueRead buf len (fun _ _ => False)

/-- `fdCreate install`: returns a new descriptor installed by `install`, or an error that leaves
`K` unchanged; may write the descriptors into `out`. -/
def fdCreate (out : Option Buffer) (install : CallInput K Tid → BitVec 64 → K → Prop) :
    CallRow K Tid := fun i r =>
  ∃ e u', r = .done e u' ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧
    match e.ret with
    | .ok fd => install i fd e.k' ∧ e.writes = out.toList
    | .err _ => e.k' = i.k ∧ e.writes = []

/-- `identity value`: returns `value k tid`, changes nothing else. -/
def identity (value : K → Tid → BitVec 64) : CallRow K Tid := fun i r =>
  ∃ u', r = plainDone (.ok (value i.k i.tid)) i.k u' ∧ (Ret.ok (value i.k i.tid)).regs i.user.regs = u'.regs ∧
    u'.mem = i.user.mem ∧ MapConfined [] i.user.map u'.map

/-- `queryOnly answer`: `K` unchanged; on success writes exactly the bytes `answer` gives into the
buffer it names. An error may have written a prefix of those bytes first (a fault part way through
the copy-out: F10, Doug D1596). -/
def queryOnly (answer : CallInput K Tid → Option (Buffer × (Nat → BitVec 8))) : CallRow K Tid :=
  fun i r => ∃ e u', r = .done e u' ∧ e.k' = i.k ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧
    match e.ret, answer i with
    | .ok _, some (b, bytes) => e.writes = [b] ∧
        ∀ j, j < b.len → u'.mem (b.base + BitVec.ofNat 64 j) = some (bytes j)
    | .ok _, none => e.writes = []
    | .err _, some (b, bytes) => e.writes = [] ∨ ∃ m, m ≤ b.len ∧ e.writes = [⟨b.base, m⟩] ∧
        ∀ j, j < m → u'.mem (b.base + BitVec.ofNat 64 j) = some (bytes j)
    | .err _, none => e.writes = []

/-- `mapEdit edit`: edits mappings only in the ranges it names, writes no memory outside them,
and relates `K` by `edit`. -/
def mapEdit (edit : CallInput K Tid → CallEffect K → UserSide → Prop) : CallRow K Tid :=
  fun i r => ∃ e u', r = .done e u' ∧ e.writes = e.mapEdits ∧ e.Framed i.user u' ∧ edit i e u'

/-- `sigState update`: relates the signal state in `K` by `update`; may write only the
old-state buffer it names. -/
def sigState (old : CallInput K Tid → Option Buffer)
    (update : CallInput K Tid → Ret → K → Prop) : CallRow K Tid := fun i r =>
  ∃ e u', r = .done e u' ∧ e.mapEdits = [] ∧ e.writes = (old i).toList ∧ e.Framed i.user u' ∧
    update i e.ret e.k'

end OSWitness.Contract
end
