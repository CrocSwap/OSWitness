/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.After
/-!
# User and group ids: the calls that read and set them

`LinuxK.ids` holds the ids of each thread as the thread sees them in its own user namespace, or `none` if we don't
know them. Linux keeps them for each thread (`task->cred`), and so does the record; libc sets them in all threads of a
program by a signal to each.

* `getuid` (174), `geteuid` (175), `getgid` (176), `getegid` (177), `getresuid` (148), `getresgid` (150), `getgroups` (158)
  give the recorded ids (kernel/sys.c, kernel/groups.c:161-184).
* `setuid` (146), `setgid` (144), `setreuid` (145), `setregid` (143), `setresuid` (147), `setresgid` (149),
  `setfsuid` (151), `setfsgid` (152), `setgroups` (159): after success the ids are as Linux says, after an error
  they are as before. Whether a call succeeds is left open, because the record has no capabilities. Each success
  (and every `setfsuid`/`setfsgid`) may change `dumpable` to either value (kernel/cred.c:382-388).
* `setns` (268) can lead into another user namespace, where the same ids have other numbers. The ids may be unknown
  afterwards. `unshare` (97) can do that, too; it stands in `uncoveredCalls`.

Not covered: a mapping of ids that is written later. In a new user namespace each id reads as 65534 until somebody
writes the mapping, and then as the mapped number (kernel/user_namespace.c). A claim about a program that starts in such a
namespace must start with `none`.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- `(uid_t) -1`: "leave this one as it is", and no valid id. -/
def noId : BitVec 32 := 0xffffffff#32

/-- An id argument: the lower 32 bits of the register. -/
def idArg (x : BitVec 64) : BitVec 32 := x.setWidth 32

/-- The new id: the argument, or the old one if the argument is -1. -/
def given (x old : BitVec 32) : BitVec 32 := if x = noId then old else x

/-- `setuid(x)`, `setgid(x)` (kernel/sys.c `__sys_setuid`, `__sys_setgid`): with the capability all four, otherwise only the
effective one and the one for files, and only if `x` is the real or the saved id. -/
def SetOne (x : BitVec 32) (c c' : IdSet) : Prop :=
  x ≠ noId ∧ (c' = ⟨x, x, x, x⟩ ∨ ((x = c.real ∨ x = c.saved) ∧ c' = { c with eff := x, fs := x }))

/-- `setreuid(r, e)`, `setregid(r, e)`: the saved id follows the effective one if the real id is given, or an
effective id is given (when `r = -1` and `e = c.real`, either `c'.eff` or `c.saved` is allowed). -/
def SetTwo (r e : BitVec 32) (c c' : IdSet) : Prop :=
  c'.real = given r c.real ∧ c'.eff = given e c.eff ∧ c'.fs = c'.eff ∧
    ((c'.saved = c'.eff ∧ (r ≠ noId ∨ e ≠ noId)) ∨ (c'.saved = c.saved ∧ r = noId ∧ (e = noId ∨ e = c.real)))

/-- `setresuid(r, e, s)`, `setresgid(r, e, s)`. If nothing changes, Linux returns early and leaves the id for files.
The definition allows that whenever `e = -1`, also if another id changes. -/
def SetThree (r e s : BitVec 32) (c c' : IdSet) : Prop :=
  c'.real = given r c.real ∧ c'.eff = given e c.eff ∧ c'.saved = given s c.saved ∧
    (c'.fs = c'.eff ∨ (e = noId ∧ c'.fs = c.fs))

/-- `setfsuid(x)`, `setfsgid(x)`: the id for files is `x` or as before. -/
def SetFs (x : BitVec 32) (c c' : IdSet) : Prop := c' = c ∨ (x ≠ noId ∧ c' = { c with fs := x })

/-- The ids of thread `tid` change by `R`, and `dumpable` may change. Unknown ids stay unknown. -/
def IdsChange (k : LinuxK) (tid : Nat) (R : Ids → Ids → Prop) (k' : LinuxK) : Prop :=
  ∃ (d : Bool) (new : Option Ids),
    k' = { k with dumpable := d, ids := fun t => if t = tid then new else k.ids t } ∧
      match k.ids tid with
      | none => new = none
      | some c => ∃ c', new = some c' ∧ R c c'

/-- A call that sets ids: 0 and the change, or an error and no change. An error is a number from 1 to 4095, so a program
that gets 0 knows that the change was made (`setIds_zero`), unless a seccomp filter answers in place of the call. -/
def setIdsRow (R : CallInput LinuxK Nat → Ids → Ids → Prop) : CallRow LinuxK Nat := fun i r =>
  ∃ e u', r = .done e u' ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧ e.writes = [] ∧
    match e.ret with
    | .ok v => v = 0 ∧ IdsChange i.k i.tid (R i) e.k'
    | .err n => n ∈ anyErrno ∧ e.k' = i.k

/-- The change concerns the user ids only. -/
def OnUser (R : IdSet → IdSet → Prop) (c c' : Ids) : Prop := R c.user c'.user ∧ c'.group = c.group ∧ c'.groups = c.groups

/-- The change concerns the group ids only, without the list of further groups. -/
def OnGroup (R : IdSet → IdSet → Prop) (c c' : Ids) : Prop := R c.group c'.group ∧ c'.user = c.user ∧ c'.groups = c.groups

def setuidRow : CallRow LinuxK Nat := setIdsRow fun i => OnUser (SetOne (idArg (i.args 0)))
def setgidRow : CallRow LinuxK Nat := setIdsRow fun i => OnGroup (SetOne (idArg (i.args 0)))
def setreuidRow : CallRow LinuxK Nat := setIdsRow fun i => OnUser (SetTwo (idArg (i.args 0)) (idArg (i.args 1)))
def setregidRow : CallRow LinuxK Nat := setIdsRow fun i => OnGroup (SetTwo (idArg (i.args 0)) (idArg (i.args 1)))
def setresuidRow : CallRow LinuxK Nat :=
  setIdsRow fun i => OnUser (SetThree (idArg (i.args 0)) (idArg (i.args 1)) (idArg (i.args 2)))
def setresgidRow : CallRow LinuxK Nat :=
  setIdsRow fun i => OnGroup (SetThree (idArg (i.args 0)) (idArg (i.args 1)) (idArg (i.args 2)))

/-- `l` is the list of `n` ids that stands in the caller's memory at `p`. -/
def IdList (i : CallInput LinuxK Nat) (p : VA) (n : Nat) (l : List (BitVec 32)) : Prop :=
  l.length = n ∧ ∀ (j : Nat) (h : j < l.length),
    readLE (space.content i.k i.user) (p + BitVec.ofNat 64 (4 * j)) 4 = some l[j].toNat

/-- `setgroups(n, list)`: Linux sorts the list, so only its members are known, not their order. If the record
doesn't know the bytes at `list`, any groups are possible. With `n > 0` the same holds if the process has several
threads, because another one can change the list during the call. -/
def setgroupsRow : CallRow LinuxK Nat := setIdsRow fun i c c' =>
  c'.user = c.user ∧ c'.group = c.group ∧ ∀ l, IdList i (i.args 1) (intArg (i.args 0)) l →
    (l = [] ∨ i.k.threads = [i.tid]) → c'.groups.Perm l

/-- `setfsuid`, `setfsgid`: they always give the old id, and say nothing about success. -/
def setFsRow (get : Ids → BitVec 32) (R : CallInput LinuxK Nat → Ids → Ids → Prop) : CallRow LinuxK Nat := fun i r =>
  ∃ e u' v, r = .done e u' ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧ e.writes = [] ∧ e.ret = .ok v ∧
    (∀ c, i.k.ids i.tid = some c → v = (get c).setWidth 64) ∧ IdsChange i.k i.tid (R i) e.k'

def setfsuidRow : CallRow LinuxK Nat := setFsRow (·.user.fs) fun i => OnUser (SetFs (idArg (i.args 0)))
def setfsgidRow : CallRow LinuxK Nat := setFsRow (·.group.fs) fun i => OnGroup (SetFs (idArg (i.args 0)))

/-- `getuid` and the like: the recorded id; any value if it is unknown. They don't fail. -/
def getIdRow (get : Ids → BitVec 32) : CallRow LinuxK Nat := fun i r =>
  ∃ e u' v, r = .done e u' ∧ e.k' = i.k ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧ e.writes = [] ∧ e.ret = .ok v ∧
    ∀ c, i.k.ids i.tid = some c → v = (get c).setWidth 64

/-- The 4 bytes at `p` and at `q` have no byte in common, also not under another top byte. -/
def Apart (p q : VA) : Prop :=
  ∀ a b : Nat, a < 4 → b < 4 → ¬ TagAlias (p + BitVec.ofNat 64 a) (q + BitVec.ofNat 64 b)

/-- `getresuid(r, e, s)` and `getresgid`: the three ids, written in this order. A later one may write over an earlier one.
After `EFAULT` some may be written. -/
def getThreeRow (get : Ids → IdSet) : CallRow LinuxK Nat := fun i r =>
  ∃ e u', r = .done e u' ∧ e.k' = i.k ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧
    e.writes = [⟨i.args 0, 4⟩, ⟨i.args 1, 4⟩, ⟨i.args 2, 4⟩] ∧
    match e.ret with
    | .ok v => v = 0 ∧ ∀ c, i.k.ids i.tid = some c →
        WritesLE (space.content e.k' u') (i.args 2) 4 (get c).saved.toNat ∧
        (Apart (i.args 1) (i.args 2) → WritesLE (space.content e.k' u') (i.args 1) 4 (get c).eff.toNat) ∧
        (Apart (i.args 0) (i.args 1) → Apart (i.args 0) (i.args 2) →
          WritesLE (space.content e.k' u') (i.args 0) 4 (get c).real.toNat)
    | .err n => n = EFAULT

/-- `getgroups(n, list)`: with `n = 0` only the number of groups. -/
def getgroupsRow : CallRow LinuxK Nat := fun i r =>
  ∃ e u', r = .done e u' ∧ e.k' = i.k ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧
    match e.ret with
    | .ok v => (intArg (i.args 0) = 0 → e.writes = []) ∧ (intArg (i.args 0) ≠ 0 →
          v.toNat ≤ intArg (i.args 0) ∧ e.writes = [⟨i.args 1, 4 * v.toNat⟩]) ∧
        ∀ c, i.k.ids i.tid = some c → v = BitVec.ofNat 64 c.groups.length ∧
          (intArg (i.args 0) ≠ 0 → ∀ (j : Nat) (h : j < c.groups.length),
            WritesLE (space.content e.k' u') (i.args 1 + BitVec.ofNat 64 (4 * j)) 4 c.groups[j].toNat)
    | .err n => n ∈ [EINVAL, EFAULT] ∧ e.writes = [⟨i.args 1, 4 * intArg (i.args 0)⟩]

/-- The ids of the calling thread may be unknown afterwards. -/
def IdsLost (i : CallInput LinuxK Nat) (k k' : LinuxK) : Prop :=
  k' = k ∨ k' = { k with ids := fun t => if t = i.tid then none else k.ids t }

def namespaceRow : CallRow LinuxK Nat := (unmodelledRow false).andThen IdsLost

/-- Numbers and rows of the calls in this file. -/
def idRowList : List (Nat × CallRow LinuxK Nat) :=
  [(143, setregidRow), (144, setgidRow), (145, setreuidRow), (146, setuidRow), (147, setresuidRow),
    (148, getThreeRow (·.user)), (149, setresgidRow), (150, getThreeRow (·.group)), (151, setfsuidRow),
    (152, setfsgidRow), (158, getgroupsRow), (159, setgroupsRow), (174, getIdRow (·.user.real)),
    (175, getIdRow (·.user.eff)), (176, getIdRow (·.group.real)), (177, getIdRow (·.group.eff)), (268, namespaceRow)]

end OSWitness.Linux
end
