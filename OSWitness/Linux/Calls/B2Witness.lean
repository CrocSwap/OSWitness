/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.PrctlFacts
public import OSWitness.Linux.Exit
/-!
# Lane B2: positive witnesses and output-flag agreement (burn-3 B2 review)

Each `*_admits` theorem shows that a row admits the real outcome. For any final user state the
frame rule allows (X0 = return, memory changed only in the declared writes, mappings kept), the
row holds of the kernel's result. Negatives cannot catch an over-constrained row, and these can.
Rows on the signer's path:

* `write(fd, buf, count)` on an open, writable, non-discarding object returns `count` and
  appends the `count` bytes at `buf` (the signer's `write(1, sig, 64)` is `count = 64`).
* A short write of `0 < n ≤ count` bytes is admitted too (`writeRow_admits_short`).
* `read` on a readable descriptor returns any `n ≤ count` with the buffer written; EOF is `n = 0`.
* `close` of an open descriptor returns 0 and drops it.
* `openat` returns the lowest free descriptor, bound with the requested access.
* `clock_gettime` returns 0 with the timespec written; `getrandom` returns any `n ≤ count`.
* Every other row the signer reaches (census target 1) has a witness for its observed call too:
  eventfd2, epoll_create1/ctl/pwait, pipe2, faccessat, mlockall, getcpu, sysinfo, prlimit64 (read-only),
  readlinkat, fstat, getpid, gettid, sched_yield, writev, prctl (THP, DUMPABLE, NO_NEW_PRIVS) and the
  seccomp filter install.

F-B2-1: every call flagged as output in `unmodelledCalls`, and every modelled B2 call that may
append, is in `linuxOutputCalls`.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- The modelled B2 calls whose rows may change `written`. -/
def b2OutputCalls : List Nat := [nrWrite, nrWritev]

/-! Witnesses and helpers live in `OSWitness.Linux.B2Witness` (G-exec: no public name clashes). -/
namespace B2Witness

/-- The frame rule from its three parts, with mappings kept. -/
theorem framed_of {e : CallEffect LinuxK} {u u' : UserSide}
    (hr : u'.regs = e.ret.regs u.regs) (hm : MemConfinedRes e.writes u.mem u'.mem)
    (hmap : u'.map = u.map) (hs : e.ssbs = none := by rfl) : e.Framed u u' := by
  refine ⟨hs, by rw [hs]; exact hr, hm, fun va _ => ?_⟩
  rw [hmap]
  cases h : u.map va with
  | none => exact Or.inl rfl
  | some x => exact Or.inr (Or.inr ⟨x, x, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem writeRow_admits (i : CallInput LinuxK Nat) (d : FileDesc)
    (hfd : i.k.fds (fdArg (i.args 0)) = some d) (hw : d.writable = true)
    (hnd : i.k.discards d.obj = false) (bytes : List (BitVec 8))
    (hlen : bytes.length = (i.args 2).toNat)
    (hc : ∀ j (h : j < bytes.length),
      space.content i.k i.user (i.args 1 + BitVec.ofNat 64 j) = some bytes[j])
    (u' : UserSide) (hr : u'.regs = (Ret.ok (i.args 2)).regs i.user.regs)
    (hm : MemConfinedRes [] i.user.mem u'.mem) (hmap : u'.map = i.user.map) :
    writeRow i (.done ⟨.ok (i.args 2), [], [], { i.k with written := fun o =>
      (if o = d.obj then i.k.written o ++ bytes else i.k.written o) }, none⟩ u') := by
  refine Or.inl ⟨_, u', rfl, rfl, rfl, framed_of hr hm hmap, d, hfd, hw, Nat.le_refl _, id, ?_⟩
  simp only [hnd, Bool.false_eq_true, ↓reduceIte]
  exact ⟨bytes, hlen, hc, rfl⟩

/-- F1 (ledger research FINDINGS F1): a write whose buffer page was faulted in during the copy.
The user map may gain a mapping (`none` to present) or change only in residency (`MapConfinedRes`),
and the row still admits the outcome. -/
theorem writeRow_admits_faultIn (i : CallInput LinuxK Nat) (d : FileDesc)
    (hfd : i.k.fds (fdArg (i.args 0)) = some d) (hw : d.writable = true)
    (hnd : i.k.discards d.obj = false) (bytes : List (BitVec 8))
    (hlen : bytes.length = (i.args 2).toNat)
    (hc : ∀ j (h : j < bytes.length),
      space.content i.k i.user (i.args 1 + BitVec.ofNat 64 j) = some bytes[j])
    (u' : UserSide) (hr : u'.regs = (Ret.ok (i.args 2)).regs i.user.regs)
    (hm : MemConfinedRes [] i.user.mem u'.mem) (hmap : MapConfinedRes [] i.user.map u'.map) :
    writeRow i (.done ⟨.ok (i.args 2), [], [], { i.k with written := fun o =>
      (if o = d.obj then i.k.written o ++ bytes else i.k.written o) }, none⟩ u') := by
  refine Or.inl ⟨_, u', rfl, rfl, rfl, ⟨rfl, hr, hm, hmap⟩, d, hfd, hw, Nat.le_refl _, id, ?_⟩
  simp only [hnd, Bool.false_eq_true, ↓reduceIte]
  exact ⟨bytes, hlen, hc, rfl⟩

/-- A short write: `n` bytes accepted (`0 < n ≤ count`) and those `n` bytes appended. The signer
loops on short writes. -/
theorem writeRow_admits_short (i : CallInput LinuxK Nat) (d : FileDesc)
    (hfd : i.k.fds (fdArg (i.args 0)) = some d) (hw : d.writable = true)
    (hnd : i.k.discards d.obj = false) (n : BitVec 64) (hpos : 0 < n.toNat)
    (hn : n.toNat ≤ (i.args 2).toNat) (bytes : List (BitVec 8)) (hlen : bytes.length = n.toNat)
    (hc : ∀ j (h : j < bytes.length),
      space.content i.k i.user (i.args 1 + BitVec.ofNat 64 j) = some bytes[j])
    (u' : UserSide) (hr : u'.regs = (Ret.ok n).regs i.user.regs)
    (hm : MemConfinedRes [] i.user.mem u'.mem) (hmap : u'.map = i.user.map) :
    writeRow i (.done ⟨.ok n, [], [], { i.k with written := fun o =>
      (if o = d.obj then i.k.written o ++ bytes else i.k.written o) }, none⟩ u') := by
  refine Or.inl ⟨_, u', rfl, rfl, rfl, framed_of hr hm hmap, d, hfd, hw, hn, fun _ => hpos, ?_⟩
  simp only [hnd, Bool.false_eq_true, ↓reduceIte]
  exact ⟨bytes, hlen, hc, rfl⟩

theorem readRow_admits (i : CallInput LinuxK Nat) (d : FileDesc)
    (hfd : i.k.fds (fdArg (i.args 0)) = some d) (hrd : d.readable = true) (n : BitVec 64)
    (hn : n.toNat ≤ (i.args 2).toNat) (u' : UserSide) (hr : u'.regs = (Ret.ok n).regs i.user.regs)
    (hm : MemConfinedRes [⟨i.args 1, (i.args 2).toNat⟩] i.user.mem u'.mem)
    (hmap : u'.map = i.user.map) :
    readRow i (.done ⟨.ok n, [⟨i.args 1, (i.args 2).toNat⟩], [], i.k, none⟩ u') :=
  Or.inl ⟨⟨_, u', rfl, rfl, rfl, framed_of hr hm hmap, fun _ hb => List.mem_singleton.mp hb, hn⟩,
    fun _ _ _ _ _ => ⟨d, hfd, hrd⟩⟩

theorem closeRow_admits (i : CallInput LinuxK Nat)
    (hfd : (i.k.fds (fdArg (i.args 0))).isSome = true) (u' : UserSide)
    (hr : u'.regs = (Ret.ok 0).regs i.user.regs) (hm : MemConfinedRes [] i.user.mem u'.mem)
    (hmap : u'.map = i.user.map) :
    closeRow i (.done ⟨.ok 0, [], [], i.k.dropFd (fdArg (i.args 0)), none⟩ u') :=
  ⟨_, u', rfl, rfl, rfl, framed_of hr hm hmap, rfl, hfd, rfl⟩

theorem openatRow_admits (i : CallInput LinuxK Nat) (j o : Nat) (hj : i.k.fds j = none)
    (hlow : ∀ m, m < j → i.k.fds m ≠ none) (hj64 : j < 2 ^ 64) (u' : UserSide)
    (hr : u'.regs = (Ret.ok (BitVec.ofNat 64 j)).regs i.user.regs)
    (hm : MemConfinedRes [] i.user.mem u'.mem) (hmap : u'.map = i.user.map) :
    openatRow i (.done ⟨.ok (BitVec.ofNat 64 j), [], [], i.k.setFd j
      ⟨o, openReadable (openFlags i.args), openWritable (openFlags i.args)⟩, none⟩ u') := by
  have hj' : (BitVec.ofNat 64 j).toNat = j := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hj64
  refine Or.inl ⟨⟨_, u', rfl, rfl, framed_of hr hm hmap,
    ⟨by rw [hj']; exact hj, by rw [hj']; exact hlow, _, rfl, rfl, by rw [hj']⟩, rfl⟩, ?_⟩
  · intro e u'' n h hret
    cases h
    cases hret

theorem clockGettimeRow_admits (i : CallInput LinuxK Nat) (u' : UserSide)
    (hr : u'.regs = (Ret.ok 0).regs i.user.regs)
    (hm : MemConfinedRes (clockGettimeWrites i.args) i.user.mem u'.mem)
    (hmap : u'.map = i.user.map) :
    clockGettimeRow i (.done ⟨.ok 0, clockGettimeWrites i.args, [], i.k, none⟩ u') :=
  ⟨_, u', rfl, rfl, rfl, framed_of hr hm hmap, fun _ hb => hb, rfl, rfl⟩

theorem getrandomRow_admits (i : CallInput LinuxK Nat) (n : BitVec 64)
    (hn : n.toNat ≤ (i.args 1).toNat) (u' : UserSide) (hr : u'.regs = (Ret.ok n).regs i.user.regs)
    (hm : MemConfinedRes [⟨i.args 0, (i.args 1).toNat⟩] i.user.mem u'.mem)
    (hmap : u'.map = i.user.map) :
    getrandomRow i (.done ⟨.ok n, [⟨i.args 0, (i.args 1).toNat⟩], [], i.k, none⟩ u') :=
  Or.inl ⟨_, u', rfl, rfl, rfl, framed_of hr hm hmap, fun _ hb => List.mem_singleton.mp hb, hn⟩

/-! ## Witnesses for the other rows the signer reaches (census target 1; boss family-freeze rule)

Generic forms first. Each instance names the census call it covers. -/

theorem keepRow_admits (out : (Fin 6 → BitVec 64) → List Buffer)
    (ok : CallInput LinuxK Nat → BitVec 64 → Prop) (errnos : List Nat) (i : CallInput LinuxK Nat)
    (v : BitVec 64) (hok : ok i v) (u' : UserSide) (hr : u'.regs = (Ret.ok v).regs i.user.regs)
    (hm : MemConfinedRes (out i.args) i.user.mem u'.mem) (hmap : u'.map = i.user.map) :
    keepRow out ok errnos i (.done ⟨.ok v, out i.args, [], i.k, none⟩ u') :=
  ⟨_, u', rfl, rfl, rfl, framed_of hr hm hmap, fun _ hb => hb, hok, rfl⟩

theorem queryRow_admits (out : (Fin 6 → BitVec 64) → List Buffer) (errnos : List Nat)
    (i : CallInput LinuxK Nat) (u' : UserSide) (hr : u'.regs = (Ret.ok 0).regs i.user.regs)
    (hm : MemConfinedRes (out i.args) i.user.mem u'.mem) (hmap : u'.map = i.user.map) :
    queryRow out errnos i (.done ⟨.ok 0, out i.args, [], i.k, none⟩ u') :=
  ⟨_, u', rfl, rfl, rfl, framed_of hr hm hmap, fun _ hb => hb, rfl, rfl⟩

theorem outRead_admits (buf len : Fin 6) (errnos : List Nat) (i : CallInput LinuxK Nat)
    (n : BitVec 64) (hn : n.toNat ≤ (i.args len).toNat) (u' : UserSide)
    (hr : u'.regs = (Ret.ok n).regs i.user.regs)
    (hm : MemConfinedRes [⟨i.args buf, (i.args len).toNat⟩] i.user.mem u'.mem)
    (hmap : u'.map = i.user.map) :
    outRead buf len errnos i (.done ⟨.ok n, [⟨i.args buf, (i.args len).toNat⟩], [], i.k, none⟩ u') :=
  ⟨_, u', rfl, rfl, rfl, framed_of hr hm hmap, fun _ hb => List.mem_singleton.mp hb, hn⟩

theorem identity_admits (value : LinuxK → Nat → BitVec 64) (i : CallInput LinuxK Nat)
    (u' : UserSide) (hr : u'.regs = (Ret.ok (value i.k i.tid)).regs i.user.regs)
    (hmem : u'.mem = i.user.mem) (hmap : u'.map = i.user.map) :
    identity value i (plainDone (.ok (value i.k i.tid)) i.k u') := by
  refine ⟨u', rfl, hr.symm, hmem, fun va _ => ?_⟩
  rw [hmap]
  cases h : i.user.map va with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some x => exact Or.inr ⟨x, x, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `fdCreate none` with an install relation, as for `eventfd2`/`epoll_create1`. -/
theorem anonRow_admits (i : CallInput LinuxK Nat) (j o : Nat) (hj : LowestFreeFrom i.k 0 j)
    (ho : FreshObj i.k o) (hj64 : j < 2 ^ 64) (u' : UserSide)
    (hr : u'.regs = (Ret.ok (BitVec.ofNat 64 j)).regs i.user.regs)
    (hm : MemConfinedRes [] i.user.mem u'.mem) (hmap : u'.map = i.user.map) :
    fdCreate none anonInstall i
      (.done ⟨.ok (BitVec.ofNat 64 j), [], [], i.k.setFd j ⟨o, true, true⟩, none⟩ u') := by
  have hj' : (BitVec.ofNat 64 j).toNat = j := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hj64
  exact ⟨_, u', rfl, rfl, framed_of hr hm hmap,
    ⟨by rw [hj']; exact hj, o, ho, by rw [hj']⟩, rfl⟩

private theorem errIn_ok (es : List Nat) (e : CallEffect LinuxK) (u' : UserSide) (v : BitVec 64)
    (h : e.ret = .ok v) : ErrIn es (.done e u') := by
  intro e' u'' n hd hn
  cases hd
  rw [h] at hn
  cases hn

/-- `eventfd2(0, EFD_CLOEXEC|EFD_NONBLOCK)`: the lowest free descriptor on a fresh object. -/
theorem eventfd2Row_admits (i : CallInput LinuxK Nat) (j o : Nat) (hj : LowestFreeFrom i.k 0 j)
    (ho : FreshObj i.k o) (hj64 : j < 2 ^ 64) (u' : UserSide)
    (hr : u'.regs = (Ret.ok (BitVec.ofNat 64 j)).regs i.user.regs)
    (hm : MemConfinedRes [] i.user.mem u'.mem) (hmap : u'.map = i.user.map) :
    eventfd2Row i (.done ⟨.ok (BitVec.ofNat 64 j), [], [], i.k.setFd j ⟨o, true, true⟩, none⟩ u') :=
  ⟨anonRow_admits i j o hj ho hj64 u' hr hm hmap, errIn_ok _ _ _ _ rfl⟩

/-- `epoll_create1(EPOLL_CLOEXEC)`. -/
theorem epollCreate1Row_admits (i : CallInput LinuxK Nat) (j o : Nat)
    (hj : LowestFreeFrom i.k 0 j) (ho : FreshObj i.k o) (hj64 : j < 2 ^ 64) (u' : UserSide)
    (hr : u'.regs = (Ret.ok (BitVec.ofNat 64 j)).regs i.user.regs)
    (hm : MemConfinedRes [] i.user.mem u'.mem) (hmap : u'.map = i.user.map) :
    epollCreate1Row i
      (.done ⟨.ok (BitVec.ofNat 64 j), [], [], i.k.setFd j ⟨o, true, true⟩, none⟩ u') :=
  ⟨anonRow_admits i j o hj ho hj64 u' hr hm hmap, errIn_ok _ _ _ _ rfl⟩

/-- `pipe2(fds, O_CLOEXEC)`: read end then write end, the two lowest free descriptors. -/
theorem pipe2Row_admits (i : CallInput LinuxK Nat) (rd wr o : Nat)
    (hrd : LowestFreeFrom i.k 0 rd) (hwr : LowestFreeFrom (i.k.setFd rd ⟨o, true, false⟩) 0 wr)
    (ho : FreshObj i.k o) (u' : UserSide) (hr : u'.regs = (Ret.ok 0).regs i.user.regs)
    (hm : MemConfinedRes (pipe2Writes i.args) i.user.mem u'.mem) (hmap : u'.map = i.user.map) :
    pipe2Row i (.done ⟨.ok 0, pipe2Writes i.args, [],
      (i.k.setFd rd ⟨o, true, false⟩).setFd wr ⟨o, false, true⟩, none⟩ u') :=
  ⟨_, u', rfl, rfl, framed_of hr hm hmap, fun _ hb => hb, rfl, rfl, rd, wr, o, hrd, hwr, ho, rfl⟩

/-- `epoll_ctl(3, EPOLL_CTL_ADD, fd, &ev)` and `faccessat(AT_FDCWD, path, R_OK)` return 0 and
keep `K`; `mlockall(flags)` returns 0 with `K` updated by `mlockallK` (`mlockedAll` set for
`MCL_CURRENT|MCL_FUTURE`, D2103). -/
theorem epollCtlRow_admits (i : CallInput LinuxK Nat) (u' : UserSide)
    (hr : u'.regs = (Ret.ok 0).regs i.user.regs) (hm : MemConfinedRes [] i.user.mem u'.mem)
    (hmap : u'.map = i.user.map) : epollCtlRow i (.done ⟨.ok 0, [], [], i.k, none⟩ u') :=
  keepRow_admits _ _ _ i 0 rfl u' hr hm hmap

theorem faccessatRow_admits (i : CallInput LinuxK Nat) (u' : UserSide)
    (hr : u'.regs = (Ret.ok 0).regs i.user.regs) (hm : MemConfinedRes [] i.user.mem u'.mem)
    (hmap : u'.map = i.user.map) : faccessatRow i (.done ⟨.ok 0, [], [], i.k, none⟩ u') :=
  keepRow_admits _ _ _ i 0 rfl u' hr hm hmap

theorem mlockallRow_admits (i : CallInput LinuxK Nat) (u' : UserSide)
    (hr : u'.regs = (Ret.ok 0).regs i.user.regs) (hm : MemConfinedRes [] i.user.mem u'.mem)
    (hmap : u'.map = i.user.map) :
    mlockallRow i (.done ⟨.ok 0, [], [], mlockallK i.k (i.args 0), none⟩ u') :=
  ⟨_, u', rfl, rfl, framed_of hr hm hmap, rfl, rfl, rfl⟩

/-- `epoll_pwait(3, events, 1024, timeout, NULL, 8)`: `n ≤ 1024` ready events. -/
theorem epollPwaitRow_admits (i : CallInput LinuxK Nat) (n : BitVec 64)
    (hn : n.toNat ≤ (i.args 2).toNat) (u' : UserSide) (hr : u'.regs = (Ret.ok n).regs i.user.regs)
    (hm : MemConfinedRes (epollPwaitWrites i.args) i.user.mem u'.mem)
    (hmap : u'.map = i.user.map) :
    epollPwaitRow i (.done ⟨.ok n, epollPwaitWrites i.args, [], i.k, none⟩ u') :=
  Or.inl ⟨_, u', rfl, rfl, rfl, framed_of hr hm hmap, fun _ hb => hb, hn⟩

/-- `getcpu(&cpu, &node, NULL)` and `sysinfo(&info)`. -/
theorem getcpuRow_admits (i : CallInput LinuxK Nat) (u' : UserSide)
    (hr : u'.regs = (Ret.ok 0).regs i.user.regs)
    (hm : MemConfinedRes (getcpuWrites i.args) i.user.mem u'.mem) (hmap : u'.map = i.user.map) :
    getcpuRow i (.done ⟨.ok 0, getcpuWrites i.args, [], i.k, none⟩ u') :=
  queryRow_admits _ _ i u' hr hm hmap

theorem sysinfoRow_admits (i : CallInput LinuxK Nat) (u' : UserSide)
    (hr : u'.regs = (Ret.ok 0).regs i.user.regs)
    (hm : MemConfinedRes (sysinfoWrites i.args) i.user.mem u'.mem) (hmap : u'.map = i.user.map) :
    sysinfoRow i (.done ⟨.ok 0, sysinfoWrites i.args, [], i.k, none⟩ u') :=
  queryRow_admits _ _ i u' hr hm hmap

/-- `prlimit64(0, RLIMIT_STACK, NULL, &old)`: read-only, `K` kept. -/
theorem prlimit64Row_admits (i : CallInput LinuxK Nat) (u' : UserSide)
    (hr : u'.regs = (Ret.ok 0).regs i.user.regs)
    (hm : MemConfinedRes (prlimit64Writes i.args) i.user.mem u'.mem)
    (hmap : u'.map = i.user.map) :
    prlimit64Row i (.done ⟨.ok 0, prlimit64Writes i.args, [], i.k, none⟩ u') :=
  ⟨_, u', rfl, rfl, framed_of hr hm hmap, fun _ hb => hb, rfl, rfl, Or.inl rfl⟩

/-- `readlinkat(AT_FDCWD, "/proc/self/exe", buf, 4096)`: the path length `n ≤ 4096`. -/
theorem readlinkatRow_admits (i : CallInput LinuxK Nat) (n : BitVec 64)
    (hn : n.toNat ≤ (i.args 3).toNat) (u' : UserSide) (hr : u'.regs = (Ret.ok n).regs i.user.regs)
    (hm : MemConfinedRes [⟨i.args 2, (i.args 3).toNat⟩] i.user.mem u'.mem)
    (hmap : u'.map = i.user.map) :
    readlinkatRow i (.done ⟨.ok n, [⟨i.args 2, (i.args 3).toNat⟩], [], i.k, none⟩ u') :=
  Or.inl (outRead_admits 2 3 _ i n hn u' hr hm hmap)

/-- `fstat(1, &st)` on an open descriptor. -/
theorem fstatRow_admits (i : CallInput LinuxK Nat)
    (hfd : (i.k.fds (fdArg (i.args 0))).isSome = true) (u' : UserSide)
    (hr : u'.regs = (Ret.ok 0).regs i.user.regs)
    (hm : MemConfinedRes [⟨i.args 1, statSize⟩] i.user.mem u'.mem) (hmap : u'.map = i.user.map) :
    fstatRow i (.done ⟨.ok 0, [⟨i.args 1, statSize⟩], [], i.k, none⟩ u') := by
  unfold fstatRow statRow
  exact keepRow_admits _ _ _ i 0 ⟨rfl, hfd⟩ u' hr hm hmap

/-- `getpid()`, `gettid()`, `sched_yield()`. -/
theorem getpidRow_admits (i : CallInput LinuxK Nat) (u' : UserSide)
    (hr : u'.regs = (Ret.ok (BitVec.ofNat 64 i.k.tgid)).regs i.user.regs)
    (hmem : u'.mem = i.user.mem) (hmap : u'.map = i.user.map) :
    getpidRow i (plainDone (.ok (BitVec.ofNat 64 i.k.tgid)) i.k u') :=
  identity_admits _ i u' hr hmem hmap

theorem gettidRow_admits (i : CallInput LinuxK Nat) (u' : UserSide)
    (hr : u'.regs = (Ret.ok (BitVec.ofNat 64 i.tid)).regs i.user.regs)
    (hmem : u'.mem = i.user.mem) (hmap : u'.map = i.user.map) :
    gettidRow i (plainDone (.ok (BitVec.ofNat 64 i.tid)) i.k u') :=
  identity_admits _ i u' hr hmem hmap

theorem schedYieldRow_admits (i : CallInput LinuxK Nat) (u' : UserSide)
    (hr : u'.regs = (Ret.ok 0).regs i.user.regs)
    (hmem : u'.mem = i.user.mem) (hmap : u'.map = i.user.map) :
    schedYieldRow i (plainDone (.ok 0) i.k u') :=
  identity_admits _ i u' hr hmem hmap

/-- `writev(2, iov, n)` appending `n` gathered bytes to a non-discarding writable object. -/
theorem writevRow_admits (i : CallInput LinuxK Nat) (d : FileDesc)
    (hfd : i.k.fds (fdArg (i.args 0)) = some d) (hw : d.writable = true)
    (hnd : i.k.discards d.obj = false) (n : BitVec 64) (bytes : List (BitVec 8))
    (hlen : bytes.length = n.toNat) (u' : UserSide) (hr : u'.regs = (Ret.ok n).regs i.user.regs)
    (hm : MemConfinedRes [] i.user.mem u'.mem) (hmap : u'.map = i.user.map) :
    writevRow i (.done ⟨.ok n, [], [], { i.k with written := fun o =>
      (if o = d.obj then i.k.written o ++ bytes else i.k.written o) }, none⟩ u') := by
  refine Or.inl ⟨_, u', rfl, rfl, rfl, framed_of hr hm hmap, d, hfd, hw, ?_⟩
  simp only [hnd, Bool.false_eq_true, ↓reduceIte]
  exact ⟨bytes, hlen, rfl⟩

/-! ### `prctl` and `seccomp` on the signer's path -/

/-- Any option other than 53 keeps SSBS. -/
theorem prctlSsbs_none {i : CallInput LinuxK Nat} {e : CallEffect LinuxK}
    (hne : fdArg (i.args 0) ≠ prSetSpeculationCtrl) (hs : e.ssbs = none) : PrctlSsbs i e :=
  ⟨fun h => absurd h hne, fun _ => hs⟩

/-- F-B7-1: `prctl(PR_SET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS, ctrl)` succeeding with SSBS set to
`ssbsAfter ctrl`: the row admits the SSBS edit. -/
theorem prctlRow_specCtrl_admits (i : CallInput LinuxK Nat)
    (hopt : fdArg (i.args 0) = prSetSpeculationCtrl) (h1 : (i.args 1).toNat = prSpecStoreBypass)
    (b : BitVec 1) (hc : ssbsAfter (i.args 2).toNat = some b) (u' : UserSide)
    (hr : u'.regs = { (Ret.ok 0).regs i.user.regs with ssbs := b })
    (hm : MemConfinedRes [] i.user.mem u'.mem) (hmap : u'.map = i.user.map) (ks : LinuxK)
    (hks : PrctlOther i ⟨.ok 0, [], [], ks, some b⟩) :
    prctlRow i (.done ⟨.ok 0, [], [], ks, some b⟩ u') := by
  refine ⟨_, u', rfl, ⟨hr, hm, fun va _ => ?_⟩, ⟨fun _ _ => ⟨h1, by rw [hc]; rfl, hc.symm⟩,
    fun h => absurd ⟨hopt, rfl⟩ h⟩, ?_⟩
  · rw [hmap]
    cases h : i.user.map va with
    | none => exact Or.inl rfl
    | some x => exact Or.inr (Or.inr ⟨x, x, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · have h53 : ¬ fdArg (i.args 0) = prSetDumpable ∧ ¬ fdArg (i.args 0) = prSetNoNewPrivs ∧
        ¬ fdArg (i.args 0) = prSetThpDisable ∧ ¬ fdArg (i.args 0) = prGetTaggedAddrCtrl := by
      rw [hopt]; decide
    simp only [h53.1, h53.2.1, h53.2.2.1, h53.2.2.2, ↓reduceIte]
    exact hks

/-- Negative: no other `prctl` option edits SSBS. -/
theorem prctlRow_rejects_ssbs_edit (i : CallInput LinuxK Nat)
    (hne : fdArg (i.args 0) ≠ prSetSpeculationCtrl) (e : CallEffect LinuxK) (u' : UserSide)
    (hs : e.ssbs ≠ none) : ¬ prctlRow i (.done e u') := by
  rintro ⟨e', u'', hd, -, ⟨-, h2⟩, -⟩
  cases hd
  exact hs (h2 fun h => hne h.1)

theorem prctlRow_thp_admits (i : CallInput LinuxK Nat) (hopt : fdArg (i.args 0) = prSetThpDisable)
    (u' : UserSide) (hr : u'.regs = (Ret.ok 0).regs i.user.regs)
    (hm : MemConfinedRes [] i.user.mem u'.mem) (hmap : u'.map = i.user.map) :
    prctlRow i (.done ⟨.ok 0, [], [], i.k, none⟩ u') := by
  refine ⟨_, u', rfl, (framed_of hr hm hmap).2,
    prctlSsbs_none (by rw [hopt]; decide) rfl, ?_⟩
  simp [hopt, prSetThpDisable, prSetDumpable, prSetNoNewPrivs]

theorem prctlRow_dumpable_admits (i : CallInput LinuxK Nat)
    (hopt : fdArg (i.args 0) = prSetDumpable) (h1 : i.args 1 = 0 ∨ i.args 1 = 1) (u' : UserSide)
    (hr : u'.regs = (Ret.ok 0).regs i.user.regs)
    (hm : MemConfinedRes [] i.user.mem u'.mem) (hmap : u'.map = i.user.map) :
    prctlRow i (.done ⟨.ok 0, [], [], { i.k with dumpable := decide (i.args 1 = 1) }, none⟩ u') := by
  refine ⟨_, u', rfl, (framed_of hr hm hmap).2,
    prctlSsbs_none (by rw [hopt]; decide) rfl, ?_⟩
  simp only [hopt, ↓reduceIte]
  refine ⟨?_, h1, ?_, ?_, ?_⟩ <;> first | rfl | trivial

theorem prctlRow_noNewPrivs_admits (i : CallInput LinuxK Nat)
    (hopt : fdArg (i.args 0) = prSetNoNewPrivs) (h1 : i.args 1 = 1) (h2 : i.args 2 = 0)
    (h3 : i.args 3 = 0) (h4 : i.args 4 = 0) (u' : UserSide)
    (hr : u'.regs = (Ret.ok 0).regs i.user.regs)
    (hm : MemConfinedRes [] i.user.mem u'.mem) (hmap : u'.map = i.user.map) :
    prctlRow i (.done ⟨.ok 0, [], [], { i.k with noNewPrivs := true }, none⟩ u') := by
  refine ⟨_, u', rfl, (framed_of hr hm hmap).2,
    prctlSsbs_none (by rw [hopt]; decide) rfl, ?_⟩
  simp [hopt, prSetNoNewPrivs, prSetDumpable, h1, h2, h3, h4]

/-- `seccomp(SECCOMP_SET_MODE_FILTER, TSYNC, &fprog)` installing the program read from memory. -/
theorem seccompRow_filter_admits (i : CallInput LinuxK Nat)
    (hop : fdArg (i.args 0) = seccompSetModeFilter) (prog : List Nat) (h1 : 1 ≤ prog.length)
    (hmax : prog.length ≤ bpfMaxInsns) (hp : FprogAt i prog) (u' : UserSide)
    (hr : u'.regs = (Ret.ok 0).regs i.user.regs)
    (hm : MemConfinedRes [] i.user.mem u'.mem) (hmap : u'.map = i.user.map) :
    seccompRow i (.done ⟨.ok 0, [], [],
      { i.k with seccompFilters := prog :: i.k.seccompFilters }, none⟩ u') := by
  refine ⟨_, u', rfl, rfl, framed_of hr hm hmap, fun _ hb => by simp at hb, ?_⟩
  simp only [hop, ↓reduceIte]
  exact Or.inl ⟨prog, i.k.fds, h1, hmax, hp, rfl⟩

/-! ## F-B2-1: output flags agree with `linuxOutputCalls` -/


theorem unmodelled_output_listed :
    ∀ c ∈ unmodelledCalls, c.output = true → c.nr ∈ linuxOutputCalls := by decide

theorem b2_output_listed : ∀ n ∈ b2OutputCalls, n ∈ linuxOutputCalls := by decide

end B2Witness

end OSWitness.Linux
end
