/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.State
public import OSWitness.Linux.Rseq
/-!
# Linux signals (C4, B4): numbers, default actions, masks, and the user-memory helpers of the
signal calls

Default actions: `include/linux/signal.h:419-436` (`SIG_KERNEL_ONLY_MASK`, `_STOP_MASK`,
`_COREDUMP_MASK`, `_IGNORE_MASK`; `siginmask` holds only below `SIGRTMIN` = 32, so 32..64
terminate). arm64 has no `SIGEMT`. Flags: `include/uapi/asm-generic/signal-defs.h`,
`arch/arm64/include/uapi/asm/signal.h:21` (`SA_RESTORER`), `include/linux/signal_types.h:74, 84`.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def SIGKILL : Signal := ⟨9⟩
def SIGSTOP : Signal := ⟨19⟩

/-- `sigmask(n)`: bit `n - 1`, for 1 ≤ n ≤ 64. -/
def sigBit (n : Nat) : BitVec 64 := if 1 ≤ n ∧ n ≤ 64 then BitVec.ofNat 64 (2 ^ (n - 1)) else 0#64

/-- What signal `n` takes out of all pending sets when it is sent: a stop signal takes SIGCONT (18), and SIGCONT takes
the stop signals 19 to 22 (kernel/signal.c:884-900). -/
def sigClears (n : Nat) : BitVec 64 :=
  if n ∈ [19, 20, 21, 22] then sigBit 18
  else if n = 18 then sigBit 19 ||| sigBit 20 ||| sigBit 21 ||| sigBit 22 else 0#64

def validSig (n : Nat) : Bool := 1 ≤ n && n ≤ 64

/-- `sig_kernel_only`: SIGKILL, SIGSTOP. -/
def kernelOnly (n : Nat) : Bool := n == 9 || n == 19

/-- `sigmask(SIGKILL) | sigmask(SIGSTOP)`. -/
def unblockable : BitVec 64 := sigBit 9 ||| sigBit 19

/-- `sig_kernel_ignore`: SIGCHLD, SIGCONT, SIGURG, SIGWINCH. -/
def kernelIgnore (n : Nat) : Bool := n == 17 || n == 18 || n == 23 || n == 28

/-- Linux default actions. -/
def linuxDefault (s : Signal) : DefaultAction :=
  let n := s.num
  if n == 3 || n == 4 || n == 5 || n == 6 || n == 7 || n == 8 || n == 11 || n == 24 || n == 25 ||
      n == 31 then .core
  else if n == 19 || n == 20 || n == 21 || n == 22 then .stop
  else if n == 18 then .cont
  else if n == 17 || n == 23 || n == 28 then .ignore
  else .terminate

/-- `UAPI_SA_FLAGS` on arm64: NOCLDSTOP, NOCLDWAIT, SIGINFO, EXPOSE_TAGBITS, RESTORER, ONSTACK,
RESTART, NODEFER, RESETHAND. -/
def uapiSaFlags : BitVec 64 :=
  0x1#64 ||| 0x2#64 ||| 0x4#64 ||| 0x800#64 ||| 0x04000000#64 ||| 0x08000000#64 ||| 0x10000000#64 |||
    0x40000000#64 ||| 0x80000000#64
def saImmutable : BitVec 64 := 0x00800000#64
def sigDfl : BitVec 64 := 0#64
def sigIgn : BitVec 64 := 1#64

/-- `sig_handler_ignored`: the handler is `SIG_IGN`, or `SIG_DFL` with a default of ignore. -/
def handlerIgnored (d : Disposition) (n : Nat) : Bool :=
  d.handler == sigIgn || (d.handler == sigDfl && kernelIgnore n)

/-- Little-endian bytes `v` (`n` of them) at `va` in `m`. -/
def WritesLE (m : VA → Option (BitVec 8)) (va : VA) (n v : Nat) : Prop :=
  ∀ j, j < n → m (va + BitVec.ofNat 64 j) = some (BitVec.ofNat 8 (v / 256 ^ j))

/-- The low 32 bits of X`j` as a natural number (the kernel reads the low word). -/
def intArg (x : BitVec 64) : Nat := (x.extractLsb' 0 32).toNat

/-- Replace the signal state. -/
def withSig (k : LinuxK) (s : SigState) : LinuxK := { k with sig := s }

end OSWitness.Linux
end
