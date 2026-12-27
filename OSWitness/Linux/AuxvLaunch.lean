/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Auxv
public import OSWitness.Linux.Calls.Brk
public import OSWitness.Linux.Exit
public import OSWitness.Linux.Signals
/-!
# C7 for Linux: the state after `execve` (fs/binfmt_elf.c `load_elf_binary`)

Registers (arch/arm64/include/asm/processor.h:302 `start_thread_common`, :336 `start_thread`):
X0-X30 and NZCV are zero, PC is the entry (for a static image, `AT_ENTRY`; with `PT_INTERP` the
interpreter's entry, `AT_BASE` nonzero), SP is the 16-byte aligned stack pointer. `flush_thread`
clears TPIDR_EL0 (`tls_thread_flush`); TPIDRRO_EL0 is 0 for a native task because the kernel zeroes
it on entry (arch/arm64/kernel/entry.S:49-50 `kernel_ventry`) and on switch (process.c:536
`tls_thread_switch`) and the FP/SIMD state (arch/arm64/kernel/process.c,
arch/arm64/kernel/fpsimd.c `fpsimd_flush_thread`). PSTATE.DIT is 0; PSTATE.SSBS follows the
Spectre-v4 policy (arch/arm64/kernel/proton-pack.c:656-666, called from `start_thread`
processor.h:340): 1 when the mitigation is off, or under the dynamic policy for a task without
`TIF_SSBD`; verify after exec with the B7 probe. `init` allows both values (D4701). A claim that needs 1
must ask for it. Two deployment conditions make it 1: the kernel's Spectre-v4 policy is not forced on (no `ssbd=force-on`), and the launcher
has not set `PR_SPEC_DISABLE` for SSB (`TIF_SSBD` survives exec unless `PR_SPEC_DISABLE_NOEXEC`,
process.c:846-849). `start_thread_common` sets PSTATE to `PSR_MODE_EL0t`: EL0, AArch64, no
single-step, BTYPE 0 (`ResumeBase`). The PAC keys are the ones `ptrauth_thread_init_user`
(process.c:842) installs, which `K` records (`LinuxK.pacKeys`). Reviewer-3 B5-M1: `init` states
all of these, so it discharges the spine law `LaunchShape`.

Kernel state: the process has one thread; output so far is empty and fd 1 and fd 2 name the
output objects; the heap is empty and page-aligned (`mm->brk = mm->start_brk`,
fs/binfmt_elf.c `load_elf_binary`, randomized by `arch_randomize_brk` to a page); the auxiliary
vector is complete (`AuxvComplete`, A-F8) with `AT_PAGESZ` 4096; the stack growth area
(`stackReserve`, B1) is recorded as private anonymous read-write pages. This does not cover a
file that asks for an executable stack (`PT_GNU_STACK` with `PF_X`): Linux makes the stack and its
growth area executable too.

D2127/D2129, per-exec fields (execve builds a fresh mm, `bprm_mm_init` fs/exec.c:256 -> `mm_alloc`):
* `mlockedAll = false`: the new mm's `def_flags` is the old one masked to `VM_INIT_DEF_MASK`
  (= `VM_NOHUGEPAGE`, include/linux/mm.h:572; kernel/fork.c:1113), so no `VM_LOCKED`, and every
  VMA of the new image is created unlocked; an earlier `mlockall` does not survive exec.
* `dumpable` is NOT pinned (D2129): `begin_new_exec` (fs/exec.c:1210-1215) sets
  `SUID_DUMP_USER` only when the
  executable is readable by the caller (`would_dump`, fs/exec.c:1293-1299, else
  `BINPRM_FLAGS_ENFORCE_NONDUMP`) and euid = uid, egid = gid; otherwise it takes the
  `suid_dumpable` sysctl. So `dumpable = true` is a deployment fact (v1's executable readable and
  not setuid/setgid), an evidenced fact of the v1 deployment D (D2129), not an exec law; likewise
  `seccompFilters = []` at launch.
* signal actions (D2150): `begin_new_exec` calls `flush_signal_handlers(me, 0)` (fs/exec.c:1244),
  which for every action sets the handler to `SIG_DFL` unless it is `SIG_IGN`, and clears
  `sa_flags`, `sa_mask` and `sa_restorer` (kernel/signal.c:519-534; arm64 defines `SA_RESTORER`,
  so `__ARCH_HAS_SA_RESTORER`, include/uapi/asm-generic/signal.h:71). Which signals are
  `SIG_IGN` is inherited, so it is the deployment's (`Standard.LaunchCfgK`), not pinned here.
The seccomp filters, `noNewPrivs` and the signal mask survive exec and stay unpinned.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
open IsaWitness.Std (State)
set_option autoImplicit false

/-- The user registers `execve` leaves: everything zero except PC and SP. -/
def LaunchRegs (r : UserRegs) (auxv : List (Nat × BitVec 64)) : Prop :=
  (∀ j, r.gpr j = 0#64) ∧ (∀ j, r.vlow j = 0#128) ∧ r.fpControl = 0#64 ∧ r.fpStatus = 0#64 ∧
    r.tlsRW = 0#64 ∧ r.tlsRO = 0#64 ∧ r.n = 0#1 ∧ r.z = 0#1 ∧ r.c = 0#1 ∧ r.v = 0#1 ∧
    r.sp.toNat % 16 = 0 ∧ r.dit = 0#1 ∧
    ((7, 0#64) ∈ auxv → (9, r.pc) ∈ auxv)

/-- The kernel state `execve` leaves for thread `tid`. It doesn't say how the record of the mappings looks
at tagged addresses: `regions`, `stored`, `lazyFree` and `stackReserve` are meant under every top byte (see
`LinuxK.regions`). Such a record can always be chosen. One with the plain addresses only fits here, too, but
then no `mprotect` of a page from the start fits its row. -/
def LaunchK (k : LinuxK) (tid : Nat) : Prop :=
  k.threads = [tid] ∧ k.written k.stdoutObj = [] ∧ k.written k.stderrObj = [] ∧
    (∃ d, k.fds 1 = some d ∧ d.obj = k.stdoutObj) ∧ (∃ d, k.fds 2 = some d ∧ d.obj = k.stderrObj) ∧
    k.brk = k.startBrk ∧ k.startBrk % pageSize = 0 ∧
    AuxvComplete k.auxv ∧ (6, 4096#64) ∈ k.auxv ∧
    (∀ va, k.stackReserve va → k.regions va = some ⟨dataPerms, .anon⟩) ∧
    k.mlockedAll = false ∧
    (∀ n, 1 ≤ n → n ≤ 64 →
      ((k.sig.action n).handler = sigDfl ∨ (k.sig.action n).handler = sigIgn) ∧
      (k.sig.action n).flags = 0#64 ∧ (k.sig.action n).mask = 0#64 ∧
      (k.sig.action n).restorer = 0#64)

def linuxLaunch : LaunchSpec LinuxK Nat where
  init := fun s k tid => LaunchRegs (userRegs s) k.auxv ∧ LaunchK k tid ∧ ResumeBase s ∧
    s.regs.PSTATE.BTYPE = 0#2 ∧ s.regs.PSTATE.DIT = 0#1 ∧ (s.regs.PSTATE.SSBS = 0#1 ∨ s.regs.PSTATE.SSBS = 1#1) ∧
    pacKeysOf s = k.pacKeys tid
  auxv := LinuxK.auxv
  launchDit := 0#1
  launchSsbs := fun b => b = 0#1 ∨ b = 1#1

end OSWitness.Linux
end
