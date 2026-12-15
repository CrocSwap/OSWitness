# B7 Observation: what the OS contributes to constant-time observations (design, D1622)

Lane B7 (surge-program-a), design first per Rule 7. Base: OSWitness main 80cf36d (spine lock after D1620).
Owned files: `Contract/Family/Observation*`, `Linux/Observation*`, `docs/B7-*`.
This document adds no premise and changes no spine file.

The CT levels follow the 2026-12-15 CT leak audit (`ct-leak-audit-2026-12-15.md`):
- CT0: the observable trace (control flow, addresses, events) is independent of secrets.
- CT1: secret-dependent data goes only through data-independent-timing instructions with PSTATE.DIT = 1.
- CT2: exact write footprints.

B7 supplies the OS half of each. Every proof above OSWitness that crosses a kernel event can then cite one
family instead of unfolding the call table.

## 1. The observer at the user boundary

A CT observer sees the program only through its user-visible views (`Machine/Views.lean`), so the kernel's
observable contribution at each event is what changes in those views. The OS-boundary observation of one
kernel event is `ObsK`, defined additively over the spine's existing `CallResult`/`EventOutcome`:

| Event (spine) | Observed | Source of the fact |
|---|---|---|
| SVC entry | number X8, argument registers X0-X5 (the thread's own registers; already in the CT0 trace) | `Event.lean` call case; `CallInput.args` |
| `done e u'` | `e.ret` (X0), the addresses of `e.writes`, the bytes written there, `e.mapEdits` | `Effects.lean:92-94` frame rule |
| `block key` | that the thread parked, and its key | `Event.lean:124` |
| `restart kind ws u'` | the restart kind, `ws` and its bytes, rewind vs EINTR | `Event.lean:125-129` (D1596 (6)) |
| fault (sync) | class (resolved / emulated / unresolved), fault address and ESR, the emulated value | `Family/Faults.lean`, `Event.lean` fault case |
| signal delivery | signal number, frame address and contents, handler PC/registers | `Linux/SigFrame.lean:142-160` (B4) |
| sigreturn | the restored user side | `Event.lean:132` (D1598) |
| exit / terminal | the termination (exit code, killed-by) | `Family/Exits.lean` |

Outside the view, per the 12-04 layer model (timing belongs to the physical layer, not to an OSWitness event):
- when interrupts, preemption and migration happen: `AsyncEvent` is silent (`Event.lean:168-178`), changing
  only residency and rseq (`Linux/Faults.lean:94-96`, `Contract/Rseq.lean:26`);
- page residency and in-call fault-in (residency changes are allowed by `MemConfinedRes`/`MapConfinedRes`, and
  no view shows them);
- scheduling order between threads (`SwitchFrom`);
- the time any call takes (CLOCK_* values are opaque bytes in B2's `queryRow`).

Caveat to state in the family doc: residency and fault timing are a controlled channel. A secret-dependent
access pattern can show through page-fault timing. B7 states CT0 relative to this view, so that channel is a
physical-layer (12-04) obligation, not an OS one.

## 2. Kernel noninterference

Claim: two runs whose kernel-relevant inputs agree (same call number and args, same `K`, same registers and
map, and the same user bytes inside the row's declared reads) have the same set of kernel outcomes on
everything `ObsK` shows. Secret user bytes outside the declared reads cannot influence the outcome.

How it follows: the spine law `RowReadsDeclared` (`Laws.lean`, `SameOutside` at :109-111, law at :116-123)
says that for `SameOutside (readsOf n args) i i'`, every result of `row i` has a matching result of `row i'`:
- `done`: the same `e` (ret, writes, mapEdits, K'), with equal bytes in every written buffer;
- `block`: the same key;
- `restart`: the same `ws` and bytes;
- `terminal`: the same termination.

`SameOutside` is symmetric, so the two outcome sets are equal under `ObsK`. That is possibilistic
noninterference for the call rows, derived with no new premise. It holds for all three call cases plus
`terminal`. `readsOf`/`writesOf` depend only on args (`RowWritesDeclared`, `Laws.lean:105-107`), so the read
and write footprints are public whenever the args are.

Gaps, which are design decisions:
- (a) `SameOutside` requires `i'.k = i.k`. A secret on a page that is non-resident at the call sits in
  `K.stored` (via `space.content`), so two secret-differing runs do not satisfy `SameOutside`. Fix, additive in
  `Linux/Observation`: define `SameOutsideK` relating `K` up to `stored`/`lazyFree` outside the reads, and prove
  NI per Linux row family (B2 rows read user memory only through `space.content` at declared buffers). No
  spine change: it is a Linux-instance theorem.
- (b) The noninterference is possibilistic: rows are relations, so the claim is about outcome sets. That the
  real kernel's choice is secret-independent is the existing A-F7b ledger evidence (the kernel reads only
  declared buffers), not a new premise. State this in the family doc.
- (c) Signal delivery, sigreturn and faults are not rows. Their outcomes depend on registers, `K` and the
  frame/stack memory (public when sp and altstack are public). B7 states those per event, as determinism
  lemmas over the B4 definitions.

## 3. DIT and SSBS preservation

The views already carry them: `UserRegs.dit`/`ssbs` (`Machine/Views.lean:26-36`, A-F3). Their Linux behaviour:

| Path | Spine/B4 statement | Kernel source (7.0.0-1019) | GB10 measurement |
|---|---|---|---|
| syscall return | the frame rule keeps every register except X0 (`Ret.regs`, `Effects.lean:45,92`) | `kernel_entry` sets kernel DIT=1 (`entry.S:199`); the user value comes back from SPSR on eret | preserved, 4/4 combinations |
| restart | `u'.regs = u.regs` (`Event.lean:125`) | same | n/a (same path) |
| IRQ / preemption / migration | silent: `RseqUpdate` keeps the registers apart from an rseq abort's PC (`Rseq.lean:26`) | same entry/exit; `ssbs_thread_switch` returns early when every CPU has SSBS (`process.c:547-563`) | preserved over a 0.3 s busy loop and a 20 ms sleep, on both X925 (cpu 18) and A725 (cpu 0) |
| fault → handler | handler entry: `u'.regs = {u.regs with gpr, sp, pc}`, so DIT/SSBS are inherited (`SigFrame.lean:152`) | `setup_return` changes only BTYPE, TCO, ZA/SM (`signal.c:1512-1527`) | handler sees the thread's DIT/SSBS (SIGSEGV) |
| signal → handler | same | same | handler sees the thread's DIT/SSBS (SIGUSR1) |
| sigreturn | restored from the frame's saved pstate (`PstateSaved`, `SigFrame.lean:111-116`, D1598) | `restore_sigframe` reads `pstate` (`signal.c:1030`); `valid_native_regs` clears only RES0 bits, not 24 or 12 (`ptrace.c:2460-2500`) | restores the saved values even when the handler flipped both |

Measurements: `docs/B7-ditprobe.c` and `docs/B7-ditprobe.out` (GB10, `taskset -c 18` and `-c 0`).
Signal rule for DIT: **the handler runs with the interrupted thread's DIT** (and SSBS), and sigreturn
restores the frame's values. A CT1 proof therefore keeps DIT=1 across handlers with no OS work, and a handler
that clears DIT does not leak that change past sigreturn, unless it edits the frame's pstate on purpose.

SSBS-specific findings:
- seccomp: `seccomp(SET_MODE_FILTER)` without `SPEC_ALLOW` calls `arch_seccomp_spec_mitigate`
  (`kernel/seccomp.c:460-461`). arm64 defines none, so the generic no-op runs, and the signer's seal leaves SSBS
  unchanged. Measured: caller and peer thread keep SSBS=1, and the speculation state stays 0x3
  (`docs/B7-seccompssbs.c/.out`).
- **Finding F-B7-1:** `prctl(PR_SET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS, …)` rewrites the task's SSBS in
  `pt_regs` (`proton-pack.c:749` → `spectre_v4_enable_task_mitigation` → `__update_pstate_ssbs`). A done
  result cannot express this: the spine frame rule fixes every register but X0. So `PrctlOther` is wrong for
  that option. It is not on the v1 path (the census prctl options are 4/38/41/56, DESIGN §7 v1 conditions), so
  v1 is unaffected. In general, either the deployment excludes it (current state), or the spine frame would
  need a "PSTATE.SSBS may change" disjunct, which is a spine change for Doug. **No v1 action; flagged.**
- Deployment dependency: preservation across context switch relies on the `ARM64_SSBS` cap (every CPU
  implements SSBS: X925 and A725 both do). On a heterogeneous system without it,
  `spectre_v4_enable_task_mitigation` forces SSBS from the mitigation state (`process.c:547-563`). The B7
  Linux theorem takes this as a named deployment condition (GB10 evidence: the measurement plus
  `/sys/.../spec_store_bypass` = "disabled via prctl").

## 4. CT2, the OS half: kernel writes confined to declared writes

Already in the spine. B7 only re-exports it for CT2 users:
- done: `MemConfinedRes e.writes` (`Effects.lean:78-79,92-94`) and content kept outside writes and map
  edits (`Event.lean:121-123`);
- restart: `MemConfinedRes ws` and content kept outside `ws` (`Event.lean:125-127`);
- write sets are argument-determined: `RowWritesDeclared` (`Laws.lean:105-107`);
- signal delivery writes only the frame (`FrameWritten`, `SigFrame.lean:148-150`; F11 `frameFailWrites`);
- silent events write only rseq kernel fields (`RseqUpdate`, `Rseq.lean:30`);
- B2 rows declare exact buffers (`outRead`/`keepRow`/`queryRow`), and the positive witnesses
  (`Linux/Calls/B2Witness.lean`) show those footprints are not over-tight.

Lower bound (for exact CT2): rows declare an upper bound. An exact footprint (the kernel writes all of the
buffer) is a per-row Linux fact. B7 can state it for the v1 rows that copy fixed structs (stat 128,
timespec 16, …) as a `Linux/Observation` theorem; the rest stay upper bounds.

## 5. Placement: additive family or spine?

| Item | Placement | Spine change? |
|---|---|---|
| 1 `ObsK` observation function and the view table | `Contract/Family/Observation.lean` (defs over `CallResult`/`EventOutcome`) | no |
| 2 NI for rows (possibilistic) | `Contract/Family/Observation.lean`, a theorem from `RowReadsDeclared` | no |
| 2a NI with non-resident secrets (`SameOutsideK`) | `Linux/Observation.lean`, per Linux row family | no |
| 2c determinism of delivery/sigreturn/faults | `Linux/Observation.lean` over B4/B3 definitions | no |
| 3 DIT/SSBS preserved (syscall, restart, silent, handler entry, sigreturn) | `Contract/Family/Observation.lean` (syscall/restart, generic) plus `Linux/ObservationDit.lean` (silent/handler/sigreturn) | no |
| 3 F-B7-1 (prctl SSBS) | v1 excluded by DESIGN §7; general fix needs a frame disjunct | **yes, if wanted: Doug** |
| 4 CT2 OS half | `Contract/Family/Observation.lean` re-export plus exact-footprint lemmas in `Linux/Observation.lean` | no |

Nothing on the v1 path needs a spine field. F-B7-1 is the only spine-level question, and it matters only
outside v1.

## Plan after boss approval

1. Write `Contract/Family/Observation.lean`: `ObsK`, `rows_noninterference` (from `RowReadsDeclared`),
   `call_keeps_dit_ssbs` and `restart_keeps_dit_ssbs`, `kernel_writes_confined`. Add negatives (an outcome
   that changes DIT is rejected) and positive witnesses (a CT1 run that issues `write` keeps DIT=1). Size:
   about 10-15 theorems.
2. Write `Linux/Observation*.lean`: `SameOutsideK` NI for B2 rows, DIT/SSBS on silent, handler-entry and
   sigreturn events, the `ARM64_SSBS` deployment condition, and the fixed-struct exact footprints.
3. Ledger rows via runtime-arch; burn-3 review.
