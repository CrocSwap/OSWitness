# Phase B close-out (v1), for Doug

Main `094e38f` (spine lock `289f7cb3`, D1678; families frozen D1667). Build OK, gates 7/7. Every theorem
below depends only on `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no axiom, no
`opaque`, no `native_decide` and no `bv_decide`.

## What is proved

| Theorem | File | Statement |
|---|---|---|
| `Standard.seqViewSound` | `Standard/V1SeqViewProof.lean` | `SeqViewSound O real D tidOf main` for every contract `O` and deployment `D`. Under `ExecSingleThread` and `Trust`, every execution `x` with `D.Executes x` has a v1 sequential view (`SeqViewV1`). |
| `Standard.v1SeqView_linux` | same | the same at the real instance: `linuxOS vvar vdso fa`, `v1Deploy`, `tidOf = id` |
| `Standard.seqViewV1_resume_linux` | `Standard/V1SeqView.lean` | consumer: every resume in the view satisfies `linuxResumeInv` (EL0, AArch64, single-step clear, mappings in the region set, the thread's own PAC keys) |
| `Linux.linuxOS_laws` | `Linux/OSLaws.lean` | `(linuxOS vvar vdso fa).Laws`, all 26 fields, with no hypotheses |
| `Contract.resumesNamed_holds` | `Contract/Resume.lean` | every contract's events resume only in a state that satisfies `resumeInv` (R1) |

**`SeqViewV1`** (`Standard/Statements.lean`, spine) is stated over model states `ys` whose user sides
equal the execution's states (`(x.states main).map userSide`).
- The kernel states start at a launch state (`LaunchK`). Step 0 starts from `x.start`'s registers and
  `x.init`'s memory.
- Each own step is a chain of named environment effects (each keeps the registers), then one EL0 Sail
  cycle, or one kernel event that resumes or blocks the thread.
- After the last own step, the trailing environment effects end in a kernel state whose `Output` is
  `x.output`.

**Who proved the laws.**
- B6 (sve-v): resume, launch, rows, `Inv*`, `KernelRegionsVvar`.
- B3 (sve-c): `FaultsByRegion`, `StepsKeepOutput`, `ResidencyFrame`.
- B2 (surge): `CallsFramed`, `RegionsFramed`, `RowsKeepOutput`.
- B5 (sve-byte): 8 laws, including the ones taken over from the stopped pipeline lane.

## Trusted premises (the only link to hardware; `Linux/Ledger/premises.tsv`)

1. **`Trust D main`** (D1583): every execution satisfies `SeqAArch64`. One sequential run reproduces it:
   whole Sail cycles of the one thread; each kernel event as one atomic `KernelStep`; each environment
   effect as one atomic `EnvAtomicStep`, at the kernel's write granularity. It matches on user sides,
   and the final output equals the execution's. D1678 made it stronger by two claims, both true by
   definition of the environment agent, and weakened nothing:
   - G1: no ISA cycle is an environment step (`SCRun`);
   - G2: an environment step writes none of the thread's registers (`EnvAtomicStep`).
2. **`ExecSingleThread D main`** (D1585): every execution is single-threaded. For signer P2
   (`07fea54d…bbadf`, D1662) this holds by construction:
   - libuv's initializer is wrapped to a no-op;
   - no Task/Promise creator is reachable in the sound static call graph (data-referenced functions
     are roots; burn-3 check);
   - 1 task in 10/10 measured runs (m14).

The premise is stated for the contract's single `SailReal` oracle (`real`), not for every oracle
(DESIGN A-F7b, point 1).

## Deployment conditions (DESIGN §7; documentation the ledger cites, not Lean fields)

- **Binary.** `signerSha256` = P2. It is rebuilt byte-exact from `specs/programs/v1-signer/07fea54d`
  (burn-3).
  - Open: Doug installs it under `/usr/local/libexec/armcert` (root).
- **Placement and observers.** The CPU set comes from `v1Placement`, with no observers.
  - `V1CpusHaveSsbs` holds: `ARM64_SSBS` is in every logged boot. The current boot's line has
    rotated out.
  - PAC IA stays enabled (prctl 60), and EPAN is on every CPU.
- **`[vdso]`.** `[vdso]` is not remapped (`vdsoBase`/sigtramp). The `[vvar]` condition was dropped:
  the kernel refuses to split it.
- **prctl options.**
  - Before the seal, only options 41, 4, 38 and 56.
  - After the seal, prctl is outside the allowlist.
  - Only prctl 53 can change SSBS (S1).
- **Seccomp.** The v1 filter classifier `fa` is `signer_v1_filter.h`: allow for every call the census
  records after the seal. It is not written in Lean.

## Open items

- **v2 `PerThreadViewSound`** (`Drafts/DrfSc.lean`, not trusted). This is the multi-threaded
  per-thread view under the DRF-SC premise (`DrfScAArch64`), with `PeerWrite` rely. It keeps the old
  `RelyStar`/`ThreadView` shape (moved there by D1678). It needs a concrete two-thread witness for
  `runGuarantees_of_stacks` before any proof is accepted.
- **Oracle form.** All theorems are for one fixed `SailReal` oracle `real`. Whether the trusted
  premise should quantify over oracles, or name the GB10 oracle, is undecided.
- **ProfilePair** (IsaWitness, not OSWitness). This is the open two-run premise for the SPE/BRBE
  profiling calls (`SPEBranch`/`BRBEBranch`) on chips that implement SPE/BRBE. It is defined in
  IsaWitness `Forms/TwoRun/BranchProfile` and `Release/Export/TwoRunBranchProfile`. Discharging it
  needs a reads-frame for `StatisticalProfilingEnabled`/`BranchRecordAllowed`, estimated at 6-10 h. It
  affects the constant-time (CT) claims, not the v1 deployment theorem above.
- **`fa` in Lean.** Optional: a Lean `fa` would replace the documentation link from `linuxOS`'s
  filter classifier to `signer_v1_filter.h`.
- **Signer hardening** (burn-3, optional, for a later pin). Restore the `exit_group(3)` refusal
  wrapper on `pthread_create`. Single-threadedness would then be a construction fact independent of
  the call graph.
