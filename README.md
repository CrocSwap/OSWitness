# OSWitness

General-purpose OS contract for AArch64 userland over [IsaWitness](https://github.com/CrocSwap/IsaWitness).
Design: [`docs/DESIGN.md`](docs/DESIGN.md). Layering: `OSWitness/{Machine,Chip,Contract,Deploy,Linux,Standard,DeployTies}` (strictly downward imports, enforced by `tools/gates.py`).

## Prerequisites

- **Lean 4 toolchain** (exact version in [`lean-toolchain`](lean-toolchain), currently `leanprover/lean4:v4.35.0`), installed via [`elan`](https://github.com/leanprover/elan):
  ```sh
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
  export PATH="$HOME/.elan/bin:$PATH"
  ```
- **Git**, **Python 3.10+**, and a C compiler (`cc`, used by the `SSB-MITIGATED` static-PIE self-test plant).

## Clone and Build

```sh
git clone https://github.com/CrocSwap/OSWitness.git
cd OSWitness
python3 -I tools/generate.py   # materializes host-dependent .lake/osw/OSWitness/Generated/* (requires GB10 deployment host)
lake build
```

`lake build` automatically fetches the pinned `IsaWitness` commit declared in `lakefile.toml` / `lake-manifest.json` from GitHub.

To build offline against a local mirror of `IsaWitness`, configure Git URL rewriting before running `lake build`:

```sh
git config --global url."/path/to/local/IsaWitness".insteadOf "https://github.com/CrocSwap/IsaWitness.git"
```

### Resource Expectations

- **RAM:** >= 16 GiB (each Lean job uses `-M12288`, 12 GiB cap).
- **Disk:** ~16 GiB (including `.lake/packages/IsaWitness` and build artifacts).
- **Build time:** ~2–5 min incremental (with `IsaWitness` already built); ~20–30 min cold on 20 cores (~45–60 min on 4 fast cores) including `IsaWitness`.

## Running the Gates

Run the full admission gate suite **after `lake build`** (the semantic check `G-exec` verifies built `.olean` files):

```sh
python3 tools/gates.py
```

This enforces:
- `G-dep`: pinned `IsaWitness` dependency and zombie-import check against the pinned git tree.
- `G-vocab` / `G-layer`: no banned names/axioms/opaques; strictly downward layer imports.
- `G-ledger` / `G-spine`: trusted-premise ledger and spine structure.
- `G-exec`: Lean semantic check over built `.olean`s.
- `G-deploylib`: deployment constraint registry, self-test plants, and `DeployTies/Ties.lean` drift check.
