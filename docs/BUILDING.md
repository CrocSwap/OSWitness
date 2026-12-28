# Building and checking OSWitness

The [README](../README.md) has the short version. This page covers the details.

## Read this first

A full build currently works only on an NVIDIA GB10 (DGX Spark) running the exact kernel we pinned. One step,
`tools/generate.py`, reads the processor's settings and a small piece of the running kernel, and stops if either differs
from what the proofs are about. We plan to separate that check from the build so that any machine can build OSWitness.

## What you need

- **[`elan`](https://github.com/leanprover/elan)**, which installs the Lean version in [`lean-toolchain`](../lean-toolchain):
  ```sh
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
  export PATH="$HOME/.elan/bin:$PATH"
  ```
- **Git**, **`curl`**, **Python 3.10 or later**, and a **C compiler** available as `cc`.
- **16 GB of memory** and **about 16 GB of disk**, including IsaWitness.

## Building

```sh
git clone https://github.com/CrocSwap/OSWitness.git
cd OSWitness
python3 -I tools/generate.py
lake build
```

`lake build` downloads the matching version of [IsaWitness](https://github.com/CrocSwap/IsaWitness) and builds it first.

On a 20-core GB10, allow about 45 minutes for IsaWitness. With that dependency already built,
the OSWitness v0.15 build took another 90 seconds on 15 cores. Allow more time on fewer cores.

To use a local copy of IsaWitness instead of downloading it:

```sh
git config --global url."/path/to/local/IsaWitness".insteadOf "https://github.com/CrocSwap/IsaWitness.git"
```

## Checking

After building:

```sh
python3 tools/gates.py
```

This confirms that the pinned IsaWitness is the one in use, that no forbidden shortcuts or extra axioms appear, that
layers depend on each other only in the allowed direction, that every assumption is recorded, and that the machine rules
and their test scripts still match.

## Checking a machine against the rules

The scripts in [`deploy/checks`](../deploy/checks) test whether a real machine meets the rules in
[`deploy/library.tsv`](../deploy/library.tsv). Some need administrator access, and some inspect system settings. Read a
script before you run it.

## Finding your way around

| Path | What's there |
|---|---|
| `OSWitness/Contract/` | The contract itself. **Start here** |
| `OSWitness/Linux/` | How Linux on Arm meets it, call by call |
| `OSWitness/Machine/`, `OSWitness/Chip/` | How the contract connects to IsaWitness and the chip |
| `OSWitness/Deploy/`, `OSWitness/Standard/` | Launch settings and machine rules |
| `deploy/` | The rules in plain English, and the scripts that test them |
| `docs/DESIGN.md` | Why it is organized this way |
