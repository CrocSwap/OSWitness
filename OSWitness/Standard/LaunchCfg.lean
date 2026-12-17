/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Interface
public import OSWitness.Linux.Signals
/-!
# The launch configuration, read on the Linux launch record (D2129, D2132)

`LaunchConfig` is OS-generic data (Deploy) and Linux cannot import Deploy (G-layer), so the link lives
in Standard; `LaunchCfgK` links its per-exec deployment facts to the launch
kernel record: the dumpable state, the inherited seccomp filters, the main thread's blocked set and
the ignored signals. Unlike `LaunchK`'s fields these are not exec laws (`dumpable` depends on the
executable and the ids; filters, the blocked set and `SIG_IGN` dispositions survive exec,
kernel/signal.c `flush_signal_handlers` resets only handled signals), so they are the deployment's
to state and evidence. The other `LaunchConfig` fields (argv, env, fds, rlimits) are not linked.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard
open OSWitness.Deploy OSWitness.Linux
set_option autoImplicit false

/-- The launch kernel record carries the configuration's dumpable state, inherited filters, the
blocked set of thread `tid` and the ignored signals (signal `n` is bit `n - 1`). -/
def LaunchCfgK (cfg : LaunchConfig) (k : LinuxK) (tid : Nat) : Prop :=
  k.dumpable = cfg.dumpable0 ∧ k.seccompFilters = cfg.filters0 ∧
    k.sig.blocked tid = cfg.inheritedMask ∧
    ∀ n, 1 ≤ n → n ≤ 64 →
      ((k.sig.action n).handler = sigIgn ↔ cfg.inheritedIgnored.getLsbD (n - 1) = true)

end OSWitness.Standard
end
