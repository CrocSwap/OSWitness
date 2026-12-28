/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.RestartDefs
/-!
# Linux continuation of an interrupted call (C4 `RestartKind`, B4)

`arch/arm64/kernel/signal.c:1626` `arch_do_signal_or_restart`. A call that returns `-ERESTARTSYS`,
`-ERESTARTNOINTR`, `-ERESTARTNOHAND` or `-ERESTART_RESTARTBLOCK` is first set up to restart
(X0 = `orig_x0`, PC back on the `SVC`, `:1651-1656`). If a signal is then delivered to a handler
(`get_signal`), the restart is reverted to `-EINTR` (PC after the `SVC`) for `ERESTARTNOHAND`,
`ERESTART_RESTARTBLOCK`, and `ERESTARTSYS` without `SA_RESTART` (`:1668-1675`). With no handler
delivery the call restarts, and `ERESTART_RESTARTBLOCK` restarts as `restart_syscall` (X8 = 128,
`setup_restart_syscall`, `:1577`, `:1684-1686`).

`restartUser kind handler u`: the user side the interrupted call continues from, where `u` is the
user side at the `SVC` (X0 = the first argument) and `handler` the action of the signal delivered
to a handler, if one is. This is the rule the re-freeze (D1596 item 6) can state for
`CallResult.restart`; the current spine allows both outcomes for every kind.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- `ERESTARTNOINTR` always restarts the same call. -/
theorem noIntr_restarts (h : Option Disposition) (u : UserSide) :
    restartUser .restartNoIntr h u = svcRewound u := by
  cases h <;> rfl

/-- With a handler and no `SA_RESTART`, `ERESTARTSYS` returns `EINTR`. -/
theorem restartSys_eintr (d : Disposition) (u : UserSide)
    (h : d.flags &&& 0x10000000#64 = 0#64) :
    restartUser .restartSys (some d) u = eintrUser u := by
  simp [restartUser, restartUser.hasRestart, h]

/-- With no handler, `ERESTART_RESTARTBLOCK` sets X8 to `nrRestartSyscall` (the spine's `rewound` keeps X8). -/
theorem restartBlock_sets_x8 (u : UserSide) :
    ((restartUser .restartBlock none u).regs.gpr ⟨8, by omega⟩) = BitVec.ofNat 64 nrRestartSyscall := rfl

end OSWitness.Linux
end
