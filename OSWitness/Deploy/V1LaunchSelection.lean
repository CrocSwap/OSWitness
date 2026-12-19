/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.V1Defs

public section
namespace OSWitness.Deploy.V1
open OSWitness.Contract
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Both the command bytes and every state-dependent footprint matter.
The launcher reads back process settings. The caller supplies the footprint. -/
theorem v1LaunchCfg_eq_iff (path path' : List UInt8) (fp fp' : State → List Buffer) :
    v1LaunchCfg path fp = v1LaunchCfg path' fp' ↔
      path = path' ∧ ∀ s, fp s = fp' s := by
  constructor
  · intro h
    have args : [path] = [path'] := congrArg LaunchConfig.argv h
    exact ⟨(List.cons.inj args).1, fun s => congrArg (fun cfg => cfg.footprint0 s) h⟩
  · rintro ⟨rfl, h⟩
    rw [funext h]

theorem v1Deploy_launchCfg_iff (O : OSContract) (path fp chip agree mt runs)
    (path' : List UInt8) (fp' : State → List Buffer) :
    (v1Deploy O path fp chip agree mt runs).launchCfg = v1LaunchCfg path' fp' ↔
      path = path' ∧ ∀ s, fp s = fp' s :=
  v1LaunchCfg_eq_iff path path' fp fp'

theorem v1LaunchCfg_distinct_footprint (path : List UInt8) (s : State) (b : Buffer) :
    v1LaunchCfg path (fun _ => [b]) ≠ v1LaunchCfg path (fun _ => []) := by
  intro h
  exact List.cons_ne_nil _ _ (((v1LaunchCfg_eq_iff _ _ _ _).mp h).2 s)

/-- The launcher also accepts modes outside v1. Extra arguments and
inherited descriptors each rule out this exact configuration. -/
theorem v1LaunchCfg_extra (cfg : LaunchConfig) (path arg : List UInt8)
    (fd : Nat) (fp : State → List Buffer)
    (extra : cfg.argv = [path, arg] ∨ cfg.openFds = [0, 1, 2, fd]) :
    cfg ≠ v1LaunchCfg path fp := by
  rintro rfl
  rcases extra with args | fds
  · have bad : 1 = 2 := congrArg List.length args
    contradiction
  · have bad : 4 = 3 := congrArg List.length fds.symm
    contradiction

end OSWitness.Deploy.V1
end
