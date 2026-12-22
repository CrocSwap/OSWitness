# SPDX-License-Identifier: Apache-2.0
"""D3338 fixed typed applications, witnesses and rejection cases."""
# Registry strings never supply Lean syntax. A reviewed target and a unique
# application are selected together, including the two uses of Matches.
RESIDENCY = {
    "R1-COMPACT": ("compactionOK", "compact", "1"),
    "R1-NUMABAL": ("numaOK", "numa", "2.1"),
    "R1-KSM": ("ksmOK", "ksm", "2.2.1"),
    "R1-HOTPLUG": ("hotplugOK", "hotplug", "2.2.2"),
}
TARGETS = {
    **{"entry:" + cid: "DeploymentConstraints." + fn
       for cid, (fn, _, _) in RESIDENCY.items()},
    "entry:IDVIEW": "PlatformSelection.idViewOK",
    "entry:VHE": "VheProfile.hostOK",
    "entry:NOFWFIRST": "FirmwareInventory.noFwFirst",
    "entry:LAUNCHCFG": "Standard.LaunchChecks",
    "field:launchCfg": "Standard.LaunchChecks.selected",
    "field:placement": "PlatformSelection.Matches",
    "field:chip": "PlatformSelection.Matches",
    "field:agree": "PlatformSelection.Matches.view",
    "field:envEffects": "EffectSelection.exactEffects",
    "field:envNamed": "EffectSelection.named",
    "field:excludedKills": "EffectSelection.kills",
    "field:maintains": "EffectSelection.resume",
}
TARGETS = {k: ("OSWitness." if v.startswith("Standard.") else "OSWitness.Deploy.") + v
           for k, v in TARGETS.items()}


IMPORTS = """import OSWitness.Deploy.ResidencyExamples
import OSWitness.Deploy.PlatformExamples
import OSWitness.Standard.V1LaunchChecks
import OSWitness.Deploy.V1EffectSelection
"""
HEADER = """
namespace TypedBindings
open OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Chip
open OSWitness.Deploy.PlatformExamples OSWitness.Deploy.ResidencyExamples
open IsaWitness.Std (State)
variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  (d : DeploymentConstraints (linuxOS vvar vdso fa)) (p : PlatformSelection)
  (boot : VheProfile) (reports : PlatformLayers PlatformReport)
  (a : LaunchSelection) (r : LaunchReadback) (s : State) (k : LinuxK) (tid : Nat)
  (effects : LinuxK → Nat → UserSide → LinuxK → UserSide → Prop) (approved : List Signal)

-- A single conditional obligation. External selectors, evidence provenance
-- and physical execution are not supplied by this check.
example (os : LinuxEndpointChecks d p boot reports)
    (launch : LaunchChecks d a r s k tid) (env : EffectSelection d p effects approved) :
    d.compactionOK ∧ d.numaOK ∧ d.ksmOK ∧ d.hotplugOK ∧
    p.idViewOK d reports ∧ boot.hostOK (reports.map PlatformReport.vhe) ∧
    FirmwareInventory.noFwFirst (reports.map PlatformReport.firmware) ∧
    reports.SameLayers d.memory.residency ∧
    (r.Matches a ∧ LaunchEvidence vvar vdso fa d r.inputs s k tid) ∧
    d.launchCfg = a.config ∧ PlacementMatches d.placement p.cpus p.isolated ∧
    ChipMatchesOn d.chip p.reference p.cpus ∧
    (∀ c t, c ∈ d.placement.cpus → d.chip.onCore c t → idViewOf t = p.expected) ∧
    d.envEffects = effects ∧ NamedEffects (linuxOS vvar vdso fa) effects ∧
    KillExclusionsBacked (linuxOS vvar vdso fa).exits approved d.excludedKills ∧
    ResumeMaintains (linuxOS vvar vdso fa).resumeInv d.observers p.reference p.cpus :=
  ⟨os.compact, os.numa, os.ksm, os.hotplug, os.idView, os.vhe, os.noFwFirst, os.aligned,
   ⟨launch.report, launch.evidence⟩, launch.selected, env.platform.1, env.platform.2.1,
   fun _ _ mem here => env.platform.view mem here, env.exactEffects, env.named, env.kills, env.resume⟩
"""

CASES = {
    "entry:IDVIEW": """example (cpu : Nat) (iso : Bool) (cpus : d.placement.cpus = [cpu])
    (isolation : d.placement.isolated = iso) (here : d.chip.onCore cpu s) :=
  selection_sat d cpu iso cpus isolation s here
example (sweep : IdViewSweep) :
    ¬ p.idViewOK d (.native { ids := some ⟨sweep, {sweep with rows := []}⟩ }) := by
  rintro ⟨_, rows, eq, ok⟩
  cases Option.some.inj eq
  exact missing_exit p sweep ok""",
    "entry:VHE": """example := vhe_sat
example : ¬ boot.hostOK (.guest (.sampled host host) .unknown) :=
  guest_cannot_supply_host boot""",
    "entry:NOFWFIRST": """example := firmware_sat
example : ¬ FirmwareInventory.noFwFirst (.guest (.sampled census census) .unknown) :=
  firmware_guest_hidden_host""",
    "entry:LAUNCHCFG": """example := @v1LaunchChecks
example (bad : r.plantHook = true) : ¬ LaunchChecks d a r s k tid :=
  fun h => LaunchReadback.reject_plant bad h.report""",
    "field:launchCfg": """example (h : LaunchChecks d a r s k tid) : d.launchCfg = a.config := h.selected
example (bad : d.launchCfg.footprint0 s ≠ a.config.footprint0 s) :
    ¬ LaunchChecks d a r s k tid := LaunchChecks.reject_footprint bad""",
    "field:placement": """example (h : p.Matches d) : PlacementMatches d.placement p.cpus p.isolated := h.1
example (bad : d.placement.isolated ≠ p.isolated) : ¬ p.Matches d :=
  fun h => bad h.1.2.2""",
    "field:chip": """example (h : p.Matches d) : ChipMatchesOn d.chip p.reference p.cpus := h.2.1
example (c : Nat) (mem : c ∈ p.cpus) (empty : ¬ ∃ t, d.chip.onCore c t) :
    ¬ p.Matches d := fun h => empty (h.2.1.2 c mem).1""",
    "field:agree": """example (h : p.Matches d) (c : Nat) (mem : c ∈ d.placement.cpus)
    (here : d.chip.onCore c s) : idViewOf s = p.expected := h.view mem here
example (bad : ¬ p.reference.AgreeOn p.cpus) : ¬ p.Matches d :=
  selection_rejects_disagreement bad""",
    "field:envEffects": """example (h : EffectSelection d p effects approved) : d.envEffects = effects :=
  h.exactEffects
example (bad : d.envEffects ≠ effects) : ¬ EffectSelection d p effects approved :=
  fun h => bad h.exactEffects""",
    "field:envNamed": """example (h : EffectSelection d p effects approved) :
    NamedEffects (linuxOS vvar vdso fa) effects := h.named
example (u : UserSide) : ¬ EffectSelection d p
    (fun a _ x b y => b = a ∧ y.mem = x.mem ∧ y.map = x.map) approved :=
  EffectSelection.reject_unnamed k tid u""",
    "field:excludedKills": """example (h : EffectSelection d p effects approved) :
    KillExclusionsBacked (linuxOS vvar vdso fa).exits approved d.excludedKills := h.kills
example (sig : Signal) (excluded : sig ∈ d.excludedKills) (missing : sig ∉ approved) :
    ¬ EffectSelection d p effects approved := EffectSelection.reject_unapproved excluded missing""",
    "field:maintains": """example (h : EffectSelection d p effects approved) :
    ResumeMaintains (linuxOS vvar vdso fa).resumeInv d.observers p.reference p.cpus := h.resume
example (c : Nat) (inv : (linuxOS vvar vdso fa).resumeInv s k tid)
    (quiet : d.observers.Quiet s) (mem : c ∈ p.cpus) (here : p.reference.onCore c s)
    (off : IsaWitness.Std.Cycle.ModelEmulatorOff s) (step : s.regs.PSTATE.SS = 1#1) :
    ¬ EffectSelection d p effects approved :=
  EffectSelection.reject_step inv quiet mem here off step""",
}
for cid, (fn, _, pos) in RESIDENCY.items():
    CASES["entry:" + cid] = f"""example :
    ({{ d with memory := {{ d.memory with residency := .native clean }} }} :
      DeploymentConstraints (linuxOS vvar vdso fa)).{fn} :=
  (deployment_accepts d).{pos}
example :
    ¬ ({{ d with memory := {{ d.memory with residency := .guest clean {{}} }} }} :
      DeploymentConstraints (linuxOS vvar vdso fa)).{fn} :=
  (deployment_rejects_unknown_host d).{pos}"""


def obligations():
    if CASES.keys() != TARGETS.keys():
        raise ValueError("case inventory")
    blocks = [f"-- {key} {target}\n{CASES[key]}" for key, target in TARGETS.items()]
    return HEADER + "\n" + "\n\n".join(blocks) + "\nend TypedBindings\n"
