#!/usr/bin/env python3
"""OSWitness admission checks (DESIGN §2, D1542): G-dep, G-vocab, G-layer, G-ledger, G-spine (D1570), G-exec (E1, D1589).
G-lock (spine hash-lock, D1588) retired by Doug D2589.
Usage: python3 tools/gates.py [--root .] [--only NAME] ; exit 1 on any violation. Prints the cost of each."""
import argparse, collections, json, os, pwd, re, subprocess, sys, time

ISAWITNESS_PIN = "ca47f61b049d3bfde8adf37df1a7464bb8ba7079"
LAYERS = ["Machine", "Chip", "Contract", "Deploy", "Linux", "Standard", "DeployTies"]
# DESIGN §9: what each package may import inside OSWitness (strictly downward).
ALLOWED = {
    "DeployTies": {"Standard", "Deploy", "Contract", "Machine", "Chip"},
    "Machine": set(),
    "Chip": {"Machine"},
    "Contract": {"Machine", "Chip"},
    "Deploy": {"Contract", "Machine", "Chip"},
    "Linux": {"Contract", "Machine", "Chip"},
    "Standard": {"Deploy", "Linux", "Contract", "Machine", "Chip"},
}
# Packages that may import IsaWitness directly ("adapters over IsaWitness"): the rest see it through Machine.
ISA_DIRECT = {"Machine", "Chip", "Deploy", "Standard", "DeployTies"}
# G-vocab: exact names (not substrings: ELF program headers stay legal) and namespace components.
# IsaWitness's dependencies at ISAWITNESS_PIN, as they appear inherited in OSWitness's manifest.
INHERITED_PIN = {
    "IsaWitnessModel": {"type": "path", "dir": ".lake/packages/IsaWitness/model", "url": None, "rev": None},
    "IsaWitnessRuntime": {"type": "path", "dir": ".lake/packages/IsaWitness/model/runtime", "url": None, "rev": None},
}
BANNED_NAMES = {
    # idealized machine / IM
    "IM", "IMState", "IMCfg", "IMRel", "IdealMachine", "IdealizedMachine", "AbstractMachine",
    # flat memory
    "FlatState", "FlatMem", "FlatMemory", "flatMem", "flatState",
    # refinement / simulation
    "Refines", "refines", "Refinement", "refinement", "Simulates", "simulates", "Simulation",
    "simulation", "SimRel", "simRel", "simulate", "Simulate",
    # programs and recordings
    "Program", "ProgramInstance", "program", "Recording", "recording", "Tape", "Trace",
    # free choice of ownership (D1543: views are derived)
    "absOf", "Ownership",
    # archive abstraction names (burn-3 review of 2c119b9)
    "contentOf", "KAbs",
}
BANNED_NS = {"CertiFFI", "IM", "Refinement", "Simulation", "Program"}
BANNED_KEYWORDS = {"axiom", "opaque"}  # no axiom or opaque without Doug
# Trusted premises (named Props an instance must assume): each needs a ledger row. Doug D1548.
PREMISES = {"OSWitness.Deploy.ExecSingleThread", "OSWitness.Deploy.MemLink.CycleProj",
            "OSWitness.Deploy.MemLink.C2At", "OSWitness.Deploy.MemLink.HwISAC",
            "OSWitness.Deploy.MemLink.CovRange", "OSWitness.Deploy.MemLink.TrustLink",
            # Doug D2672 (2026-12-19): the step-based seal ledger (D2667), signed batch.
            "OSWitness.Standard.SealStep.AdequateShape", "OSWitness.Standard.SealStep.AdequateIsa",
            "OSWitness.Standard.SealStep.AdequateSail", "OSWitness.Standard.SealStep.AdequateKernel",
            "OSWitness.Standard.SealStep.AdequateObs", "OSWitness.Standard.SealStep.RealC2",
            "OSWitness.Standard.SealStep.RealTraceShape", "OSWitness.Standard.SealStep.ExecutesPaths",
            "OSWitness.Deploy.Trust", "OSWitness.Deploy.EndingCovers",
            "OSWitness.Standard.SealLink.EndLaws"}
# D2168/D2176: SeqAArch64 is derived (MemLink.trust_of_link), not trusted. Deploy.Trust (with
# EndingCovers) is a signed launch-domain premise again since D2672.
# The MemLink premises are trusted at ONE P, the deployment's recorded P (D-CYCLEPROJ;
# burn-3 MED-1): never forall P, never exists P.
EVIDENCE = {"source", "selftest", "measurement", "doc"}
VERDICTS = {"pending", "accepted", "rejected"}

DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|partial|unsafe|nonrec)\s+)*"
                  r"(def|abbrev|structure|class|inductive|theorem|lemma|instance|opaque|axiom|inductive)\s+([^\s:({\[]+)")
NS = re.compile(r"^namespace\s+(\S+)")
END = re.compile(r"^end(?:\s+(\S+))?\s*$")
IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)")

def lean_files(root):
    base = os.path.join(root, "OSWitness")
    for d, _, fs in os.walk(base):
        for f in fs:
            if f.endswith(".lean"):
                p = os.path.join(d, f)
                yield os.path.relpath(p, root), p

def strip_comments(text):
    text = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)

def layer_of(rel):
    parts = rel.split(os.sep)
    return parts[1] if len(parts) > 2 else None

def parse(root):
    out = []
    for rel, p in lean_files(root):
        src = strip_comments(open(p, encoding="utf-8").read())
        imports, decls, ns = [], [], []
        for line in src.splitlines():
            s = line.strip()
            m = IMPORT.match(s)
            if m: imports.append(m.group(1)); continue
            m = NS.match(s)
            if m: ns.append(m.group(1)); continue
            m = END.match(s)
            if m and ns and m.group(1) == ns[-1]: ns.pop(); continue
            m = DECL.match(s)
            if m:
                kind, name = m.groups()
                private = s.startswith("private") or " private " in s.split(kind)[0]
                full = ".".join(ns + [name]) if not name.startswith("_root_.") else name[7:]
                decls.append((kind, name, full, private, ".".join(ns)))
        out.append((rel, imports, decls))
    return out

def g_dep(root, files):
    v = []
    man = json.load(open(os.path.join(root, "lake-manifest.json")))
    direct = [p for p in man["packages"] if not p.get("inherited")]
    if [p["name"] for p in direct] != ["IsaWitness"]:
        v.append(f"direct dependencies {[p['name'] for p in direct]} != ['IsaWitness']")
    for p in direct:
        if p["name"] == "IsaWitness" and (p.get("type") != "git" or p.get("rev") != ISAWITNESS_PIN):
            v.append(f"IsaWitness not pinned at {ISAWITNESS_PIN}: {p.get('type')} {p.get('rev')}")
    # Inherited packages must be exactly IsaWitness's own dependencies at the pin. That list is pinned
    # here (from IsaWitness's lake-manifest.json at ISAWITNESS_PIN), so the gate never reads local
    # .lake state and gives the same answer in every checkout (D1568).
    inh = {p["name"]: {k: p.get(k) for k in ("type", "dir", "url", "rev")} for p in man["packages"] if p.get("inherited")}
    if len(inh) + len(direct) != len(man["packages"]): v.append("duplicate inherited package name in lake-manifest.json")
    if inh != INHERITED_PIN:
        v.append(f"inherited packages {inh} != pinned {INHERITED_PIN}")
    lf = open(os.path.join(root, "lakefile.toml")).read()
    if len(re.findall(r"^\[\[require\]\]", lf, flags=re.M)) != 1:
        v.append("lakefile.toml must have exactly one [[require]] (IsaWitness)")
    return v + zombie_imports(root, files)

def zombie_imports(root, files):
    """D2315 (Doug; burn-3 15:17Z): every `import IsaWitness.*` names a module whose .lean exists at
    ISAWITNESS_PIN. A sealed isaw store can carry the outputs of deleted modules (Lake never removes
    outputs), and an import of one would resolve against its stale olean where a cold build fails.
    Read from the git objects of the package checkout at the pin, so the answer depends only on the pin;
    fails closed when the pin is unreadable."""
    import subprocess
    r = subprocess.run(["git", "-C", os.path.join(root, ".lake", "packages", "IsaWitness"), "ls-tree", "-r",
                        "--name-only", ISAWITNESS_PIN], capture_output=True, text=True)
    if r.returncode:
        return [f"zombie-import check: cannot list IsaWitness at {ISAWITNESS_PIN[:12]} ({r.stderr.strip()[:100]})"]
    have = {f[:-len(".lean")].replace("/", ".") for f in r.stdout.splitlines() if f.endswith(".lean")}
    return [f"{rel}: imports {imp}, which has no source at ISAWITNESS_PIN {ISAWITNESS_PIN[:12]} "
            f"(a deleted module; only a stale olean could satisfy it)"
            for rel, imports, _ in files for imp in imports
            if (imp == "IsaWitness" or imp.startswith("IsaWitness.")) and imp not in have]

def g_vocab(root, files):
    v = []
    for rel, imports, decls in files:
        for i in imports:
            if i == "CertiFFI" or i.startswith("CertiFFI."):
                v.append(f"{rel}: import {i}")
        for kind, name, full, _, ns in decls:
            comps = full.split(".")
            if kind in BANNED_KEYWORDS:
                v.append(f"{rel}: {kind} {full}")
            if comps[-1] in BANNED_NAMES:
                v.append(f"{rel}: banned name {full}")
            for c in comps[:-1]:
                if c in BANNED_NS:
                    v.append(f"{rel}: {full} in banned namespace {c}")
    return v

# These exact build inputs are replayed independently of tracked source checks.
GENERATED_INPUTS = {
    "Chip": {"OSWitness.Generated.Profile"},
    "Linux": {"OSWitness.Generated.Vdso"},
}


def g_layer(root, files):
    v = []
    for rel, imports, _ in files:
        me = layer_of(rel)
        if me not in LAYERS:
            v.append(f"{rel}: not inside a package of DESIGN §9 ({LAYERS})"); continue
        for i in imports:
            if i.startswith("OSWitness."):
                tgt = i.split(".")[1]
                if i in GENERATED_INPUTS.get(me, ()):
                    continue
                if tgt != me and tgt not in ALLOWED[me]:
                    v.append(f"{rel}: {me} imports {i} ({tgt} is not below {me})")
            elif i.startswith("IsaWitness") or i in ("Sail", "ArmFull") or i.startswith(("Sail.", "ArmFull.")):
                if me not in ISA_DIRECT:
                    v.append(f"{rel}: {me} imports {i} directly (only {sorted(ISA_DIRECT)} may)")
            elif i not in ("Init", "Std") and not i.startswith(("Init.", "Std.", "Lean.")) and i != "Lean":
                v.append(f"{rel}: import {i} outside IsaWitness/OSWitness/core")
    return v

def g_ledger(root, files):
    v = []
    clauses = {full for rel, _, decls in files if layer_of(rel) == "Linux"
               for kind, name, full, private, _ in decls if not private and kind in ("def", "abbrev", "instance", "opaque")}
    defined = {full for _, _, decls in files for _, _, full, _, _ in decls}
    for p in sorted(PREMISES - defined): v.append(f"premise {p} is not defined")
    clauses |= PREMISES
    rows = {}
    ldir = os.path.join(root, "OSWitness", "Linux", "Ledger")
    for f in sorted(os.listdir(ldir)) if os.path.isdir(ldir) else []:
        if not f.endswith(".tsv"): continue
        lines = open(os.path.join(ldir, f), encoding="utf-8").read().splitlines()
        hdr = lines[0].split("\t") if lines else []
        want = ["clause", "kernel", "mechanism", "evidence", "verdict"]
        if hdr[:5] != want:
            v.append(f"Ledger/{f}: header {hdr[:5]} != {want}"); continue
        for n, line in enumerate(lines[1:], 2):
            c = line.split("\t")
            if len(c) < 5 or not all(c[:5]):
                v.append(f"Ledger/{f}:{n}: empty field"); continue
            if c[3] not in EVIDENCE: v.append(f"Ledger/{f}:{n}: evidence {c[3]} not in {sorted(EVIDENCE)}")
            if c[4] not in VERDICTS: v.append(f"Ledger/{f}:{n}: verdict {c[4]} not in {sorted(VERDICTS)}")
            rows[c[0]] = f"Ledger/{f}:{n}"
    for c in sorted(clauses - rows.keys()): v.append(f"clause {c} has no ledger row")
    for r in sorted(rows.keys() - clauses): v.append(f"{rows[r]}: row {r} names no Linux clause or premise")
    return v

SPINE_DIRS = ("Machine", "Chip", "Contract", "Deploy", "Standard")

def is_spine(rel):
    parts = rel.split(os.sep)
    # Contract/Family, and (Doug D1596) Deploy/V1* and Standard/V1*: the v1 instance files (lane B6).
    return len(parts) > 2 and parts[1] in SPINE_DIRS and not (parts[1] == "Contract" and parts[2] == "Family") \
        and not (parts[1] in ("Deploy", "Standard") and parts[2].startswith("V1"))

def g_spine(root, files):
    """Body lock (burn-3 S1, D1570): every def/abbrev a spine file names is defined in a spine file, so
    its body is under the spine hash-lock. Family files may hold structures/inductives (field types
    locked by Contract/SpineFields) and additional family laws the spine does not name."""
    v = []
    outside = {}
    for rel, _, decls in files:
        # Only the family files can be imported by the spine (G-layer keeps the instances out).
        parts = rel.split(os.sep)
        if is_spine(rel) or parts[1] not in SPINE_DIRS: continue
        for kind, name, full, private, _ in decls:
            if kind in ("def", "abbrev") and not private:
                outside.setdefault(full.split(".")[-1], []).append((full, rel))
    for rel, _, _ in files:
        if not is_spine(rel) or rel.endswith(os.path.join("Contract", "SpineFields.lean")): continue
        src = strip_comments(open(os.path.join(root, rel), encoding="utf-8").read())
        toks = set(re.findall(r"(?<![\w'])([A-Za-z_][\w']*)(?![\w'])", src))
        for t in sorted(toks & outside.keys()):
            for full, where in outside[t]:
                v.append(f"{rel} names {t}: {full} is defined outside the spine ({where})")
    return v

# Doug D2589: G-lock (the spine hash-lock, D1558/D1588, with the D1667 family and statement freezes) is retired.
# tools/spine.lock is archived at tools/archive/spine.lock.d1588; spine files change like any other file.

EXEC_OK = re.compile(r"(?<![\w.'])Executes\s*:=\s*Executes(?![\w'])")
EXEC_ANY = re.compile(r"(?<![\w.'])Executes\s*:=")
EXEC_CHECK_LEAN = r"""
/-
G-exec, semantic part (E1; burn-3 reviews of 79c69fe and 4f8679c). tools/gates.py writes, in a temp
directory, a file importing every built non-Drafts OSWitness module followed by this text, and runs
it with `lake env lean`.
(a) For every OSWitness constant whose type, under its binders, is a `DeploymentConstraints _`, the
    whnf of `(c xs).Executes` must be, up to eta, a binder (or the `Executes` of a binder).
(b) Trust wrappers: the three premises and, to a fixpoint, every OSWitness def whose value mentions
    a wrapper. In the TYPE of every OSWitness constant (theorems included) and the VALUE of every
    def or opaque, after beta-reducing each subterm, every application of a wrapper is unfolded
    (its value with the arguments, beta-reduced) and visited. A wrapper chain deeper than 8 is
    rejected (fail-closed, even if harmless). Then
    every application of a wrapper (not only
    `Deploy.Trust`, `Deploy.ExecSingleThread` or `Deploy.SeqAArch64`) has each argument of type
    `DeploymentConstraints _` checked the same way, under the enclosing binders. This catches a
    deployment taken from a pair, an instance, a `let`, or any other term.
A violation prints `G-exec-sem BAD <name>: <reason>` (names only); the run ends with
`G-exec-sem checked <a> <b>`.
-/
open Lean Meta in
def oswExecOk (r : Expr) : MetaM Bool := do
  let ex := ``OSWitness.Deploy.DeploymentConstraints.Executes
  let r := (← instantiateMVars r).eta
  let isLocal (e : Expr) : MetaM Bool := do
    if !e.isFVar then return false
    return !(← e.fvarId!.getDecl).isLet
  if ← isLocal r then return true
  match r with
  | .proj _ _ s => isLocal s
  | _ => if r.isAppOf ex then isLocal r.appArg! else return false

open Lean Meta in
partial def oswVisit (depth : Nat) (targets : NameSet) (e0 : Expr) : MetaM Bool := do
  let e := e0.headBeta
  let dc := ``OSWitness.Deploy.DeploymentConstraints
  let ex := ``OSWitness.Deploy.DeploymentConstraints.Executes
  match e with
  | .forallE n ty b bi =>
    if ← oswVisit depth targets ty then return true
    withLocalDecl n bi ty fun x => oswVisit depth targets (b.instantiate1 x)
  | .lam n ty b bi =>
    if ← oswVisit depth targets ty then return true
    withLocalDecl n bi ty fun x => oswVisit depth targets (b.instantiate1 x)
  | .letE n ty v b _ =>
    if ← oswVisit depth targets ty then return true
    if ← oswVisit depth targets v then return true
    withLetDecl n ty v fun x => oswVisit depth targets (b.instantiate1 x)
  | .mdata _ b => oswVisit depth targets b
  | .proj _ _ b => oswVisit depth targets b
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if let .const c lvls := fn then
      if targets.contains c then
        for a in args do
          let isD ← try pure ((← whnf (← inferType a)).isAppOf dc) catch _ => pure false
          if isD then
            let r ← whnf (← mkAppM ex #[a])
            unless ← oswExecOk r do return true
        -- burn-3 G1x'': a wrapper may build the deployment from non-deployment arguments, so unfold
        -- it at this application (its value with these arguments, beta-reduced) and visit that.
        let base := c == ``OSWitness.Deploy.Trust || c == ``OSWitness.Deploy.ExecSingleThread ||
          c == ``OSWitness.Deploy.SeqAArch64
        if !base then
          if depth == 0 then return true  -- too deep to check: refuse
          if let some ci := (← getEnv).find? c then
            if let some v := ci.value? (allowOpaque := true) then
              let body := (mkAppN (v.instantiateLevelParams ci.levelParams lvls) args).headBeta
              if ← oswVisit (depth - 1) targets body then return true
    if ← oswVisit depth targets fn then return true
    for a in args do
      if ← oswVisit depth targets a then return true
    return false
  | _ => return false

open Lean Meta Elab Command in
elab "#oswitness_exec_check" : command => liftTermElabM do
  let dc := ``OSWitness.Deploy.DeploymentConstraints
  let ex := ``OSWitness.Deploy.DeploymentConstraints.Executes
  let env ← getEnv
  -- Trust wrappers (burn-3 G1x'): the three premises, and every OSWitness def/opaque whose value
  -- mentions one of them or another wrapper, to a fixpoint. Every application of a wrapper has its
  -- deployment-typed arguments checked.
  let osw := env.constants.toList.filter fun (n, _) =>
    n.getRoot == `OSWitness && !(`OSWitness.Drafts).isPrefixOf n
  let mut targets : NameSet := NameSet.empty
    |>.insert ``OSWitness.Deploy.Trust |>.insert ``OSWitness.Deploy.ExecSingleThread
    |>.insert ``OSWitness.Deploy.SeqAArch64
  let mut changed := true
  while changed do
    changed := false
    for (n, ci) in osw do
      if targets.contains n then continue
      let v? := match ci with
        | .defnInfo d => some d.value
        | .opaqueInfo d => some d.value
        | _ => none
      if let some v := v? then
        if v.getUsedConstants.any targets.contains then
          targets := targets.insert n
          changed := true
  let mut na : Nat := 0
  let mut nb : Nat := 0
  for (name, ci) in env.constants.toList do
    unless name.getRoot == `OSWitness do continue
    if (`OSWitness.Drafts).isPrefixOf name then continue
    if name.isInternal then continue
    -- (b) every type, and every def/opaque value (burn-3 G1x: a Prop-valued def naming Trust)
    let badB ← try oswVisit 8 targets ci.type catch _ => pure true
    let badV ← match ci with
      | .defnInfo d => try oswVisit 8 targets d.value catch _ => pure true
      | .opaqueInfo d => try oswVisit 8 targets d.value catch _ => pure true
      | _ => pure false
    if badB || badV then
      logInfo m!"G-exec-sem BAD {name}: Trust/ExecSingleThread/SeqAArch64 (or a def wrapping them) applied to a deployment whose Executes is not a parameter"
    else nb := nb + 1
    -- (a) deployments
    match ci with
    | .defnInfo _ | .opaqueInfo _ => pure ()
    | _ => continue
    let res? ← forallTelescopeReducing ci.type fun xs ty => do
      let ty ← whnf ty
      unless ty.isAppOf dc do return (none : Option Bool)
      let c := mkAppN (mkConst name (ci.levelParams.map mkLevelParam)) xs
      let r ← whnf (← mkAppM ex #[c])
      return some (← oswExecOk r)
    match res? with
    | some false => logInfo m!"G-exec-sem BAD {name}: a deployment whose Executes is not a parameter"
    | some true => na := na + 1
    | none => pure ()
  logInfo m!"G-exec-sem checked {na} {nb}"

#oswitness_exec_check
"""

def g_exec(root, files):
    """E1 (burn-3; Doug D1589): nothing gives `DeploymentConstraints.Executes` content; a concrete
    deployment takes `Executes` as a parameter.
    Textual tripwire (works before a build):
      (1) every `Executes :=` is exactly `Executes := Executes`;
      (2) `DeploymentConstraints.mk` is never used.
    Semantic check (burn-3 review of 79c69fe, option (a); needs `lake build` first): EXEC_CHECK_LEAN
    runs over every built non-Drafts OSWitness module. For each constant of type
    `∀ xs, DeploymentConstraints _`, `(c xs).Executes` must whnf (up to eta) to a binder in xs or to
    the `Executes` of a binder. This closes untyped defs, aliases, shadowing and anonymous
    constructors. Also (burn-3 re 4f8679c) every application of Trust, ExecSingleThread or
    SeqAArch64 in any constant's type or def value (beta-reduced) has its deployment argument checked the same way, so a
    deployment taken from a pair or an instance is caught where trust is applied. A module without an .olean is a FAIL ("build first"). Writes only a temp file."""
    import shutil, subprocess
    v = []
    for rel, _, _ in files:
        src = strip_comments(open(os.path.join(root, rel), encoding="utf-8").read())
        for m in EXEC_ANY.finditer(src):
            if not EXEC_OK.match(src, m.start()):
                v.append(f"{rel}:{src.count(chr(10), 0, m.start()) + 1}: `Executes :=` other than `Executes := Executes`")
        for m in re.finditer(r"DeploymentConstraints\.mk\b", src):
            v.append(f"{rel}:{src.count(chr(10), 0, m.start()) + 1}: DeploymentConstraints.mk (use named fields)")
    mods = sorted(rel[:-5].replace(os.sep, ".") for rel, _, _ in files if layer_of(rel) != "Drafts")
    mods += ["OSWitness.Generated.Profile", "OSWitness.Generated.ProfileChecks",
             "OSWitness.Generated.Vdso"]
    olean = lambda m: os.path.join(root, ".lake", "build", "lib", "lean", *m.split(".")) + ".olean"
    missing = [m for m in mods if not os.path.exists(olean(m))]
    if missing:
        return v + [f"semantic check: no .olean for {m} (run `lake build` first)" for m in missing]
    import tempfile
    lake = shutil.which("lake") or os.path.expanduser("~/.elan/bin/lake")
    with tempfile.TemporaryDirectory(prefix="osw-gexec-") as td:  # nothing is written under root
        gen = os.path.join(td, "ExecCheck.lean")
        with open(gen, "w", encoding="utf-8") as f:
            f.write("import Lean\n" + "".join(f"import {m}\n" for m in mods) + EXEC_CHECK_LEAN)
        try:
            r = subprocess.run([lake, "env", "lean", gen], cwd=root, capture_output=True, text=True,
                               timeout=170)
        except subprocess.TimeoutExpired:
            return v + ["semantic check: timed out (170 s)"]
    out = r.stdout + r.stderr
    v += [l.split("G-exec-sem BAD ", 1)[1] for l in out.splitlines() if "G-exec-sem BAD " in l]
    if r.returncode != 0 or "G-exec-sem checked" not in out:
        v.append("semantic check did not complete: " + " | ".join(out.strip().splitlines()[-3:]))
    return v

def g_deploylib(root, files):
    """The land hook requires a current Lake build including DeployTies.Ties.
    Check the source used by that build and exercise all library checks."""
    import subprocess
    from pathlib import Path
    root = Path(root).resolve()
    tools = root / "deploy/tools"
    findings = []
    # The generator emits direct imports for the full, locked module inventory.
    # Never infer coverage by scanning import-looking lines in source text.
    scripts = tools / "tieslean.py"
    import runpy
    try:
        runpy.run_path(str(scripts))["check_modules"](root)
    except (OSError, ValueError) as e:
        findings.append(str(e))
    for script, opts in (("registry.py", []), ("test-registry.py", []), ("tieslean.py", ["--check"])):
        start = time.perf_counter()
        try:
            r = subprocess.run([sys.executable, "-I", str(tools / script), *opts], cwd=root,
                               text=True, capture_output=True, timeout=120)
        except (OSError, subprocess.TimeoutExpired) as e:
            findings.append(f"{script}: {e}")
            continue
        print(f"  deploy/{script} {time.perf_counter()-start:.4f} s")
        if r.returncode:
            findings.append(f"{script} failed: {(r.stdout + r.stderr)[-800:]}")
    return findings

# The home folder comes from the account, not from $HOME: the environment must not choose the policy.
BOUNDARY = os.path.join(pwd.getpwuid(os.getuid()).pw_dir, "fleet/tools/enforce/osw-boundary/boundary.py")


def g_boundary(root, files):
    """The independent policy and reviewed manifest live outside the candidate."""
    import subprocess
    try:
        result = subprocess.run([sys.executable, "-I", BOUNDARY, os.path.realpath(root)],
                                capture_output=True, text=True, timeout=60)
    except (OSError, subprocess.TimeoutExpired) as exc:
        return [str(exc)]
    if result.returncode:
        return [(result.stdout + result.stderr).strip() or "boundary admission failed"]
    return []


# ---------------------------------------------------------------- G-tactic (Doug D2957, D2958)

TACTIC_SCAN_WORDS = ("bv_decide", "native_decide", "ofReduceBool")
TACTIC_SCAN_RE = re.compile(r"(?<![\w'])(bv_decide|native_decide|ofReduceBool)(?![\w'!?])")
_TACTIC_IDENT_CH = re.compile(r"[\w'.]")
_TACTIC_CHAR_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|u\{[0-9a-fA-F]+\}|.)|[^\\'\n])'")
_TACTIC_RAW_STR_RE = re.compile(r'r(#*)"')
_TACTIC_HUNK_RE = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@", re.M)
BASE_REF = None


def default_base(root):
    if BASE_REF:
        return BASE_REF
    for ref in ("refs/heads/main", "refs/heads/master", "HEAD"):
        r = subprocess.run(["git", "-C", root, "rev-parse", "--verify", "-q", ref],
                           capture_output=True, text=True)
        if r.returncode == 0:
            return ref
    return "refs/heads/main"


def scan_lean_banned_tactics(src):
    """Map 1-based line number -> list of banned tactic/axiom tokens in live Lean code."""
    if not any(w in src for w in TACTIC_SCAN_WORDS):
        return {}
    hits = {}
    i, n, line, depth = 0, len(src), 1, 0
    buf = []
    interp_braces = []
    in_str = False
    str_interp = False

    def flush(ln):
        if buf:
            toks = [m.group(1) for m in TACTIC_SCAN_RE.finditer("".join(buf))]
            if toks:
                hits.setdefault(ln, []).extend(toks)
            buf.clear()

    while i < n:
        c = src[i]
        if in_str:
            if c == "\\" and i + 1 < n:
                if src[i + 1] == "\n":
                    flush(line); line += 1
                i += 2
                continue
            if str_interp and c == "{":
                if i + 1 < n and src[i + 1] == "{":
                    i += 2
                    continue
                interp_braces.append(0)
                in_str = False
                buf.append(" ")
                i += 1
                continue
            if c == '"':
                in_str = False
                str_interp = False
                buf.append(" ")
                i += 1
                continue
            if c == "\n":
                flush(line); line += 1
            i += 1
            continue
        if depth:
            if src.startswith("/-", i):
                depth += 1; i += 2; continue
            if src.startswith("-/", i):
                depth -= 1; i += 2; continue
            if c == "\n":
                flush(line); line += 1
            i += 1
            continue
        if src.startswith("/-", i):
            depth = 1; buf.append(" "); i += 2; continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            if j < 0:
                break
            flush(line); line += 1; i = j + 1; continue
        if c == "'" and (i == 0 or not _TACTIC_IDENT_CH.match(src[i - 1])):
            m = _TACTIC_CHAR_RE.match(src, i)
            if m:
                buf.append(" "); i = m.end(); continue
        if c == "r" and (i == 0 or not _TACTIC_IDENT_CH.match(src[i - 1])):
            m = _TACTIC_RAW_STR_RE.match(src, i)
            if m:
                close = '"' + m.group(1)
                j = src.find(close, m.end())
                end = n if j < 0 else j + len(close)
                nl = src.count("\n", i, end)
                if nl:
                    flush(line); line += nl
                else:
                    buf.append(" ")
                i = end; continue
        if c == '"':
            in_str = True
            str_interp = (i > 0 and src[i - 1] == "!")
            buf.append(" ")
            i += 1
            continue
        if interp_braces:
            if c == "{":
                interp_braces[-1] += 1
                buf.append(c); i += 1; continue
            if c == "}":
                if interp_braces[-1] > 0:
                    interp_braces[-1] -= 1
                    buf.append(c); i += 1; continue
                interp_braces.pop()
                in_str = True
                str_interp = True
                buf.append(" "); i += 1; continue
        if c == "\n":
            flush(line); line += 1; i += 1; continue
        buf.append(c); i += 1
    flush(line)
    return hits


def _tactic_diff_old_line(hunks, new_ln):
    old_cur, new_cur = 1, 1
    for old_s, old_c, new_s, new_c in hunks:
        if new_c == 0:
            if new_ln <= new_s:
                return old_cur + (new_ln - new_cur)
            new_cur = new_s + 1
            old_cur = old_s + old_c
        else:
            if new_ln < new_s:
                return old_cur + (new_ln - new_cur)
            if new_ln < new_s + new_c:
                return None
            new_cur = new_s + new_c
            old_cur = (old_s + 1) if old_c == 0 else (old_s + old_c)
    return old_cur + (new_ln - new_cur)


def _tactic_parse_hunks(diff_text):
    out = []
    for m in _TACTIC_HUNK_RE.finditer(diff_text):
        old_s = int(m.group(1))
        old_c = 1 if m.group(2) is None else int(m.group(2))
        new_s = int(m.group(3))
        new_c = 1 if m.group(4) is None else int(m.group(4))
        out.append((old_s, old_c, new_s, new_c))
    return out


def g_tactic(root, files):
    """G-tactic (Doug D2957, D2958): reject `bv_decide`, `native_decide`, and `ofReduceBool`
    (bare or `Lean.`-qualified) in new/changed `.lean` code outside comments and string/char
    literals (also catching lines unmasked from comments/strings and `{...}` inside interpolated
    strings). No path-based test-file exemptions: banned-name lists in Lean string literals and
    Python harnesses pass naturally, while executable Lean test code is checked identically."""
    v = []
    base = default_base(root)
    is_git = subprocess.run(["git", "-C", root, "rev-parse", "--is-inside-work-tree"],
                            capture_output=True, text=True).returncode == 0
    if not is_git:
        if BASE_REF:
            return [f"G-tactic: --base {BASE_REF!r} given, but {root} is not a git worktree"]
        for d, ds, fs in os.walk(root):
            ds[:] = sorted(x for x in ds if x not in (".git", ".lake", "__pycache__"))
            for f in sorted(fs):
                if not f.endswith(".lean"):
                    continue
                full = os.path.join(d, f)
                rel = os.path.relpath(full, root)
                src = open(full, "rb").read().decode("utf-8", "replace")
                hits = scan_lean_banned_tactics(src)
                shown = 0
                for ln, toks in sorted(hits.items()):
                    for tok in toks:
                        if shown < 10:
                            v.append(f"{rel}:{ln}: banned token {tok} in Lean code")
                        shown += 1
                if shown > 10:
                    v.append(f"{rel}: {shown - 10} more banned tactic/axiom hits")
        return v

    chk = subprocess.run(["git", "-C", root, "rev-parse", "--verify", "-q", f"{base}^{{commit}}"],
                         capture_output=True, text=True)
    if chk.returncode != 0:
        return [f"G-tactic: cannot resolve base commit {base!r}"]
    base_sha = chk.stdout.strip()

    ns = subprocess.run(["git", "-C", root, "diff", "--name-status", "--no-renames", "-z",
                         base_sha, "--", "*.lean"], capture_output=True)
    if ns.returncode != 0:
        return [f"G-tactic: git diff failed: {ns.stderr.decode('utf-8', 'replace').strip()[:200]}"]
    toks_z = [x.decode("utf-8", "replace") for x in ns.stdout.split(b"\0") if x]
    pairs = list(zip(toks_z[0::2], toks_z[1::2]))

    untr = subprocess.run(["git", "-C", root, "ls-files", "--others", "--exclude-standard", "-z",
                           "--", "*.lean"], capture_output=True)
    if untr.returncode != 0:
        return [f"G-tactic: git ls-files failed: {untr.stderr.decode('utf-8', 'replace').strip()[:200]}"]
    untracked = [x.decode("utf-8", "replace") for x in untr.stdout.split(b"\0") if x]

    seen = set()
    candidates = []
    for st, rel in pairs:
        if rel.startswith(".lake/") or st[0] not in "AMT":
            continue
        seen.add(rel)
        candidates.append((st[0], rel))
    for rel in sorted(untracked):
        if rel.startswith(".lake/") or rel in seen:
            continue
        candidates.append(("A", rel))

    for st, rel in candidates:
        full = os.path.join(root, rel)
        if not os.path.isfile(full):
            continue
        new_src = open(full, "rb").read().decode("utf-8", "replace")
        new_hits = scan_lean_banned_tactics(new_src)
        if not new_hits:
            continue
        file_bad = []
        if st == "A":
            for ln, toks in sorted(new_hits.items()):
                for tok in toks:
                    file_bad.append(f"{rel}:{ln}: banned token {tok} in added Lean code")
        else:
            old_r = subprocess.run(["git", "-C", root, "cat-file", "blob", f"{base_sha}:{rel}"],
                                   capture_output=True)
            if old_r.returncode != 0:
                old_hits = {}
                hunks = None
            else:
                old_hits = scan_lean_banned_tactics(old_r.stdout.decode("utf-8", "replace"))
                dr = subprocess.run(["git", "-C", root, "diff", "-U0", "--no-color", "--no-ext-diff",
                                     base_sha, "--", rel], capture_output=True, text=True)
                if dr.returncode != 0:
                    return [f"G-tactic: git diff failed for {rel}"]
                hunks = _tactic_parse_hunks(dr.stdout)
            for ln, toks in sorted(new_hits.items()):
                old_ln = None if hunks is None else _tactic_diff_old_line(hunks, ln)
                if old_ln is None:
                    for tok in toks:
                        file_bad.append(f"{rel}:{ln}: banned token {tok} in changed Lean code")
                else:
                    old_cnt = collections.Counter(old_hits.get(old_ln, ()))
                    for tok in toks:
                        if old_cnt[tok] > 0:
                            old_cnt[tok] -= 1
                        else:
                            file_bad.append(f"{rel}:{ln}: banned token {tok} newly exposed in Lean code")
        v.extend(file_bad[:10])
        if len(file_bad) > 10:
            v.append(f"{rel}: {len(file_bad) - 10} more banned tactic/axiom hits")
    return v


GATES = [("G-deploylib", g_deploylib), ("G-dep", g_dep), ("G-vocab", g_vocab), ("G-layer", g_layer), ("G-ledger", g_ledger),
         ("G-spine", g_spine), ("G-exec", g_exec), ("G-tactic", g_tactic)]

def main():
    global BASE_REF
    ap = argparse.ArgumentParser(); ap.add_argument("--root", default="."); ap.add_argument("--only"); ap.add_argument("--base")
    a = ap.parse_args()
    BASE_REF = a.base
    if a.only and a.only not in dict(GATES): ap.error("unknown gate")
    t0 = time.perf_counter(); files = parse(a.root); tp = time.perf_counter() - t0
    print(f"parse: {len(files)} files {tp:.4f} s")
    bad = 0
    for name, fn in GATES:
        if a.only and a.only != name: continue
        t = time.perf_counter(); v = fn(a.root, files); dt = time.perf_counter() - t
        print(f"{name}: {'OK' if not v else 'FAIL ' + str(len(v))} {dt:.4f} s")
        for x in v: print("  " + x)
        bad += len(v)
        if v and name == "G-boundary": break
    print(f"total {time.perf_counter() - t0:.4f} s")
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
