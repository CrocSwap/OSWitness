#!/bin/bash
# OSWitness land enforcement (Doug D1596): any update of refs/heads/main must pass tools/gates.py on the exact new commit.
# No bypass flag; it guards against mistakes, not a security boundary (git -c core.hooksPath or a direct ref edit skips
# it; burn-3 h2). Installed by boss 2026-12-15. v2 (sve-v, D1596 item 4; Doug D1602): G-exec's semantic check needs
# built .oleans of exactly that commit. The commit's own gates.py runs with --root = a registered worktree whose HEAD is
# the new commit, that is clean (no modified or untracked files), whose git packages (lake-manifest.json) are their own
# checkouts at the pinned rev and clean (burn-3 h1), and that is fully built (`lake build --no-build` exits 0). If no
# worktree qualifies, the update is refused. Nothing is written into that worktree.
[ "$1" = prepared ] || exit 0
# D2718: keep the whole land (including semantic checks) under the fleet cap.
if [[ $(</proc/self/cgroup) != */fleet.slice/fleet-land.slice/* ]]; then
  # Only protected refs need a land scope. Replay the complete transaction.
  records=$(cat) || exit 1
  if [[ $records == *" refs/heads/main"* ]]; then
    hook=$(realpath -- "$0") || exit 1
    exec systemd-run --user --scope --quiet --slice=fleet-land.slice /bin/bash "$hook" "$@" <<< "$records" || exit 1
  fi
  exec <<< "$records" || exit 1
fi
z=0000000000000000000000000000000000000000
lake=$(command -v lake || echo "$HOME/.elan/bin/lake")
pkgs_ok() {  # $1 = worktree: every git package at its manifest rev, its own checkout, clean
  python3 -I -c '
import json, os, subprocess, sys
w = sys.argv[1]
for p in json.load(open(os.path.join(w, "lake-manifest.json")))["packages"]:
    if p.get("type") != "git": continue
    d = os.path.join(w, ".lake", "packages", p["name"])
    g = lambda *a: subprocess.run(["git", "-C", d, *a], capture_output=True, text=True).stdout.strip()
    if not os.path.isdir(d) or os.path.realpath(g("rev-parse", "--show-toplevel")) != os.path.realpath(d) \
       or g("rev-parse", "HEAD") != p["rev"] or g("status", "--porcelain"): sys.exit(1)
' "$1"
}
rc=0
while read -r old new ref; do
  [ "$ref" = refs/heads/main ] || continue
  [ "$new" = "$z" ] && { echo "OSWitness: deleting main is refused" >&2; rc=1; continue; }
  t=$(mktemp -d /tmp/osw-gate.XXXXXX) || exit 1
  git show "$new:tools/gates.py" > "$t/tools-gates.py" || exit 1
  # Do not pass the parent repository context into worktree or dependency probes.
  unset LEAN_PATH LEAN_SRC_PATH GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE GIT_PREFIX GIT_COMMON_DIR
  w=""
  while read -r key val; do
    case $key in
      worktree) cand=$val ;;
      HEAD) if [ "$val" = "$new" ] && [ -z "$(git -C "$cand" status --porcelain 2>/dev/null)" ] &&
               pkgs_ok "$cand" &&
               (cd "$cand" && timeout 60 "$lake" build --no-build >/dev/null 2>&1); then w=$cand; break; fi ;;
    esac
  done < <(git worktree list --porcelain)
  if [ -z "$w" ]; then
    echo "OSWitness: main update to $new REFUSED: no clean, built worktree at $new with pinned packages (build it, then land from there)" >&2; rc=1
  elif ! out=$(if [ "$old" != "$z" ]; then python3 -I "$t/tools-gates.py" --root "$w" --base "$old"; else python3 -I "$t/tools-gates.py" --root "$w"; fi 2>&1); then
    echo "OSWitness: main update to $new REFUSED, gates failed (root $w):" >&2; echo "$out" >&2; rc=1
  fi
  rm -rf "$t"
done
exit $rc
