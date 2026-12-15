#!/bin/bash
# OSWitness land enforcement (Doug D1596): any update of refs/heads/main must pass tools/gates.py on the exact new commit.
# No bypass flag. Installed by boss 2026-12-15. v2 (sve-v, D1596 item 4): G-exec's semantic check needs built .oleans of
# exactly that commit. The commit's own gates.py runs with --root = a registered worktree whose HEAD is the new commit,
# that is clean (no modified or untracked files) and fully built (`lake build --no-build` exits 0). If no worktree
# qualifies, the update is refused. Nothing is written into that worktree.
[ "$1" = prepared ] || exit 0
z=0000000000000000000000000000000000000000
lake=$(command -v lake || echo "$HOME/.elan/bin/lake")
rc=0
while read -r old new ref; do
  [ "$ref" = refs/heads/main ] || continue
  [ "$new" = "$z" ] && { echo "OSWitness: deleting main is refused" >&2; rc=1; continue; }
  t=$(mktemp -d /tmp/osw-gate.XXXXXX)
  git archive "$new" tools/gates.py | tar -x -C "$t"
  w=""
  while read -r key val; do
    case $key in
      worktree) cand=$val ;;
      HEAD) if [ "$val" = "$new" ] && [ -z "$(git -C "$cand" status --porcelain 2>/dev/null)" ] &&
               (cd "$cand" && timeout 60 "$lake" build --no-build >/dev/null 2>&1); then w=$cand; break; fi ;;
    esac
  done < <(git worktree list --porcelain)
  if [ -z "$w" ]; then
    echo "OSWitness: main update to $new REFUSED: no clean, built worktree at $new (build it, then land from there)" >&2; rc=1
  elif ! out=$(python3 -I "$t/tools/gates.py" --root "$w" 2>&1); then
    echo "OSWitness: main update to $new REFUSED, gates failed (root $w):" >&2; echo "$out" >&2; rc=1
  fi
  rm -rf "$t"
done
exit $rc
