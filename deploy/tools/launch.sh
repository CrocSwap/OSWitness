#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
# Launch wrapper with the deploy gate (Doug D2300/D2306/D2307): launch.sh PROFILE RECORD_DIR [--image PATH] -- CMD [ARG...]
# --image (Doug D2451): the deployment's image file, the $IMAGE of tools/deploy-params.tsv (kept in pre.json).
# The SEAL phase is the command's own: once sealed it runs deploy-gate.py --phase seal --pid PID (rc-run.sh).
# Runs deploy-gate.py --phase pre; does NOT exec CMD unless it says PASS (rc 3: refused). Then runs CMD,
# then deploy-gate.py --phase exit (always, also when CMD fails). Exit status: CMD's status if the run
# record's verdict is PASS, else 4 (FAIL) or 5 (INVALID). The record (pre.json, exit.json, verdict) is in RECORD_DIR.
set -u
IMG=
if [ $# -ge 6 ] && [ "$3" = "--image" ] && [ "$5" = "--" ]; then
  P=$1; R=$2; IMG=$4; shift 5
else
  [ $# -ge 4 ] && [ "$3" = "--" ] || { echo "usage: launch.sh PROFILE RECORD_DIR [--image PATH] -- CMD [ARG...]" >&2; exit 2; }
  P=$1; R=$2; shift 3
fi
G="$(dirname "$0")/deploy-gate.py"
python3 -I "$G" --profile "$P" --phase pre --record "$R" ${IMG:+--image "$IMG"} || { echo "deploy gate: pre FAIL, launch refused (record $R)" >&2; exit 3; }
# A fresh nonce binds THIS launch's record to the command (reviewer-2 LOW: a stale RTA_GATE_RECORD in a shell
# must not let rc-run.sh skip the gate): rc-run.sh accepts the record only if pre.nonce equals RTA_GATE_NONCE.
N=$(cat "$R/pre.nonce") && [ -n "$N" ] || { echo "deploy gate: nonce read failed, launch refused" >&2; exit 3; }
RTA_GATE_RECORD="$R" RTA_GATE_NONCE="$N" "$@"; rc=$?   # the command sees the record (rc-run.sh: run under the gate exactly once)
[ ! -e "$R/verdict" ] || exit 4
RTA_GATE_NONCE="$N" python3 -I "$G" --profile "$P" --phase exit --record "$R"
status=$?
v=$(cat "$R/verdict" 2>/dev/null || echo FAIL)
case "$v" in PASS) [ "$status" = 0 ] || exit 4; exit $rc ;; INVALID) exit 5 ;; *) exit 4 ;; esac
