#!/usr/bin/python3 -I
# SPDX-License-Identifier: Apache-2.0
"""GB10 FREQ-PIN boundary evidence. Doug runs from a trusted copy.

Inspect (no changes): python3 -I gb10-run.py 5
Terminal A: sudo /usr/bin/python3 -I gb10-run.py 5 --pin | tee freq-5.log
Terminal B after READY: taskset -c 5 <ordinary unprivileged run command>
After all threads exit type DONE in A. Keep run identity, affinity and exit
status alongside the log. Require successful restoration and both boundary
records. Use an exclusive policy and prevent migration, hotplug, other writers
and flag clears. Never infer physical clock constancy from endpoint samples.
SIGKILL or power loss can prevent cleanup. Check original settings in 'before'.
"""
import argparse
import json
import os
from pathlib import Path
import signal
import sys
import time

BASE = Path('/sys/devices/system/cpu')
KEYS = ('related_cpus', 'affected_cpus', 'scaling_driver', 'scaling_governor',
        'scaling_min_freq', 'scaling_max_freq', 'boost', 'auto_select', 'perf_limited')


def record(event, **fields):
    print(json.dumps(dict(event=event, monotonic_ns=time.monotonic_ns(), **fields),
                     sort_keys=True), flush=True)


def run(cpu, pin, base=BASE, prompt=input):
    policy = base / 'cpufreq' / f'policy{cpu}'
    core = base / f'cpu{cpu}'

    def snapshot(phase):
        row = {k: (policy / k).read_text().strip() for k in KEYS}
        row['midr'] = (core / 'regs/identification/midr_el1').read_text().strip()
        row['nominal'] = (core / 'acpi_cppc/nominal_freq').read_text().strip()
        row['global_boost'] = (base / 'cpufreq/boost').read_text().strip()
        record(phase, cpu=cpu, **row)
        return row

    before = snapshot('before')
    if not pin:
        return
    target = int(before['nominal']) * 1000
    required = dict(related_cpus=str(cpu), affected_cpus=str(cpu),
                    scaling_driver='cppc_cpufreq', scaling_governor='performance',
                    global_boost='0', boost='0', perf_limited='0',
                    scaling_max_freq=str(target))
    if (not required.items() <= before.items() or before['auto_select'] not in ('0','1')
            or int(before['midr'], 0) not in (0x410fd851, 0x410fd871)
            or not 0 < int(before['scaling_min_freq']) <= target):
        raise RuntimeError('unsupported initial policy or stale limit flag')
    expected = dict(before, auto_select='0', scaling_min_freq=str(target))
    changed = []
    try:
        for key in ('auto_select', 'scaling_min_freq'):
            if expected[key] != before[key]:
                changed.append(key)
                (policy / key).write_text(expected[key] + '\n')
        if snapshot('launch') != expected:
            raise RuntimeError('readback mismatch')
        record('READY', cpu=cpu)
        if prompt().strip() != 'DONE':
            raise RuntimeError('cancelled')
        if snapshot('finish') != expected:
            raise RuntimeError('policy or limit flag changed')
    finally:
        failures = []
        for key in reversed(changed):
            try:
                (policy / key).write_text(before[key] + '\n')
            except OSError as exc:
                failures.append(str(exc))
        restored = snapshot('restored')
        if failures or any(restored[k] != before[k] for k in before if k != 'perf_limited'):
            raise RuntimeError(f'check policy restoration immediately {failures}')
    record('boundaries_match_only', cpu=cpu)


def cancel(signum, frame):
    raise InterruptedError(f'signal {signum}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cpu', type=int, choices=range(20))
    parser.add_argument('--pin', action='store_true')
    args = parser.parse_args()
    if args.pin and (os.geteuid() != 0 or not sys.stdin.isatty()):
        parser.error('--pin needs root and an interactive terminal')
    for sig in (signal.SIGHUP, signal.SIGTERM, signal.SIGINT):
        signal.signal(sig, cancel)
    record('host', kernel=os.uname().release, boot=Path('/proc/sys/kernel/random/boot_id').read_text().strip())
    try:
        run(args.cpu, args.pin)
    except Exception as exc:
        record('INVALID', reason=str(exc))
        sys.exit(1)
