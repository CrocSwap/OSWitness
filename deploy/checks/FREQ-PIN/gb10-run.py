#!/usr/bin/python3 -I
# SPDX-License-Identifier: Apache-2.0
"""GB10 FREQ-PIN boundary evidence. Doug runs from a trusted copy.

Inspect (no changes): python3 -I gb10-run.py 5
Terminal A: sudo /usr/bin/python3 -I gb10-run.py 5 --pin | tee freq-5.log
For combined collection add --module /trusted/gb10_read.ko to the --pin
command only after verifying module provenance, signature and EL2 access.
The module is unloaded before pinning. Only interpret bit 41 on X925.
Terminal B after READY: taskset -c 5 <ordinary unprivileged run command>
After all threads exit type DONE in A. Keep run identity, affinity and exit
status alongside the log. Require successful restoration and a final
run_complete event. boundaries_match_only records just launch/finish agreement.
Use an exclusive policy and prevent migration, hotplug, other writers
and flag clears. Never infer physical clock constancy from endpoint samples.
SIGKILL or power loss can prevent cleanup. Check original settings in 'before'.
"""
import argparse
import json
import os
from pathlib import Path
import signal
import re
import secrets
import subprocess
import sys
import time

BASE = Path('/sys/devices/system/cpu')
KEYS = ('related_cpus', 'affected_cpus', 'scaling_driver', 'scaling_governor',
        'scaling_min_freq', 'scaling_max_freq', 'boost', 'auto_select', 'perf_limited')


def record(event, **fields):
    print(json.dumps(dict(event=event, monotonic_ns=time.monotonic_ns(), **fields),
                     sort_keys=True), flush=True)


HANDLED = (signal.SIGHUP, signal.SIGTERM, signal.SIGINT)


def run(cpu, pin, base=BASE, prompt=input):
    if not pin:
        return bracket(cpu, False, base, prompt)
    # Defer termination before the first write until restoration is verified.
    # Allow cancellation while waiting for the workload.
    old = signal.pthread_sigmask(signal.SIG_BLOCK, HANDLED)

    def interruptible():
        try:
            signal.pthread_sigmask(signal.SIG_SETMASK, old)
            return prompt()
        finally:
            signal.pthread_sigmask(signal.SIG_BLOCK, HANDLED)

    try:
        bracket(cpu, True, base, interruptible)
    finally:
        signal.pthread_sigmask(signal.SIG_SETMASK, old)
    record('run_complete', cpu=cpu)


def validate(lines, tag, expected):
    rows = {}
    for line in lines.splitlines():
        match = re.search(rf'gb10_read tag={tag} cpu=(\d+) midr=([0-9a-f]+) bit41=([01])$', line)
        if match:
            cpu, midr, bit = match.groups()
            if int(cpu) in rows or expected.get(int(cpu)) != int(midr, 16):
                raise RuntimeError('duplicate CPU or unexpected MIDR')
            rows[int(cpu)] = int(bit)
    if rows.keys() != expected.keys():
        raise RuntimeError('incomplete CPU readout')
    return rows


def attest(module):
    expected = {c: int((BASE / f'cpu{c}/regs/identification/midr_el1').read_text(), 0)
                for c in range(20)}
    if (BASE / 'online').read_text().strip() != '0-19' or set(expected.values()) != {0x410fd851, 0x410fd871}:
        raise RuntimeError('unexpected online cores')
    tag = secrets.randbits(60)
    old = signal.pthread_sigmask(signal.SIG_BLOCK, HANDLED)
    try:
        subprocess.run(['/usr/sbin/insmod', str(module.resolve(strict=True)), f'tag={tag}'], check=True)
        try:
            log = subprocess.check_output(['/usr/bin/dmesg', '--color=never'], text=True, errors='replace')
        finally:
            subprocess.run(['/usr/sbin/rmmod', 'gb10_read'], check=True)
    finally:
        signal.pthread_sigmask(signal.SIG_SETMASK, old)
    rows = validate(log, tag, expected)
    for cpu in sorted(rows):
        record('snapshot', tag=tag, cpu=cpu, midr=hex(expected[cpu]), bit41=rows[cpu],
               x925=expected[cpu] == 0x410fd851)


def bracket(cpu, pin, base, prompt):
    policy = base / 'cpufreq' / f'policy{cpu}'
    core = base / f'cpu{cpu}'

    def snapshot(phase):
        row = {k: (policy / k).read_text().strip() for k in KEYS}
        row['midr'] = (core / 'regs/identification/midr_el1').read_text().strip()
        row['nominal'] = (core / 'acpi_cppc/nominal_freq').read_text().strip()
        row['global_boost'] = (base / 'cpufreq/boost').read_text().strip()
        if phase is not None:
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
        record('boundaries_match_only', cpu=cpu)
    finally:
        failures = []
        for key in reversed(changed):
            try:
                (policy / key).write_text(before[key] + '\n')
            except OSError as exc:
                failures.append(str(exc))
        # Policy readback can lag a successful write. Never retry writes,
        # launch or finish. Do not let polling erase a limit indication.
        deadline = time.monotonic() + 5.0
        while True:
            row = snapshot(None)
            mismatches = [k for k in before if row[k] != before[k]]
            remaining = deadline - time.monotonic()
            if failures or 'perf_limited' in mismatches or remaining <= 0:
                record('restore_failed', cpu=cpu, **row)
                raise RuntimeError(f'check policy restoration immediately: '
                                   f'writes={failures}, mismatches={mismatches}, '
                                   f'timeout={remaining <= 0}')
            if not mismatches:
                record('restored', cpu=cpu, **row)
                break
            record('restore_pending', cpu=cpu, **row)
            time.sleep(min(0.05, remaining))


def cancel(signum, frame):
    raise InterruptedError(f'signal {signum}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cpu', type=int, choices=range(20))
    parser.add_argument('--pin', action='store_true')
    parser.add_argument('--module', type=Path, help='trusted signed gb10_read.ko with --pin')
    args = parser.parse_args()
    if args.module and not args.pin:
        parser.error('--module requires --pin')
    if args.pin and (os.geteuid() != 0 or not sys.stdin.isatty()):
        parser.error('--pin needs root and an interactive terminal')
    for sig in HANDLED:
        signal.signal(sig, cancel)
    record('host', kernel=os.uname().release, boot=Path('/proc/sys/kernel/random/boot_id').read_text().strip())
    try:
        if args.module:
            attest(args.module)
        run(args.cpu, args.pin)
    except Exception as exc:
        record('INVALID', reason=str(exc))
        sys.exit(1)
