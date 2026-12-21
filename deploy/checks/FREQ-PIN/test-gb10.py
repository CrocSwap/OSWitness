# SPDX-License-Identifier: Apache-2.0
"""Exercise the manual evidence bracket against a temporary sysfs tree."""
from pathlib import Path
import runpy
import tempfile
import unittest
import signal
from unittest.mock import patch

tool = runpy.run_path(str(Path(__file__).with_name('gb10-run.py')))
run = tool['run']


class Bracket(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name)
        self.policy = self.base / 'cpufreq/policy5'
        self.policy.mkdir(parents=True)
        for name, val in {'affected_cpus': '5', 'related_cpus': '5',
                          'scaling_min_freq': '1378000', 'scaling_max_freq': '3900000',
                          'auto_select': '1', 'scaling_driver': 'cppc_cpufreq',
                          'scaling_governor': 'performance', 'boost': '0',
                          'perf_limited': '0'}.items():
            (self.policy / name).write_text(val)
        (self.policy.parent / 'boost').write_text('0')
        for name, val in [('regs/identification/midr_el1', '0x410fd851'),
                          ('acpi_cppc/nominal_freq', '3900')]:
            path = self.base / 'cpu5' / name
            path.parent.mkdir(parents=True)
            path.write_text(val)

    def tearDown(self):
        self.assertEqual((self.policy / 'auto_select').read_text().strip(), '1')
        self.assertEqual((self.policy / 'scaling_min_freq').read_text().strip(), '1378000')

    def test_ok(self):
        def done():
            self.assertEqual((self.policy / 'auto_select').read_text().strip(), '0')
            self.assertEqual((self.policy / 'scaling_min_freq').read_text().strip(), '3900000')
            return 'DONE'
        run(5, True, self.base, done)

    def restore_case(self, stale, *, timeout=False, limited=False, failed_write=False):
        events = []
        original_read = Path.read_text
        original_write = Path.write_text
        restoring = False

        def write(path, value):
            nonlocal restoring
            result = original_write(path, value)
            if value == '1378000\n':
                restoring = True
                if failed_write:
                    raise OSError('injected restore failure')
            return result

        def read(path):
            nonlocal stale
            if restoring and path.name == 'scaling_min_freq' and stale:
                stale -= 1
                return '3900000'
            if restoring and limited and path.name == 'perf_limited':
                return '1'
            return original_read(path)

        def log(event, **fields):
            events.append(event)

        with patch.object(Path, 'write_text', write), patch.object(Path, 'read_text', read), \
                patch.dict(run.__globals__, record=log), \
                patch.object(tool['time'], 'sleep') as pause, \
                patch.object(tool['time'], 'monotonic', side_effect=[0, 0, 5 if timeout else 1, 2]):
            if timeout or limited or failed_write:
                with self.assertRaisesRegex(RuntimeError, 'check policy restoration'):
                    run(5, True, self.base, lambda: 'DONE')
                self.assertEqual(events[-1], 'restore_failed')
                self.assertNotIn('run_complete', events)
                self.assertNotIn('restored', events)
                self.assertEqual(pause.call_count, int(timeout))
            else:
                run(5, True, self.base, lambda: 'DONE')
                self.assertEqual(events[-2:], ['restored', 'run_complete'])
                self.assertEqual(events.count('restore_pending'), 2)
            self.assertEqual(events[:5], ['before', 'launch', 'READY', 'finish',
                                          'boundaries_match_only'])

    def test_delayed_restore(self):
        self.restore_case(2)

    def test_restore_timeout(self):
        self.restore_case(10, timeout=True)

    def test_restore_limited(self):
        self.restore_case(1, limited=True)

    def test_restore_write_error(self):
        self.restore_case(0, failed_write=True)

    def test_cancel(self):
        with self.assertRaisesRegex(RuntimeError, 'cancelled'):
            run(5, True, self.base, lambda: 'abort')

    def test_limited(self):
        def limit():
            (self.policy / 'perf_limited').write_text('1')
            return 'DONE'
        with patch.dict(run.__globals__, record=lambda event, **kw: events.append(event)):
            events = []
            with self.assertRaisesRegex(RuntimeError, 'perf_limited'):
                run(5, True, self.base, limit)
            self.assertNotIn('boundaries_match_only', events)
            self.assertNotIn('run_complete', events)

    def test_signals(self):
        original = Path.write_text

        def interrupted(path, value):
            if value == '1378000\n':
                signal.raise_signal(signal.SIGTERM)
            return original(path, value)

        previous = signal.signal(signal.SIGTERM, tool['cancel'])
        try:
            with self.assertRaises(InterruptedError):
                run(5, True, self.base, lambda: signal.raise_signal(signal.SIGTERM))
            self.tearDown()
            with patch.object(Path, 'write_text', interrupted), self.assertRaises(InterruptedError):
                run(5, True, self.base, lambda: 'DONE')
        finally:
            signal.signal(signal.SIGTERM, previous)

    def test_tagged_log(self):
        parse = tool['validate']
        line = '[ 0.1] gb10_read tag=22 cpu=5 midr=410fd851 bit41=0'
        expected = {5: 0x410fd851}
        self.assertEqual(parse(line, 22, expected), {5: 0})
        for bad in (line + '\n' + line, line.replace('22', '21'), line.replace('851', '871')):
            with self.assertRaises(RuntimeError):
                parse(bad, 22, expected)

    def test_missing(self):
        (self.policy / 'perf_limited').unlink()
        with self.assertRaises(FileNotFoundError):
            run(5, True, self.base, lambda: 'DONE')


if __name__ == '__main__':
    unittest.main()
