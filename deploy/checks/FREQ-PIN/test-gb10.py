# SPDX-License-Identifier: Apache-2.0
"""Exercise the manual evidence bracket against a temporary sysfs tree."""
from pathlib import Path
import runpy
import tempfile
import unittest

run = runpy.run_path(str(Path(__file__).with_name('gb10-run.py')))['run']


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

    def test_cancel(self):
        with self.assertRaisesRegex(RuntimeError, 'cancelled'):
            run(5, True, self.base, lambda: 'abort')

    def test_limited(self):
        def limit():
            (self.policy / 'perf_limited').write_text('1')
            return 'DONE'
        with self.assertRaisesRegex(RuntimeError, 'changed'):
            run(5, True, self.base, limit)

    def test_missing(self):
        (self.policy / 'perf_limited').unlink()
        with self.assertRaises(FileNotFoundError):
            run(5, True, self.base, lambda: 'DONE')


if __name__ == '__main__':
    unittest.main()
