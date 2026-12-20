"""Isolation of solver queries and the packaged command line."""

import json
import subprocess
import sys
import time
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from asympta.core.ir import Circuit, Region
from asympta.core.smt import Inconclusive, RegionSolver


class RuntimeTests(TestCase):
    def test_abandoned_query_leaves_no_assumption(self):
        with RegionSolver(time.monotonic() + 5, Circuit(), Region('entry')) as z:
            with self.assertRaises(Inconclusive), z.query([], '(assert (= n 1))') as verdict:
                self.assertEqual(verdict, 'sat')
                raise Inconclusive('abandon optional model')
            self.assertEqual(z.refuted([], ['(= n 1)']), [0])

    def test_standalone_cli_and_byte_columns(self):
        root = Path(__file__).resolve().parents[1]
        source = 'void solve(int n) { /* 计数 */ while (n > 0) --n; }'
        with TemporaryDirectory() as tmp:
            bundle = Path(tmp) / 'asympta.pyz'
            subprocess.check_output(
                [sys.executable, '-B', root / 'tools/build_cli.py', '-o', bundle], cwd=tmp
            )
            response = subprocess.check_output(
                [sys.executable, '-I', '-S', '-B', bundle, 'analyze', '--json', '-'],
                input=source.encode(),
                cwd=tmp,
            )
        points = json.loads(response)['lines'][0]['points']
        (body,) = (p for p in points if p['kind'] == 'stmt')
        self.assertEqual(body['column'], source.encode().index(b'--n') + 1)
        self.assertEqual(body['expression'], 'n')
