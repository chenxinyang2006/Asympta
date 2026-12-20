"""Exercise a running local web service and compare it with the CLI."""
import json
import os
from pathlib import Path
import subprocess
import unittest
from urllib.error import HTTPError
from urllib.request import Request, urlopen


ROOT = Path(__file__).resolve().parent.parent
URL = 'http://127.0.0.1:' + os.getenv('PORT', '8765') + '/api/analyze'


def post(source, *, header=True, **params):
    headers = {'Content-Type': 'application/json'}
    if header:
        headers['X-Asympta'] = '1'
    body = json.dumps(dict(source=source, **params)).encode()
    with urlopen(Request(URL, body, headers), timeout=45) as response:
        return json.load(response)


class WebTests(unittest.TestCase):
    def test_cli_parity(self):
        source = (ROOT / 'examples/harmonic.cpp').read_bytes()
        raw = subprocess.check_output(
            ['/usr/bin/python3', '-I', ROOT / 'asympta.pyz', 'analyze', '--json', '-'],
            input=source,
        )
        self.assertEqual(post(source.decode())['lines'], json.loads(raw)['lines'])

    def test_custom_parameters_and_columns(self):
        source = 'void run(int m){ /* 计数 */ for(int i=0;i<m;++i){} }'
        result = post(source, entry='run', size='m')
        self.assertEqual((result['entry'], result['size']), ('run', 'm'))
        points = result['lines'][0]['points']
        self.assertEqual(len(points), 3)
        condition = next(p for p in points if p['kind'] == 'loop_cond')
        self.assertEqual(condition['column'], source.encode().index(b'i<m') + 1)

    def test_bad_inputs(self):
        for code, options, status in [
            ('', {}, 422),
            ('void solve(int n){oops;}', {}, 422),
            ('int x;', {'entry': '--help'}, 422),
            ('int x;', {'header': False}, 403),
            (' ' * 410000, {}, 413),
        ]:
            with self.subTest(options=options), self.assertRaises(HTTPError) as error:
                post(code, **options)
            self.assertEqual(error.exception.code, status)

    def test_workspace_is_hidden(self):
        with self.assertRaises(HTTPError) as error:
            post(f'#include "{ROOT}/README.md"\nvoid solve(int n){{}}')
        self.assertEqual(error.exception.code, 422)
        self.assertIn('file not found', json.load(error.exception)['detail'])


if __name__ == '__main__':
    unittest.main()
