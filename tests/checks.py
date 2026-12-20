"""Small static-only examples. Drop marker comments before invoking the analyzer."""

from textwrap import dedent
from unittest import TestCase

from asympta import analyze


class StaticTest(TestCase):
    def assertCosts(self, source, *, seconds=5, **expected):
        code = []
        sites = {}
        for i, line in enumerate(dedent(source).strip().splitlines()):
            text, _, key = line.partition('// @')
            if key:
                sites[key.strip()] = i
            code.append(text)
        self.assertEqual(sites.keys(), expected.keys())
        result = analyze('\n'.join(code) + '\n', seconds=seconds)
        for key, value in expected.items():
            kind, cost = ('stmt', value) if isinstance(value, str) else value
            records = result['lines'][sites[key]]['points']
            pts = [p for p in records if p['kind'] == kind]
            self.assertEqual(len(pts), 1, (key, records))
            self.assertEqual(pts[0]['expression'], cost, (key, pts[0], result['stats']))
        return result
