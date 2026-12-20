"""Exit and event relations across a complete loop activation."""

import time
from collections import Counter
from contextlib import ExitStack

from asympta.core.ir import TRUE
from asympta.core.smt import RegionSolver
from asympta.frontend.clang import Program
from asympta.frontend.lower import Model
from asympta.transitions.summary import prepare
from tests.checks import StaticTest


class LoopSummaryTests(StaticTest):
    def first_loop(self, body):
        source = "void solve(int n,int m,const int* a){int s=0;" + body + "while(s>0)--s;}"
        model = Model(Program(source), "solve", "n")
        deadline = time.monotonic() + 5
        stats = Counter()
        prepare(model, deadline, stats)
        r = model.regions[0]
        stack = ExitStack()
        self.addCleanup(stack.close)
        z = stack.enter_context(RegionSolver(deadline, model.c, model.root))
        outputs = {model.c.names[k]: value for k, value in r.outputs.items()}
        return r, z, outputs["s"]

    def test_exit_drives_enclosing_growth(self):
        self.assertCosts(
            """
            void solve(int n) {
                int width=1, sum=0;
                while(width<n){
                    for(int t=0; t<width; ++t)
                        ++sum; // @add
                    width+=sum; // @grow
                }
            }
        """,
            add="n",
            grow="log",
        )

    def test_equality_crossing(self):
        for loop in (
            "for(int j=0;j<n;++j)if(j==m)++s;",
            "for(int j=0;j<n;++j){if(j!=m)continue; ++s;}",
            "int pos=0; while(!(pos>=n)){if(m==pos)s=s+1; pos=pos+1;}",
        ):
            with self.subTest(loop=loop):
                self.assertCosts(
                    f"""
                    void solve(int n, int m) {{
                        int s=0;
                        {loop}
                        while(s>0)
                            --s; // @drain
                    }}
                """,
                    drain="1",
                )

    def test_skipped_visits_and_replenishment(self):
        for advance, expected in (("++i;", "n"), ("i=m+1;", "n^(2)")):
            with self.subTest(advance=advance):
                result = self.assertCosts(
                    f"""
                    void solve(int n, const int *a) {{
                        int i=1;
                        while(i<n){{
                            int m=i;
                            for(int j=0;j<m;++j)
                                if(a[j]) // @condition
                                    ++i; // @hit
                            {advance}
                        }}
                    }}
                """,
                    condition=("if_cond", "n^(2)"),
                    hit=expected,
                )
                self.assertEqual(result["stats"].get("event_tightened", 0), int(expected == "n"))

    def test_skips_break_and_zero_trips(self):
        r, z, out = self.first_loop("""
            for(int j=0;j<n;j+=3){
                if(!a[j]) continue;
                s+=5;
                if(m)break;
                s-=2;
            }
        """)
        body, skip, hit, test, stop, tail, step = [
            r.contract.counts[e.enabled] for e in r.events if not e.final_test
        ]
        self.assertFalse(
            z.refuted(
                (),
                [
                    f"(= {body} (+ {skip} {hit}))",
                    f"(= {test} {hit})",
                    f"(= {hit} (+ {stop} {tail}))",
                    f"(= {body} (+ {step} {stop}))",
                    f"(= {out} (- (* 5 {hit}) (* 2 {tail})))",
                    f"(=> (= n 0) (= {body} 0))",
                ],
            )
        )
        # Check satisfiability too. An inconsistent summary would imply every equality.
        for n, visits, updates, value in [(0, 0, 0, 0), (8, 1, 1, 5), (8, 3, 2, 6)]:
            self.assertTrue(
                z.refuted(
                    [
                        f"(= n {n})",
                        f"(= {body} {visits})",
                        f"(= {hit} {updates})",
                        f"(= {out} {value})",
                    ],
                    ["false"],
                )
            )

    def test_posttest_includes_terminal_body(self):
        r, z, out = self.first_loop("int j=0; do{j+=3; s+=2;}while(j<n);")
        count = r.contract.counts[TRUE]
        for n, visits in [(1, 1), (3, 1), (4, 2), (8, 3)]:
            self.assertFalse(
                z.refuted(
                    [f"(= n {n})"],
                    [
                        f"(= {count} {visits})",
                        f"(= {out} (* 2 {count}))",
                    ],
                )
            )

    def test_failed_check_and_return_are_distinct_transitions(self):
        r, z, out = self.first_loop("int j=0;while(j++<n)++s;")
        j = next(v for v in r.outputs.values() if v != out)
        self.assertFalse(z.refuted(["(>= n 0)"], [f"(= {j} (+ n 1))", f"(= {out} n)"]))
        r, z, out = self.first_loop("int j=0;while(j<n){if(m)return; ++s;++j;}")
        self.assertFalse(z.refuted(["(> n 0)", r.exit_return], [f"(= {out} 0)"]))
        r, _, _ = self.first_loop("int j=0;while(j<n){if(a[j])continue; ++s;++j;}")
        self.assertFalse(r.contract.counts)

    def test_only_positive_batches_need_a_bounded_start(self):
        for update, guard, otherwise in (
            ('k++;', 'k<=n', 'else ++k;'),
            ('k++;', 'k<=n', ''),
            ('k+=3;', '2*k<=n', ''),
            ('--k;', 'k>=-n', 'else --k;'),
            ('if(!a[j])continue; ++k;', 'k<=n', ''),
        ):
            with self.subTest(update=update, otherwise=otherwise):
                self.assertCosts(
                    f"""
                    void tick();
                    void solve(int n, const int *a){{
                        int k=0;
                        for(int i=1;i<=n;++i)
                            for(int j=0;j<n;++j){{
                                {update}
                                if({guard}) // @check
                                    tick(); // @hit
                                {otherwise}
                            }}
                    }}
                    """,
                    check=('if_cond', 'n^(2)'),
                    hit='n',
                )

    def test_descendant_count_is_per_activation(self):
        for before, expected in (('', 'n'), ('k=0;', 'n^(2)')):
            with self.subTest(before=before):
                self.assertCosts(
                    f"""
                    void tick();
                    void solve(int n){{
                        int k=0;
                        for(int i=0;i<n;++i){{
                            {before}
                            for(int j=0;j<n;++j)
                                for(int t=0;t<n;++t){{
                                    ++k; // @all
                                    if(k<=n)
                                        tick(); // @hit
                                }}
                        }}
                    }}
                    """,
                    all='n^(3)',
                    hit=expected,
                )

    def test_progress_must_survive_even_without_a_charge(self):
        for before, update, other, after in (
            ('k=0;', '++k;', '', ''),
            ('if(i%2==0) k=0;', '++k;', '', ''),
            ('', '++k;', '', 'k-=n;'),
            ('', '++k;', 'else k=0;', ''),
            ('', '++k;', 'else {k=0;break;}', ''),
            ('', '', 'else ++k;', ''),
        ):
            with self.subTest(before=before, other=other, after=after):
                self.assertCosts(
                    f"""
                    void tick();
                    void solve(int n){{
                        int k=0;
                        for(int i=0;i<n;++i){{
                            {before}
                            for(int j=0;j<n;++j){{
                                {update}
                                if(k<=n)
                                    tick(); // @hit
                                {other}
                            }}
                            {after}
                        }}
                    }}
                    """,
                    hit='n^(2)',
                )

    def test_batch_span_needs_both_endpoints_and_a_preserved_exit(self):
        for init, test, limit in (
            ('-n*n', 'j<n', 'n'),
            ('0', 'j<n', 'm'),
            ('0', 'j<n || ((k=0),false)', 'n'),
            ('0', 'j<n*n', 'n*n'),
        ):
            with self.subTest(init=init, test=test, limit=limit):
                self.assertCosts(
                    f"""
                    void tick();
                    void solve(int n, int m){{
                        int k={init};
                        for(int i=0;i<n;++i)
                            for(int j=0;{test};++j){{
                                ++k;
                                if(k<={limit})
                                    tick(); // @hit
                            }}
                    }}
                    """,
                    hit='n^(2)',
                )
