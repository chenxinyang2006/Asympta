"""Recursive composition. All labels follow from independent small recurrences."""

import time

from asympta.core.ir import TRUE
from asympta.core.smt import RegionSolver
from asympta.engine import Engine
from asympta.frontend.clang import Program
from asympta.frontend.lower import Model
from tests.checks import StaticTest


class CallSummaryTests(StaticTest):
    def test_unwinding_and_caller(self):
        self.assertCosts(
            """
            void tick(){}
            int climb(int limit, int i, int sum){
                if(sum>=limit)
                    return 0; // @base
                int v=climb(limit,i+1,sum+i); // @down
                tick(); // @up
                return v+1;
            }
            void solve(int n){
                int count=climb(n,1,1);
                while(count>0)
                    --count; // @after
            }
        """,
            base=("return", "1"),
            down=("call", "n^(1/2)"),
            up="n^(1/2)",
            after="n^(1/2)",
        )

    def test_growth_with_exclusive_calls(self):
        for update, guard in (("s+=i; i+=s;", "s>=m"), ("s=i+s; i=s+i;", "!(s<m)")):
            with self.subTest(update=update):
                report = self.assertCosts(
                    f"""
                    void step(int m,int i,int s){{
                        if({guard}) // @frame
                            return;
                        {update}
                        if(s%2)step(m,i,s);
                        else step(m,i,s);
                    }}
                    void solve(int n){{step(n,1,0);}}
                """,
                    frame=("if_cond", "log"),
                )
                self.assertEqual(report["stats"]["call_chains"], 1)

    def test_skipping_and_recharging_in_both_directions(self):
        for end, step, first in (("t>=m", "t+1", "0"), ("t<=0", "t-1", "n")):
            for cost, order in (("i", "n^(1/2)"), ("1", "n")):
                with self.subTest(end=end, cost=cost):
                    self.assertCosts(
                        f"""
                        void tick(){{}}
                        void path(int m,int t,int c,int i){{
                            if({end})return; // @all
                            if(c<i){{path(m,{step},c+1,{cost});return;}}
                            tick(); // @hit
                            path(m,{step},c-i,i+1);
                        }}
                        void solve(int n){{path(n,{first},0,1);}}
                    """,
                        all=("if_cond", "n"),
                        hit=order,
                    )

    def test_distinct_scales(self):
        for cap, calls, expected in (
            ("x", 1, "n"),
            ("m", 1, "n log"),
            ("x", 2, "n log"),
            ("m", 2, "n^(2)"),
        ):
            with self.subTest(cap=cap, calls=calls):
                self.assertCosts(
                    f"""
                    void tick(){{}}
                    void descend(int x,int m){{
                        if(x<=1)return;
                        {"descend(x/2,m);" * calls}
                        for(int j=0;j<{cap};++j)
                            tick(); // @work
                    }}
                    void solve(int n){{descend(n,n);}}
                """,
                    work=expected,
                )

    def test_local_quadratic_geometric_sum(self):
        self.assertCosts(
            """
            void tick(){}
            void f(int x){
                if(x<1)return;
                for(int i=0;i<x;i++)
                    for(int j=0;j<x;j++)
                        tick(); // @work
                f(x/2);
            }
            void solve(int n){f(n);}
        """,
            work="n^(2)",
        )

    def test_return_contract_and_changed_step(self):
        for step, expected in (("x-u", "zero"), ("2*(x-u)", "n")):
            with self.subTest(step=step):
                report = self.assertCosts(
                    f"""
                    int f(int x){{
                        if(x<=1)return x;
                        int u=x/2;
                        int y=f(u);
                        return y+{step};
                    }}
                    void solve(int n){{
                        int k=f(n);
                        while(k>n)
                            --k; // @work
                    }}
                """,
                    work=expected,
                )
                self.assertGreater(report["stats"].get("return_summaries", 0), 0)

    def test_nested_invocations_and_additive_site_counts(self):
        self.assertCosts(
            """
            void tick(){}
            int count(int x){
                if(x<=0)return 0;
                tick(); // @work
                return 1+count(x-1);
            }
            void solve(int n){
                int k=1;
                while(k<n)
                    k+=count(k); // @grow
                count(n);
            }
        """,
            work="n",
            grow="log",
        )

    def test_two_calls_do_not_imply_two_equal_subtrees(self):
        for second, expected in (("0", "n"), ("x-1", "unknown")):
            with self.subTest(second=second):
                result = self.assertCosts(
                    f"""
                    void grow(int x){{
                        if(x<=0)return; // @frame
                        grow(x-1);
                        grow({second});
                    }}
                    void solve(int n){{grow(n);}}
                """,
                    frame=("if_cond", expected),
                )
                self.assertNotIn("call_chains", result["stats"])

    def test_joint_value_and_count_for_all_integer_inputs(self):
        for base in (2, 5, 11):
            with self.subTest(base=base):
                code = f"""
                    int g(int x){{
                        if(x<={base})return x;
                        return g(x-1)+g({base});
                    }}
                    void solve(int n){{int v=g(n); while(v>n)--v;}}
                """
                model = Model(Program(code), "solve", "n")
                deadline = time.monotonic() + 5
                Engine(model, deadline).run()
                r = model.regions[0]
                extra = f"(ite (> n {base}) (- n {base}) 0)"
                with RegionSolver(deadline, model.c, model.root) as z:
                    self.assertTrue(z.refuted([], ["false"]))
                    self.assertFalse(
                        z.refuted(
                            [],
                            [
                                f"(= {r.call_result} (+ n (* {base - 1} {extra})))",
                                f"(= {r.contract.counts[TRUE]} (+ 1 (* 2 {extra})))",
                                *(f"(= {r.contract.counts[e.enabled]} {extra})" for e in r.edges),
                            ],
                        )
                    )

    def test_independent_calls_to_the_same_function(self):
        self.assertCosts(
            """
            void tick(){}
            void walk(int x){
                if(x<=0)return;
                tick(); // @total
                walk(x-1);
            }
            void solve(int n){
                walk(1);
                for(int k=0;k<n;++k)walk(n);
            }
        """,
            total="n^(2)",
        )

    def test_sibling_multiplicity_under_loop(self):
        for branch, order in (("if(j%2)f(m/2);else f(m/2);", "n"), ("f(m/2); f(m/2);", "n^(2)")):
            with self.subTest(branch=branch):
                self.assertCosts(
                    f"""
                    void f(int m){{
                        if(m<=1)return; // @frame
                        for(int j=0;j<2;++j){{{branch}}}
                    }}
                    void solve(int n){{f(n);}}
                """,
                    frame=("if_cond", order),
                )

    def test_loop_call_counts_differ_from_trips(self):
        for guard, frames, scans in (
            ("j==0", "log", "n"),
            ("j<2", "n", "n log"),
            ("j<m", "unknown", "unknown"),
        ):
            with self.subTest(guard=guard):
                self.assertCosts(
                    f"""
                    void f(int m){{
                        if(m<2)return; // @frame
                        for(int j=0;j<m;++j)
                            if({guard}) // @scan
                                f(m/2);
                    }}
                    void solve(int n){{f(n);}}
                """,
                    frame=("if_cond", frames),
                    scan=("if_cond", scans),
                )
