"""Independent value/time compositions and conservative failure cases."""

from fractions import Fraction as Q
from unittest.mock import patch

from asympta.bounds.orders import (
    LOG,
    ONE,
    ZERO,
    N,
    Scope,
    lift,
    product,
    root,
    substitute,
    total,
)
from asympta.core.smt import Inconclusive
from asympta.transitions.recurrence import Tree
from tests.checks import StaticTest


class SizeTests(StaticTest):
    def consume(self, build, order, *, setup="", value="x", check="i<=limit"):
        self.assertCosts(
            f"""
            void tick(){{}}
            {setup}
            void solve(int n,int w,const int *a){{
                int x=0;
                {build}
                int limit={value};
                for(int i=1;{check};++i)
                    tick(); // @use
            }}
        """,
            use=order,
        )

    def test_scale_algebra(self):
        self.assertEqual(root((3, 1), 2), (Q(3, 2), Q(1, 2)))
        self.assertEqual(substitute((Q(1, 2), 1), (3, 1)), (Q(3, 2), Q(3, 2)))
        self.assertEqual(substitute(LOG, ONE), ONE)
        self.assertEqual(substitute(None, ONE), None)
        self.assertEqual(substitute(ZERO, None), ZERO)
        self.assertEqual(substitute(N, LOG), LOG)
        tree = Tree(2, 2, Scope("m", Scope("n"), (2, 0)), (), "leaf")
        self.assertEqual(tree.compose(N), (2, 1))
        self.assertEqual(tree.compose((Q(1, 2**48), 0)), (2, 0))
        self.assertEqual(tree.accumulate(lift(N), tree.compose(ONE)), (3, 0))
        self.assertEqual(tree.compose(product(N, lift(N))), (3, 1))
        self.assertEqual(tree.compose(total(N, lift(N))), (3, 0))
        self.assertEqual(tree.compose(product(root(N, 2), lift(LOG))), (2, 1))

    def test_nonlinear_closure_and_rewrites(self):
        for build in (
            "x=(n*n+n)*n;",
            "int a1=n+n*n; x=n*a1;",
            "int temp=n; temp*=n; temp+=n; x=temp*n;",
            "x=helper(n)*n;",
        ):
            with self.subTest(build=build):
                self.consume(build, "n^(3)", setup="int helper(int u){return (u+1)*u;}")
        self.consume("int y=n+3; x=y*n+n-n*y;", "n")
        self.consume("x=n*w;", "unknown")

    def test_products_and_reverse_powers(self):
        for cond, order in (
            ("i*i<=limit", "n^(3/2)"),
            ("i<=limit/i", "n^(3/2)"),
            ("i<=limit/(i*i)", "n"),
            ("i*i*i*i<=limit", "n^(3/4)"),
        ):
            with self.subTest(cond=cond):
                self.consume("x=n*n*n;", order, check=cond)
        self.consume("x=n;", "1", check="i*(n-i)<=limit && i<=n")
        self.consume("x=n;", "unknown", check="i*w<=limit && i<a[0]")

    def test_exit_and_prefix(self):
        for build in (
            "for(int t=0;t<n;++t)x+=n;",
            "int u=0;while(!(u>=n)){x=n+x;u=u+1;}",
            "for(int t=n;t>0;t--)x+=t;",
            "for(int t=1;t<=n;++t){if(!a[t-1])continue; x=x-t;} x=-x;",
            "int t=n;do{x+=t;}while(--t>0);",
        ):
            with self.subTest(build=build):
                self.consume(build, "n^(2)")
        self.consume("int y=0;for(int j=1;j<=n;++j){y+=j;x+=y;}", "n^(3)")
        self.consume("for(int j=1;j<=n;++j)x+=j*j;", "n^(3)")
        self.consume("for(int j=1;j*j<=n;++j)x+=n;", "n^(3/2)")
        self.consume("for(int j=1;j*j<=n;++j)x+=j;", "n")
        self.consume("for(int j=1;j<=n;j*=2)x+=n;", "n^(1/2) log^(1/2)", check="i*i<=limit")
        for steps in ("x+=i; $", "$ x=x+i;"):
            self.assertCosts(
                """
                void tick(){}
                void solve(int n){
                    int x=0;
                    for(int i=0;i<n;++i){
                        INSERT
                    }
                }
            """.replace(
                    "INSERT", steps.replace("$", "for(int j=0;j<x;++j) {\ntick(); // @inner\n}")
                ),
                inner="n^(3)",
            )

    def test_conditional_accumulation_and_last_replacement(self):
        for body, order in (
            ("if(i==w)x+=n*n; else x+=n;", "n^(2)"),
            ("if(w!=i){x=n+x; continue;} x=x+n*n;", "n^(2)"),
            ("if(a[i]) x+=n*n; else x+=n;", "n^(3)"),
            ("if(!a[i])continue; x+=n; break;", "n"),
            ("if(a[i])x=i*i;", "n^(2)"),
            ("x=i; if(a[i])break;", "n"),
        ):
            with self.subTest(body=body):
                self.consume(f"for(int i=0;i<n;++i){{ {body} }}", order)

    def test_scope_and_zero_visits(self):
        for build in (
            "x=w; for(int j=0;j<n-1;j++)if(a[j])x=1;",
            "x=w; if(a[0]){x=0; for(int i=0;i<n;i++)x+=n;}",
            "if(a[0]){for(int j=0;j<n;++j)x+=j;}else x=w;",
            "for(int j=0;j<n;++j)x+=a[j];",
            "for(int j=0;j<n;++j){if(j==n-1){x+=w;break;}++x;}",
            "for(int j=0;j<n;++j){if(a[j])x=w; else x+=j;}",
        ):
            with self.subTest(build=build):
                self.consume(build, "unknown")

    def test_no_self_support(self):
        for build in (
            "x=1;for(int i=0;i<n;++i)x+=x;",
            "int y=1;for(int i=0;i<n;++i){x+=y;y+=x;}",
            "x=2;for(int i=0;i<n;++i)x*=x;",
            "for(int i=0;i<w;++i)x+=n;",
        ):
            with self.subTest(build=build):
                self.consume(build, "unknown")

    def test_nested_displacements_and_returned_values(self):
        self.consume("for(int j=0;j<n;j++)for(int k=0;k<n;k++)x+=n;", "n^(3)")
        self.consume("for(int j=0;j<n;j++){int y=0;for(int k=0;k<j;k++)y+=k;x+=y;}", "n^(3)")
        self.consume(
            "for(int j=0;j<n;j++)x+=cost(j);",
            "n^(3)",
            setup="int cost(int k){int s=0;while(k>0){s+=k;--k;}return s;}",
        )
        self.consume(
            "for(int j=0;j<n;j++)add(j,x);",
            "n^(3)",
            setup="void add(int k,int &s){while(k>0){s+=k;--k;}}",
        )

    def test_call_tree_accumulation(self):
        for local, child, order in (
            ("k", "f(k/2,q)", "n"),
            ("k", "-f(k/2,q)", "n"),
            ("k*k", "f(k/2,q)", "n^(2)"),
            ("k", "f(k-1,q)", "n^(2)"),
            ("q", "f(k/2,q)", "n log"),
            ("q*q", "f(k/2,q)", "n^(2) log"),
            ("k", "f(k/2,q)+f(k/2,q)", "n log"),
            ("q", "f(k/2,q)+f(k/2,q)", "n^(2)"),
            ("k", "3*f(k/2,q)", "unknown"),
        ):
            with self.subTest(local=local, child=child):
                self.consume(
                    "x=f(n,n);",
                    order,
                    setup=f"""
                    int f(int k,int q){{
                        if(k<=1)return 1;
                        return {local}+({child});
                    }}
                """,
                )

    def test_root_size_and_chained_summaries(self):
        setup = "int f(int k){if(k<=1)return 1;return k+f(k/2)+f(k/2);}"
        for build in ("x=n*n;", "for(int t=0;t<n;++t)x+=n;"):
            self.consume(build, "n^(2) log", setup=setup, value="f(x)")
        self.consume("x=f(5);", "1", setup=setup)
        self.consume("x=f(w);", "unknown", setup=setup)
        self.consume("x=1;for(int i=0;i<n;++i)x+=f(x);", "unknown", setup=setup)
        self.consume(
            "for(int i=0;i<n;++i)x+=depth(n);",
            "n^(1/2) log^(1/2)",
            setup="int depth(int u){if(u<=1)return 1;return 1+depth(u/2);}",
            check="i*i<=limit",
        )
        self.consume(
            "x=f(n);",
            "n^(2)",
            setup="""
            int f(int m){
                if(m<=1)return 1;
                int s=0;
                for(int j=1;j<=m;j++)s+=j;
                return s+f(m/2);
            }
        """,
        )

    def test_frame_work_uses_the_right_scale(self):
        for cap, argument, arity, order in (
            ("m", "n", 1, "n"),
            ("q", "n", 1, "n log"),
            ("q", "n", 2, "n^(2)"),
            ("q*q", "n", 1, "n^(2) log"),
            ("q", "n*n", 1, "n^(2) log"),
            ("q", "data", 1, "unknown"),
        ):
            with self.subTest(cap=cap, argument=argument, arity=arity):
                self.assertCosts(
                    f"""
                    void tick(){{}}
                    void f(int m,int q){{
                        if(m<=0)return;
                        {"f(m/2,q);" * arity}
                        for(int j=0;j<{cap};++j)
                            tick(); // @work
                    }}
                    void solve(int n,int data){{f(n,{argument});}}
                """,
                    work=order,
                )

    def test_resets_and_signed_suffixes(self):
        for branch, order in (
            ("if(a[t])x+=n; else x=0;", "n^(2)"),
            ("if(!a[t]){x=t*t; continue;} x+=n;", "n^(2)"),
            ("x = a[t] ? t*t : x+n;", "n^(2)"),
            ("if(a[t])x-=n; else x=-t*t;", "n^(2)"),
            ("if(a[t])x+=n; else x=w;", "unknown"),
            ("if(a[t])x+=x; else x=n;", "unknown"),
        ):
            with self.subTest(branch=branch):
                sign = "-x" if "x-=" in branch else "x"
                self.consume("for(int t=0;t<n;t++){" + branch + "}", order, value=sign)

    def test_weighted_visits(self):
        for header, delta, order in (
            ("t=n;t>0;t/=2", "t", "n"),
            ("t=1;t<=n;t*=2", "t", "n"),
            ("t=1;t<=n;t++", "n*n/t", "n^(2) log"),
            ("t=1;t<=n*n;t++", "n*n/t", "n^(2) log"),
            ("t=1;t<=n;t++", "n*n/(t*t)", "n^(2)"),
        ):
            with self.subTest(header=header, delta=delta):
                self.consume(f"for(int {header}) x+={delta};", order)

    def test_division_and_step_need_a_positive_scale(self):
        self.consume("x=50000*n;", "n")
        self.consume("x=n*n*n/n;", "n^(2)")
        self.consume("x=n*n/(n*n);", "1")
        self.consume("int d=w>0 && w<n?w:1; x=n*n/d;", "n^(2)")
        for step, order in (
            ("n*n", "n"),
            ("n", "n^(2)"),
            ("w", "unknown"),
            ("w>0 && w<n?w:1", "n^(3)"),
        ):
            with self.subTest(step=step):
                self.assertCosts(
                    f"""
                    void tick(){{}}
                    void solve(int n,int w){{
                        for(int t=0;t<n*n*n;t+=({step}))
                            tick(); // @work
                    }}
                """,
                    work=order,
                )

    def test_frame_and_caller_factors_commute(self):
        for a, b, order in (
            ("m", "q", "n^(2)"),
            ("q", "m", "n^(2)"),
            ("q", "q", "n^(2) log"),
            ("m", "q*q", "n^(3)"),
        ):
            with self.subTest(a=a, b=b):
                for step in (f"s={a}*{b};", f"for(int i=0;i<{a};i++)s+={b};"):
                    self.consume(
                        "x=f(n,n);",
                        order,
                        setup=f"""
                        int f(int m,int q){{
                            if(m<=1)return 1;
                            int s=0;
                            {step}
                            return s+f(m/2,q);
                        }}
                    """,
                    )
                self.assertCosts(
                    f"""
                    void tick(){{}}
                    void f(int m,int q){{
                        if(m<=1)return;
                        for(int i=0;i<{a};i++)for(int j=0;j<{b};j++)
                            tick(); // @work
                        f(m/2,q);
                    }}
                    void solve(int n){{f(n,n);}}
                """,
                    work=order,
                )

    def test_one_scale_per_call_tree(self):
        self.consume(
            "x=f(n,n);",
            "n^(2)",
            setup="""
            int g(int h,int c){if(h<=1)return 1;return h*c+g(h/2,c);}
            int f(int m,int q){if(m<=1)return 1;return g(m,q)+f(m/2,q);}
        """,
        )

    def test_subtree_results_inside_and_outside_the_frame(self):
        for arg, step, work, value in (
            ("m/2", "1+s", "log^(2)", "log"),
            ("m/2", "m+s", "n", "n"),
            ("m-1", "m+s", "n^(3)", "n^(2)"),
            ("m/2", "q+s", "n log^(2)", "n log"),
            ("m-1", "m", "n^(2)", "n"),
            ("m/2", "m+s+s", "unknown", "unknown"),
        ):
            with self.subTest(arg=arg, step=step):
                self.assertCosts(
                    f"""
                    void tick(){{}}
                    int f(int m,int q){{
                        if(m<=1)return 1;
                        int s=f({arg},q);
                        for(int i=0;i<s;i++)
                            tick(); // @inner
                        return {step};
                    }}
                    void solve(int n){{
                        int result=f(n,n);
                        for(int i=0;i<result;i++)
                            tick(); // @outer
                    }}
                """,
                    inner=work,
                    outer=value,
                )

    def test_leaf_excess_paid_once(self):
        self.consume(
            "x=f(n,n);",
            "n^(2)",
            setup="""
            int f(int m,int q){if(m<=1)return q*q;return 1+f(m/2,q);}
        """,
        )
        self.consume(
            "x=f(n,w);",
            "unknown",
            setup="""
            int f(int m,int q){if(m<=1)return q;return 1+f(m/2,q);}
        """,
        )

    def test_size_timeout_retains_proved_progress(self):
        with patch("asympta.engine.loop_sizes", side_effect=Inconclusive("deadline")):
            result = self.assertCosts(
                """
                void tick(){}
                void solve(int n){
                    for(int i=0;i<n;i++)
                        tick(); // @body
                }
            """,
                body="n",
            )
        self.assertEqual(result["stats"]["size_inconclusive"], 1)
