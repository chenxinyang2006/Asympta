"""Event counts, guard equivalences, resets and nested sums."""

import re

from tests.checks import StaticTest


class ProgressTests(StaticTest):
    def test_coupled_updates_equivalent_rewrites(self):
        for loop, skip, update in (
            ('for(int t=0;t<n;++t){', 'if(c<i){++c;continue;}', 's+=i; i+=s;'),
            ('int t=0; while(t<n){ ++t;', 'if(!(c>=i)){c=c+1;continue;}', 's=i+s; i=s+i;'),
            ('for(int t=0;t<n;++t){', 'if(c>=i){}else{++c;continue;}', 'int u=3; s+=i; ++u; i+=s;'),
        ):
            with self.subTest(loop=loop, skip=skip):
                src = f"""
                    void tick(){{}}
                    void solve(int n){{
                        int c=0,i=1,s=0;
                        {loop}
                            tick(); // @outer
                            {skip}
                            tick(); // @visit
                            for(int j=0;j<i;++j)
                                tick(); // @work
                            c-=i;
                            {update}
                        }}
                    }}
                """
                self.assertCosts(re.sub(r'\bc\b', 'credit', src), outer='n', visit='log', work='n')

    def test_skip_and_destroy_progress(self):
        for refill, update, bound in (
            ('++c;', '++i;', 'n^(1/2)'),
            ('++c;', 'i+=s; ++s;', 'n^(1/3)'),
            ('++c;', 's+=i; i+=s;', 'log'),
            ('++c; i=1;', 's+=i; i+=s;', 'n'),
            # The last subtraction restores i+s=1. Each hit now costs one
            # more refill, giving a triangular total, not exponential growth.
            ('++c;', 's+=i; i+=s; s-=i;', 'n^(1/2)'),
        ):
            with self.subTest(refill=refill, update=update):
                self.assertCosts(
                    f"""
                    void tick(){{}}
                    void solve(int n){{
                        int c=0,i=1,s=0;
                        for(int t=0;t<n;++t){{
                            if(c<i){{{refill} continue;}}
                            tick(); // @visit
                            c-=i; {update}
                        }}
                    }}
                """,
                    visit=bound,
                )

    def test_unbounded_skipped_visits_can_still_bound_a_site(self):
        self.assertCosts(
            """
            void tick(){}
            void solve(int n,int m,const int *data){
                int i=1,s=0;
                for(int t=0;t<m;++t){
                    tick(); // @all
                    if(!data[t] || s>=n)continue;
                    tick(); // @sparse
                    s+=i; i+=s;
                }
            }
        """,
            all='unknown',
            sparse='log',
        )

    def test_resets(self):
        for initial, test, advance, update, order in (
            ('int r=1,d=3;', 't==r', 'r+=d; d+=2;', '++i;', 'n^(3/4)'),
            ('int r=1;', 't==r', 'r+=r;', 's+=i; i+=s;', 'log^(2)'),
            ('int r=p,u=1;', 't==r && u<n', 'r+=p; u+=u;', '++i;', 'n^(1/2) log^(1/2)'),
            ('int r=1;', 't==r', 'r+=r;', '++i;', 'n^(1/2)'),
        ):
            with self.subTest(order=order):
                self.assertCosts(
                    f"""
                    void tick(){{}}
                    void solve(int n,int p){{
                        int c=0,i=1,s=0;
                        {initial}
                        for(int t=0;t<n;++t){{
                            if({test}){{{advance} c=0;i=1;s=0;continue;}}
                            if(c<i){{++c;continue;}}
                            tick(); // @visit
                            for(int j=0;j<i;++j)
                                tick(); // @work
                            c-=i;{update}
                        }}
                    }}
                """,
                    visit=order,
                    work='n',
                )

    def test_terminal_and_infeasible(self):
        self.assertCosts(
            """
            void tick(){}
            void solve(int n){
                for(int i=0;i<n;++i){
                    if(i<n-1)continue;
                    if(i<n-1)
                        tick(); // @dead
                    tick(); // @last
                    for(int j=0;j<n;++j)
                        tick(); // @work
                    break; // @leave
                }
            }
        """,
            dead='zero',
            last='1',
            work='n',
            leave=('break', '1'),
        )

    def test_power_caps(self):
        for test, order in (
            ('x*x<=n', 'n^(1/2)'),
            ('x<=n/x', 'n^(1/2)'),
            ('x*x*x*x<=n', 'n^(1/4)'),
            ('x<=n/(x*x)', 'n^(1/3)'),
            ('x*(n-x)<=n && x<=n', '1'),
        ):
            with self.subTest(test=test):
                self.assertCosts(
                    f"""
                    void tick(){{}}
                    void solve(int n){{
                        for(int x=1;{test};++x)
                            tick(); // @work
                    }}
                """,
                    work=order,
                )

    def test_inverse_sums_with_skips_and_resets(self):
        for guard, step, denom, bound in (
            ('', '++i', 'i', 'n log'),
            ('if(!a[t])continue;', '++i', 'i', 'n log'),
            ('if(!a[t])continue;', 'i*=2', 'i', 'n'),
            ('', '++i', 'i*(i+1)', 'n'),
            ('if(!a[t]){i=1; continue;}', '++i', 'i', 'n^(2)'),
            ('', 'i+=0', 'i', 'n^(2)'),
        ):
            with self.subTest(guard=guard, step=step, denom=denom):
                self.assertCosts(
                    f"""
                    void tick(){{}}
                    void solve(int n,const int* a){{
                        int i=1;
                        for(int t=0;t<n;++t){{
                            {guard}
                            int q=n/({denom});
                            for(int j=0;j<q;++j)
                                tick(); // @work
                            {step};
                        }}
                    }}
                """,
                    work=bound,
                )

    def test_variable_remainder_range_and_pair_count_fallback(self):
        for a, d, test, order in (
            ('u', 'v', 'x%d==0', 'n^(2)'),
            ('u', 'v', '!(x%d>2)', 'n^(2)'),
            ('u', 'v', 'x%d>=d', 'zero'),
            ('u', 'v', 'x%d==0 || allow', 'n^(2)'),
            ('0', 'v', 'x%d==0', 'n^(2)'),
            ('u', '1', 'x%d==0', 'n^(2)'),
        ):
            with self.subTest(a=a, d=d, test=test):
                self.assertCosts(
                    f"""
                    void touch(){{}}
                    void solve(int n,bool allow){{
                        for(int u=1;u<=n;++u){{
                            int x={a};
                            for(int v=n;v>0;--v){{
                                int d={d};
                                if({test}) // @tests
                                    touch(); // @hits
                            }}
                        }}
                    }}
                """,
                    tests=('if_cond', 'n^(2)'),
                    hits=order,
                )

    def test_variable_strides(self):
        self.assertCosts(
            """
            void tick(){}
            void solve(int n){
                for(int u=1;u<=n;++u){
                    for(int v=0;v<n;v+=u)
                        tick(); // @work
                }
            }
        """,
            work='n log',
        )
