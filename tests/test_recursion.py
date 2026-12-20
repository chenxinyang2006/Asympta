"""Call multiplicity, work per node and value summaries."""

from tests.checks import StaticTest


class RecursiveTests(StaticTest):
    def test_exclusive_siblings_and_overshoot(self):
        self.assertCosts(
            """
            int dive(int x,const int* a){
                if(x<=0)
                    return 1; // @leaf
                if(a[x-1])return dive(x-3,a);
                return dive(x-1,a); // @edge
            }
            int solve(int n,const int* a){return dive(n,a);}
        """,
            leaf=('return', '1'),
            edge=('return', 'n'),
        )

    def test_repeated_calls_inside_bounded_loop(self):
        self.assertCosts(
            """
            int solve(int n){
                if(n<4)
                    return 1; // @leaf
                int z=0;
                for(int i=0;i<2;++i)
                    z+=solve(n/4); // @calls
                return z;
            }
        """,
            leaf=('return', 'n^(1/2)'),
            calls='n^(1/2)',
        )

    def test_work_at_different_scales(self):
        for update, order in (
            ('int k=1;k<m;k+=1', 'n log'),
            ('int k=1;k*k<m;k+=1', 'n'),
            ('int k=1;k<m;k*=2', 'n'),
        ):
            with self.subTest(update=update):
                self.assertCosts(
                    f"""
                    void tick(){{}}
                    int f(int m){{
                        if(m<2)return 0;
                        for({update})
                            tick(); // @work
                        return f(m/2)+f(m-m/2);
                    }}
                    void solve(int n){{f(n);}}
                """,
                    work=order,
                )

    def test_nonuniform_partitions(self):
        for split, cost in (
            ('(m+1)/3', 'n log'),
            ('a[m-1] ? 1 : m/2', 'n^(2)'),
        ):
            with self.subTest(split=split):
                self.assertCosts(
                    f"""
                    void tick(){{}}
                    int visit(int m,const int* a){{
                        if(m<=1)
                            return 1; // @leaf
                        for(int i=0;i<m;++i)
                            tick(); // @work
                        int left={split};
                        return visit(left,a)+visit(m-left,a);
                    }}
                    int solve(int n,const int* a){{return visit(n,a);}}
                """,
                    leaf=('return', 'n'),
                    work=cost,
                )

    def test_recursive_return_flows_to_loop(self):
        self.assertCosts(
            """
            void tick(){}
            int depth(int m){
                if(m==0)return 0;
                return 1+depth(m/3); // @calls
            }
            void solve(int n){
                int h=depth(n);
                for(int i=0;i<h*h*h;++i)
                    tick(); // @work
            }
        """,
            calls=('return', 'log'),
            work='log^(3)',
        )

    def test_call_count_is_not_automatically_a_value_bound(self):
        self.assertCosts(
            """
            void tick(){}
            int huge(int m){
                if(m<=1)return 1;
                return 3*huge(m/2); // @calls
            }
            void solve(int n){
                int h=huge(n);
                for(int i=0;i<h;++i)
                    tick(); // @work
            }
        """,
            calls=('return', 'log'),
            work='unknown',
        )

    def test_collapsed_recursive_cycle(self):
        self.assertCosts(
            """
            int a(int);
            int b(int m){if(m<=1)return 0; return a(m/2);}
            int a(int m){
                if(m<=1)return 1;
                return b(m-1); // @edge
            }
            int solve(int n){return a(n);}
        """,
            edge=('return', 'log'),
        )

    def test_unbounded_siblings_do_not_block_caller(self):
        self.assertCosts(
            """
            void tick(){}
            int f(int x) {
                if(x<2)return 1;
                int sum=0;
                for(int k=0;k<x;++k)
                    sum+=f(x/2); // @many
                return sum;
            }
            int solve(int n){
                int value=f(n);
                for(int i=0;i<n;++i)
                    tick(); // @caller
                return value;
            }
        """,
            many='unknown',
            caller='n',
        )

    def test_no_polynomial_claim_from_depth_alone(self):
        self.assertCosts(
            """
            int solve(int n){
                if(n<2)return 1;
                return solve(n-1)+solve(n-2); // @tree
            }
        """,
            tree=('return', 'unknown'),
        )

    def test_commensurate_powers_and_strict_mass_loss(self):
        self.assertCosts(
            """
            int count(int x){
                if(x<8)
                    return 1; // @leaves
                return count(x/8)+count(x/8);
            }
            int run(int x){
                if(x<2)return 0;
                int z=0;
                for(int k=0;k<x;++k)
                    ++z; // @linear
                return z+run(x/2)+run(x/4);
            }
            int solve(int n){return count(n)+run(n);}
        """,
            leaves=('return', 'n^(1/3)'),
            linear='n',
        )
