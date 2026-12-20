"""Composition properties shared by values, guards, loops and function calls."""

from tests.checks import StaticTest


class CompositionTests(StaticTest):
    def test_observables_can_grow_while_the_components_have_no_size_bound(self):
        for a, b in [(3, 5), (-4, 11)]:
            with self.subTest(a=a, b=b):
                self.assertCosts(
                    f"""
                    void tick();
                    void solve(int n,int w,int z){{
                        int x=0,y=0,u=0,v=0;
                        while(x-({a})*y<n){{
                            u += z*({b})+x-y*({a}); v+=z;
                            x += ({a})*w+1; y+=w;
                        }}
                        for(int j=0;j<u-v*({b});++j)
                            tick(); // @sum
                    }}
                """,
                    sum='n^(2)',
                )

    def test_prefix_projection_and_mutually_exclusive_increments(self):
        self.assertCosts(
            """
            void tick();
            void solve(int n,int b){
                int x=0,y=0,s=0;
                while(s<n){
                    if(b)++x;else ++y;
                    s+=x+y;
                    tick(); // @body
                }
            }
        """,
            body='n^(1/2)',
        )

    def test_multiplicity_can_bound_a_change_in_another_coordinate(self):
        for reset, visits, total in [('', 'n', 'n^(2)'), ('j=0;', 'n^(2)', 'n^(3)')]:
            with self.subTest(reset=reset):
                self.assertCosts(
                    f"""
                    void tick();
                    void solve(int n){{
                        int j=0,x=0,y=0,q=n*n*n;
                        for(int i=1;i<=n;++i){{
                            if(i%2==0) continue;
                            {reset}
                            while(j<i){{
                                tick(); // @before
                                if(i%3==0) break;
                                ++j; // @update
                                x+=3*q+j;
                                y+=q;
                            }}
                        }}
                        for(int k=0;k<x-3*y;++k)
                            tick(); // @sum
                    }}
                """,
                    seconds=30,
                    before=visits,
                    update=visits,
                    sum=total,
                )

    def test_return_contract_can_control_later_siblings(self):
        for argument in ('m-a', 'm-m/2'):
            with self.subTest(argument=argument):
                self.assertCosts(
                    f"""
                    void tick();
                    int f(int m){{
                        if(m<=1)return m;
                        int a=f(m/2), b=f({argument});
                        for(int j=0;j<=b-a;++j)
                            tick(); // @total
                        return a+b;
                    }}
                    void solve(int n){{f(n);}}
                """,
                    total='n',
                )

    def test_finite_return_identities_do_not_prove_progress(self):
        self.assertCosts(
            """
            int f(int x){
                if(x==0)return 0; // @frames
                return f(x);
            }
            void solve(int n){f(n);}
        """,
            frames=('if_cond', 'unknown'),
        )
