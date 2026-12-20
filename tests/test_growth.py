"""Per-activation growth certificates and their consumers. Static analysis only."""

import time
from fractions import Fraction
from math import inf
from unittest import TestCase
from unittest.mock import patch

from asympta.bounds.orders import LOG, ONE, ZERO, N
from asympta.core.ir import TRUE
from asympta.core.smt import Inconclusive
from asympta.engine import Engine
from asympta.frontend.clang import Program
from asympta.frontend.lower import Model
from asympta.transitions.growth import PowerBound, degree, walks
from asympta.transitions.series import sum_power
from tests.checks import StaticTest


class GrowthAlgebraTests(TestCase):
    def test_paths_reachable_from_different_seeds(self):
        edges = {'x': ['x', 'z'], 'y': ['z'], 'z': ['t'], 'w': ['w']}
        self.assertEqual(walks(edges, ['y'])['t'], ('y', 'z', 't'))
        for order in (['x', 'y'], ['y', 'x']):
            paths = walks(edges, order)
            self.assertEqual(degree(paths['t']), inf)
            self.assertNotIn('w', paths)

    def test_inverse_powers_include_the_cost_of_each_activation(self):
        half = (Fraction(1, 2), 0)
        for rank, expected in ((1, N), (2, (Fraction(1, 2), 1)), (3, half), (inf, half)):
            no_start = PowerBound(N, 2, ('d',), ZERO)
            self.assertEqual(sum_power(no_start, N, rank).peak(), expected)
            self.assertEqual(sum_power(PowerBound(N, 2, ('d',)), N, rank).peak(), N)
        # A factor left for an outer loop survives the first summation.
        two = PowerBound(N, 1, ('x', 'y'), ZERO)
        inner = sum_power(two, N, 1, ('x',))
        self.assertEqual(inner.factors, ('x',))
        self.assertEqual(sum_power(inner, N, 1).peak(), (1, 2))
        self.assertEqual(sum_power(PowerBound(ONE, 1, ('d',)), LOG, 2).peak(), LOG)


class GrowthTests(StaticTest):
    def test_caller_receives_a_path_with_a_fixed_input_and_its_scope(self):
        model = Model(
            Program("""
            void solve(int n){
                for(int i=1;i<=n;++i){
                    int j=0,s=0;
                    while(s<n){j+=i; s+=j;}
                }
            }
        """),
            'solve',
            'n',
        )
        Engine(model, time.monotonic() + 10).run()
        parent, child = model.regions
        growth = child.contract.growth[TRUE]
        self.assertIs(growth.region, child)
        self.assertEqual(growth.event, TRUE)
        self.assertIs(child.parent, parent)
        step = next(x for k, x in child.initial.items() if model.c.names[k] == 'i')
        self.assertTrue(
            any(
                b.span == N
                and b.factors == (step,)
                and b.degree == 2
                and b.path == ('j', 's')
                and b.startup == ONE
                for b in growth.bounds
            )
        )

    def test_activation_parameters_survive_multiple_edges_and_reordering(self):
        for update, end, expected in (
            ('a+=i;', 'a', 'n log'),
            ('a+=i; b+=a;', 'b', 'n^(3/4)'),
            ('b+=a; a+=i;', 'b', 'n^(3/4)'),
            ('a+=i*i; b+=a;', 'b', 'n^(1/2) log'),
            ('c+=b; b+=a; a+=i;', 'c', 'n^(2/3)'),
        ):
            with self.subTest(update=update):
                self.assertCosts(
                    f"""
                    void tick(){{}}
                    void solve(int n){{
                        for(int i=1;i*i<=n;++i){{
                            int a=0,b=0,c=0;
                            while({end}<n){{
                                tick(); // @work
                                {update}
                            }}
                        }}
                    }}
                """,
                    work=expected,
                    seconds=15,
                )

    def test_activation_count_reaches_later_control_flow(self):
        self.assertCosts(
            """
            void tick(){}
            void solve(int n){
                int x=0;
                for(int i=1;i<=n;++i){
                    int j=0,s=0;
                    while(s<n){ // @cond
                        ++x; // @update
                        j+=i;
                        s+=j;
                    }
                }
                for(int k=0;k<x;++k)
                    tick(); // @later
            }
        """,
            cond=('loop_cond', 'n'),
            update='n',
            later='n',
        )

    def test_opposite_directions_and_equivalent_quotients(self):
        for start, test, step, denominator in (
            ('1', 'i<=n', '++i', 'i'),
            ('n', 'i>0', '--i', 'i'),
            ('0', 'i<n', '++i', 'n-i'),
        ):
            with self.subTest(denominator=denominator, step=step):
                self.assertCosts(
                    f"""
                    void tick(){{}}
                    void solve(int n){{
                        for(int i={start};{test};{step}){{
                            int q=n/({denominator});
                            for(int j=0;j<q;++j)
                                tick(); // @bound
                            for(int j=0;j<n/({denominator});++j)
                                tick(); // @inline
                        }}
                    }}
                """,
                    bound='n log',
                    inline='n log',
                )

    def test_implicit_denominator_does_not_use_elapsed_iterations(self):
        for skip, expected in (
            ('if(!a[t]) continue;', 'n'),
            ('if(!a[t]){i=s=0;continue;}', 'n^(2)'),
        ):
            with self.subTest(skip=skip):
                self.assertCosts(
                    f"""
                    void tick(){{}}
                    void solve(int n, const int* a){{
                        int i=0,s=0;
                        for(int t=0;t<n;++t){{
                            {skip}
                            ++i; s+=i;
                            for(int j=0;j<n;j+=s)
                                tick(); // @work
                        }}
                    }}
                """,
                    work=expected,
                )

    def test_step_must_hold_on_every_continuation(self):
        for change, expected in (
            ('++d;', 'n log'),
            ('d=1;', 'n^(2)'),
            ('d=0;', 'unknown'),
            ('if(flag)break;', 'n log'),
        ):
            with self.subTest(change=change):
                self.assertCosts(
                    f"""
                    void tick(){{}}
                    void solve(int n,bool flag){{
                        for(int i=1;i<=n;++i){{
                            int j=0,d=i;
                            while(j<n){{
                                tick(); // @body
                                j+=d; {change}
                            }}
                        }}
                    }}
                """,
                    body=expected,
                )

    def test_intermediate_guard_is_not_a_whole_loop_bound(self):
        self.assertCosts(
            """
            void tick(){}
            void solve(int n,bool flag){
                for(int i=1;i<=n;++i){
                    int j=0,s=0;
                    while(s<n){
                        tick(); // @uncapped
                        if(flag)continue;
                        tick(); // @selected
                        j+=i; s+=j;
                    }
                }
            }
        """,
            uncapped='unknown',
            selected='n',
        )

    def test_final_tests_and_descendants_have_different_multiplicities(self):
        self.assertCosts(
            """
            void tick(){}
            void solve(int n){
                for(int i=1;i<=n;++i){
                    for(int j=1;i*i*j*j<=n;++j){ // @tests
                        int t=0; // @direct
                        for(;t<n;++t)
                            tick(); // @descendant
                    }
                }
            }
        """,
            tests=('loop_cond', 'n'),
            direct=('decl', 'n^(1/2) log'),
            descendant='n^(3/2) log',
        )

    def test_all_nonzero_changes_must_be_covered(self):
        for extra, expected in (('', 'n log'), ('else if(flag)++x;', 'n^(2)')):
            with self.subTest(extra=extra):
                self.assertCosts(
                    f"""
                    void tick(){{}}
                    void solve(int n,bool flag){{
                        int x=0;
                        for(int i=1;i<=n;++i)
                            for(int j=1;j<=n;++j){{
                                if(i*j<=n)++x; {extra}
                            }}
                        for(int k=0;k<x;++k)
                            tick(); // @sum
                    }}
                """,
                    sum=expected,
                )

    def test_clipping_requires_a_common_event(self):
        for test, expected in (
            ('i*i*j<=n && i*j*j<=n', 'n^(2/3)'),
            ('(i*i*j<=n && i*j*j<=n) || flag', 'n^(2)'),
        ):
            with self.subTest(test=test):
                self.assertCosts(
                    f"""
                    void tick(){{}}
                    void solve(int n,bool flag){{
                        for(int i=1;i<=n;++i)
                            for(int j=1;j<=n;++j)
                                if({test})
                                    tick(); // @hit
                    }}
                """,
                    hit=expected,
                )

    def test_no_cancellation_at_zero(self):
        self.assertCosts(
            """
            void tick(){}
            void solve(int n){
                for(int i=0;i<=n;++i)
                    for(int j=1;i*j<=n;++j)
                        tick(); // @unbounded
            }
        """,
            unbounded='unknown',
        )

    def test_three_levels_are_summed_once_each(self):
        for limit in ('n/i/j', 'n/(i*j)'):
            with self.subTest(limit=limit):
                self.assertCosts(
                    f"""
                    void tick(){{}}
                    void solve(int n){{
                        for(int i=1;i<=n;++i)
                            for(int j=1;j<=n;++j)
                                for(int k=1;k<={limit};++k) // @tests
                                    tick(); // @work
                    }}
                """,
                    tests=('loop_cond', 'n^(2)'),
                    work='n log^(2)',
                )

    def test_optional_solver_failure_preserves_potential(self):
        with patch('asympta.transitions.progress.sum_costs', side_effect=Inconclusive):
            result = self.assertCosts(
                """
                void solve(int n,const int* a){
                    int j=0;
                    for(int i=0;i<n;++i)
                        while(j<n && a[j])
                            ++j; // @paid
                }
            """,
                paid='n',
            )
        self.assertGreater(result['stats']['series_inconclusive'], 0)

    def test_a_rare_event_can_still_observe_a_large_value(self):
        # Near either endpoint a product can be small. The last hit is at n.
        self.assertCosts(
            """
            void tick(){}
            void solve(int n){
                int last=0;
                for(int x=1;x<=n;++x){
                    if(x*(n-x)<=n){
                        last=x; // @hit
                    }
                }
                for(int k=0;k<last;++k)
                    tick(); // @later
            }
        """,
            hit='1',
            later='n',
        )

    def test_displacement_has_its_own_event(self):
        self.assertCosts(
            """
            void tick(){}
            void solve(int n){
                int x=0,s=0;
                for(int i=1;i<=n;++i){
                    if(i%2)continue;
                    x+=i;
                    s+=n/x;
                }
                for(int j=0;j<s;++j)
                    tick(); // @sum
            }
        """,
            sum='n',
        )

    def test_optional_solver_failure_preserves_the_unit_path(self):
        with patch('asympta.transitions.growth.Growth.seeds', side_effect=Inconclusive):
            result = self.assertCosts(
                """
                void tick(){}
                void solve(int n){
                    int i=0,s=0;
                    while(s<n){
                        tick(); // @body
                        ++i;s+=i;
                    }
                }
            """,
                body='n^(1/2)',
            )
        self.assertGreater(result['stats']['growth_inconclusive'], 0)
