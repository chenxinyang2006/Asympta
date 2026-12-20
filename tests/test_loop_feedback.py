"""Interaction of nested loop summaries, progress and per-activation costs."""

from tests.checks import StaticTest


class LoopFeedbackTests(StaticTest):
    def test_tests_follow_their_own_activation_series(self):
        for guard, check, body in [
            ('i*j*k <= n', 'n log^(2)', 'n log^(2)'),
            ('k*j*i <= n', 'n log^(2)', 'n log^(2)'),
            ('k <= 0', 'n log', 'zero'),
        ]:
            with self.subTest(guard=guard):
                self.assertCosts(
                    f"""
                    void tick();
                    void solve(int n) {{
                        for (int i=1; i<=n; ++i)
                            for (int j=1; i*j<=n; ++j)
                                for (int k=1; {guard}; ++k) // @check
                                    tick(); // @body
                    }}
                    """,
                    check=('loop_cond', check),
                    body=body,
                )

    def test_four_nested_scales(self):
        self.assertCosts(
            """
            void tick();
            void solve(int n) {
                for (int i=1; i<=n; ++i)
                    for (int j=1; i*j<=n; ++j)
                        for (int k=1; i*j*k<=n; ++k)
                            for (int l=1; i*j*k*l<=n; ++l) // @check
                                tick(); // @body
            }
            """,
            seconds=15,
            check=('loop_cond', 'n log^(3)'),
            body='n log^(3)',
        )

    def test_shared_budget_in_both_directions(self):
        for initial, guard, step in [
            ('n', 'left > 0', 'left -= j'),
            ('0', 'left < n', 'left += 2*j+1'),
        ]:
            with self.subTest(step=step):
                self.assertCosts(
                    f"""
                    void tick();
                    void solve(int n) {{
                        int left = {initial};
                        for (int i=1; {guard}; ++i) {{ // @outer
                            for (int j=1; j<=i && {guard}; ++j) {{ // @inner
                                {step};
                                tick(); // @body
                            }}
                        }}
                    }}
                    """,
                    outer=('loop_cond', 'n^(1/2)'),
                    inner=('loop_cond', 'n'),
                    body='n',
                )

    def test_budget_is_an_affine_coordinate(self):
        # The extra input w need not have any bound in terms of n.
        self.assertCosts(
            """
            void tick();
            void solve(int n, int w) {
                int x=n, y=0;
                for (int i=1; x-2*y>0; ++i) {
                    for (int j=1; j<=i && x-2*y>0; ++j) {
                        x += 2*w-j;
                        y += w;
                        tick(); // @body
                    }
                }
            }
            """,
            body='n',
        )

    def test_replenished_budget_cannot_pay_for_all_rows(self):
        for guard, cost in [('left>0', 'unknown'), ('i<=n && left>0', 'n^(3/2)')]:
            with self.subTest(guard=guard):
                self.assertCosts(
                    f"""
                    void tick();
                    void solve(int n) {{
                        int left=n;
                        for (int i=1; {guard}; ++i) {{
                            for (int j=1; j<=i && left>0; ++j) {{
                                left -= j;
                                tick(); // @body
                            }}
                            left=n;
                        }}
                    }}
                    """,
                    body=cost,
                )

    def test_sibling_order_does_not_hide_a_header_bound(self):
        work = """
            for (int k=0; k<i*i; ++k)
                tick(); // @body
        """
        spend = """
            for (int j=1; j<=i && left>0; ++j)
                left -= j;
        """
        for loops in [work + spend, spend + work]:
            with self.subTest(loops=loops):
                self.assertCosts(
                    f"""
                    void tick();
                    void solve(int n) {{
                        int left=n;
                        for (int i=1; left>0; ++i) {{
                            {loops}
                        }}
                    }}
                    """,
                    body='n^(3/2)',
                )

    def test_header_bound_reaches_grandchildren(self):
        self.assertCosts(
            """
            void tick();
            void solve(int n) {
                int left=n;
                for (int i=1; left>0; ++i) {
                    for (int a=0; a<i; ++a)
                        for (int k=0; k<i*i; ++k)
                            tick(); // @body
                    for (int j=1; j<=i && left>0; ++j)
                        left -= j;
                }
            }
            """,
            seconds=15,
            body='n^(2)',
        )

    def test_revisited_exit_updates_the_next_sibling(self):
        self.assertCosts(
            """
            void tick();
            void solve(int n) {
                int left=n;
                for (int i=1; left>0; ++i) {
                    int q=0;
                    for (int k=0; k<i*i; ++k) ++q;
                    for (int l=0; l<q; ++l)
                        tick(); // @body
                    for (int j=1; j<=i && left>0; ++j)
                        left -= j;
                }
            }
            """,
            seconds=15,
            body='n^(3/2)',
        )

    def test_later_exit_is_not_an_earlier_entry_fact(self):
        # For flag != 0 the first child runs n times in each of n rows.
        result = self.assertCosts(
            """
            void tick();
            void solve(int n, int flag) {
                int left=n;
                for (int i=1; i<=n && left>0; ++i) {
                    for (int k=0; k<left; ++k)
                        tick(); // @body
                    while (left>0) --left;
                    if (flag) left=n;
                }
            }
            """,
            body='n^(2)',
        )
        self.assertGreater(result['stats'].get('loop_revisits', 0), 0)
        self.assertNotIn('feedback_limit', result['stats'])
