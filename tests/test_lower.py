"""Semantics of test evaluation, storage, binding and initialization, in isolation."""

from tests.checks import StaticTest


class LowerTests(StaticTest):
    def drain(self, setup, head='', order='n', guard='true', params='int n'):
        return self.assertCosts(
            f"""
            {head}
            void solve({params}) {{
                {setup}
                if ({guard})
                    while (x>0) --x; // @remaining
            }}
        """,
            remaining=('loop_cond', order),
        )

    def test_condition_declaration_side_effects(self):
        for loop in ('while(int t={init})', 'for(;int t={init};)'):
            for init in ('(x=n)', 'set(x,n)'):
                with self.subTest(loop=loop, init=init):
                    self.drain(
                        'int x=0; ' + loop.format(init=init) + '{break;}',
                        'int set(int& r,int v){r=v;return 0;}',
                    )

    def test_final_check_and_call_inventory(self):
        for loop in ('while(int q=next(x))', 'for(;int q=next(x);)'):
            with self.subTest(loop=loop):
                source = f"""
                    int next(int& x) {{
                        return x--; // @helper
                    }}
                    void solve(int n) {{
                        int x=n;
                        {loop} // @call
                            if(q==0) break; // @body
                    }}
                """
                self.assertCosts(
                    source, helper=('return', 'n'), call=('call', 'n'), body=('if_cond', 'n')
                )

    def test_cast_precedes_arithmetic(self):
        for cast in ('static_cast<bool>(2)', 'bool(2)', 'b'):
            for op, guard in (
                ('/', 'v==n'),
                ('*', 'v==n'),
                ('%', 'v==0 && n%2==1'),
                ('>>', 'v==n/2'),
                ('<<', 'v==2*n'),
            ):
                with self.subTest(cast=cast, op=op):
                    self.drain(f'bool b=2; int v=n{op}{cast}, x=n;', guard=guard)

    def test_binding_has_identity_or_owns_a_value(self):
        self.drain('const bool& b=n;int x=n;', guard='b==1')
        for actual, order in (('static_cast<int>(n)', 'n'), ('n+0', 'n'), ('(n)', '1')):
            with self.subTest(init=actual):
                self.drain(f'const int& saved={actual}; n=0; int x=saved;', order=order)
                self.drain(
                    f'use({actual},n); int x=n;',
                    'void use(const int& saved,int& r){r=0; r=saved;}',
                    order,
                )

    def test_construction_writes_to_caller(self):
        for init, fields in [
            ('(x,n)', 'int a; Write(int& r,int v):a(r=v){}'),
            ('(x,n)', 'Write(int& r,int v){r=v;}'),
            ('{x,n}', 'int& r; int v; int a=(r=v);'),
        ]:
            with self.subTest(fields=fields):
                self.drain(f'int x=0; Write w{init};', 'struct Write{' + fields + '};')

    def test_fields_and_receiver_identity(self):
        head = 'struct Box{int k; int get() const{return k;} void put(int v){k=v;} };'
        for val in ('a.k', 'a.get()', 'b.get()'):
            with self.subTest(read=val):
                self.drain(
                    'Box a{0}, b{1}; a.put(n); int x=' + val + ';',
                    head,
                    '1' if val.startswith('b') else 'n',
                )

    def test_temporary_does_not_expose_operands(self):
        self.drain('int x=n; opaque(x+1);', 'void opaque(int&&);')
        self.drain('int x=n; opaque(static_cast<int&&>(x));', 'void opaque(int&&);', 'unknown')

    def test_length_transfers(self):
        head = '#include <vector>\nusing V=std::vector<int>; struct Box{V v;};'
        for stmt in (
            'V a(n);',
            'V b(n); V a; a=b;',
            'V a; a.assign(n,0);',
            'Box b{V(n)}; auto& a=b.v;',
            'Box b{}; b.v.resize(n); V& a=b.v;',
        ):
            with self.subTest(stmt=stmt):
                self.drain(stmt + ' int x=a.size();', head)

    def test_constant_scope(self):
        self.drain('int x=scale*n;', 'constexpr int scale=2;')
        self.assertCosts(
            """
            void solve(int n){
                int k=1;
                while(n>0)
                    n>>=k; // @step
            }
        """,
            step='log',
        )
        self.drain('int x=m;', params='int n,int m', order='unknown')

    def test_return_from_loop(self):
        self.drain('int x=id(n);', 'int id(int m){while(m>1){return m;}return 1;}')
