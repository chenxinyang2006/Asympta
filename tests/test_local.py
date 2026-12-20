"""The influence of unsupported data and memory effects is local to a site."""

import json

from asympta import analyze
from tests.checks import StaticTest


class LocalTests(StaticTest):
    def test_independent_regions_and_unknown_data(self):
        self.assertCosts(
            """
            void tick(){}
            void solve(int n,int m,const int *a) {
                for(int i=0;i<m;++i)
                    tick(); // @other
                for(int j=0;j<n;++j){
                    if(!a[j]) continue;
                    tick(); // @selected
                }
                for(int k=0;k<a[0];++k)
                    tick(); // @dependent
            }
        """,
            other='unknown',
            selected='n',
            dependent='unknown',
        )

    def test_short_circuit_and_ternary(self):
        self.assertCosts(
            """
            int f(){return 0;}
            void solve(int n){
                for(int i=0;i<n;++i) {
                    if(i<0 && f()) break; // @unreachable
                    if(i>0 || f()) continue; // @once
                    int z=i==0 ? 4 : 7; // @choice
                }
            }
        """,
            unreachable=('logic_rhs', 'zero'),
            once=('logic_rhs', '1'),
            choice=('else_expr', 'zero'),
        )

    def test_unevaluated_and_unrelated_statement(self):
        self.assertCosts(
            """
            void tick(){}
            void solve(int n,int tag) {
                int i=0;
                while(i<n) {
                    (void)sizeof(++i);
                    switch(tag){case 0: ++tag; break; default: --tag;}
                    ++i; // @work
                }
                for(int k=n;k>0;k/=2)
                    tick(); // @later
            }
        """,
            work='n',
            later='log',
        )

    def test_opaque_store_and_unknown_callee(self):
        self.assertCosts(
            """
            void change(int&);
            void read(int);
            void tick(){}
            void solve(int n,int *a){
                int i=0;
                while(i<n)
                    a[i++]=0; // @index
                for(int j=0;j<n;++j)
                    read(j); // @pure
                for(int k=0;k<n;++k)
                    change(k); // @clobbered
                int x=0;
                int *p=&x;
                while(x<n){
                    *p=a[x]; // @escaped
                    ++x;
                }
                for(int s=0;s<n;++s)
                    tick(); // @independent
            }
        """,
            index='n',
            pure='n',
            clobbered='unknown',
            escaped='unknown',
            independent='n',
        )

    def test_references_and_replenished_budget(self):
        for actual, cost in [('spent', 'n'), ('left', 'n^(2)'), ('b ? left : spent', 'n^(2)')]:
            with self.subTest(actual=actual):
                self.assertCosts(
                    f"""
                    void tick(){{}}
                    void drain(int n,int &x,int &y){{
                        for(int u=0;u<n && x>0;++u){{
                            --x; ++y;
                            tick(); // @work
                        }}
                    }}
                    void solve(int n,bool b){{
                        int left=n,spent=0;
                        for(int i=0;i<n;++i)drain(n,left,{actual});
                    }}
                """,
                    work=cost,
                )

    def test_sum_over_all_calls(self):
        for size, cost in [('n', 'n^(2)'), ('m', 'unknown')]:
            with self.subTest(size=size):
                self.assertCosts(
                    f"""
                    void tick(){{}}
                    void scan(int k){{
                        for(int i=0;i<k;++i)
                            tick(); // @all
                    }}
                    void solve(int n,int m){{
                        scan(n);
                        for(int j=0;j<n;++j)scan({size});
                    }}
                """,
                    all=cost,
                )

    def test_early_return_limited_by_function_activations(self):
        self.assertCosts(
            """
            int search(int n,const int *a){
                for(int i=0;i<n;++i)
                    for(int j=i;j<n;++j)
                        if(a[i]==a[j])
                            return j; // @found
                return -1;
            }
            void solve(int n,const int *a){
                for(int k=0;k<n;++k)search(n,a);
            }
        """,
            found=('return', 'n'),
        )

    def test_loop_test_including_last_invocation(self):
        self.assertCosts(
            """
            void tick(){}
            bool ready(int k,int n){
                if(k==n){
                    for(int i=0;i<n;++i)
                        tick(); // @last
                }
                return k<n;
            }
            void solve(int n){
                int k=0;
                while(ready(k,n)) ++k; // @test
            }
        """,
            last='n',
            test=('loop_cond', 'n'),
        )

    def test_shared_cursor_and_stack(self):
        self.assertCosts(
            """
            void solve(int n,const int *a) {
                int pos=0,top=0;
                while(pos<n){
                    while(pos<n && a[pos])
                        ++pos; // @moves
                    if(pos<n)++pos;
                }
                for(int i=0;i<n;++i){
                    while(top>0 && a[top-1])
                        --top; // @pops
                    ++top;
                }
            }
        """,
            moves='n',
            pops='n',
        )

    def test_container_length_and_range(self):
        self.assertCosts(
            """
            #include <vector>
            void tick(){}
            void add(std::vector<int>& v,int x){v.push_back(x);}
            void solve(int n,const int *a) {
                std::vector<int> v;
                for(int i=0;i<n;++i)
                    if(a[i])add(v,i);
                for(int x:v) // @cond
                    tick(); // @range
                while(!v.empty())
                    v.pop_back(); // @drain
            }
        """,
            cond=('loop_cond', 'n'),
            range='n',
            drain='n',
        )

    def test_linear_relations_on_loop_exit(self):
        self.assertCosts(
            """
            void tick(){}
            void solve(int n) {
                for(int m=1;m<=n;++m){
                    int stride=1;
                    while(stride<=m/2)stride*=2;
                    for(int j=0;j<m;j+=stride)
                        tick(); // @short
                }
                int k=0,w=1;
                while(k<n){
                    tick(); // @batches
                    k+=(w<n-k?w:n-k);
                    ++w;
                }
            }
        """,
            short='n',
            batches='n^(1/2)',
        )

    def test_json_and_custom_entry(self):
        src = '// 字节列\n\nvoid handle(int size){for(int x=0;x<size;++x){ ++x; }}\n'
        out = analyze(src, entry='handle', size='size')
        result = json.loads(json.dumps(out, allow_nan=False))
        self.assertEqual((result['entry'], result['size']), ('handle', 'size'))
        self.assertEqual([row['line'] for row in result['lines']], [1, 2, 3])
        points = result['lines'][2]['points']
        stmt, = [p for p in points if p['kind'] == 'stmt']
        self.assertEqual(stmt['column'], src.splitlines()[2].index('++x;') + 1)
        self.assertEqual((stmt['order'], stmt['a'], stmt['b']), ('regular', 1, 0))
        self.assertTrue(
            all(
                p['bound_kind'] in ('rule', 'unknown')
                for row in out['lines']
                for p in row['points']
            )
        )

    def test_exhausted_budget_does_not_invent_a_loop_bound(self):
        out = analyze('void solve(int n){for(int i=0;i<n;++i)++i;}', seconds=0)
        self.assertTrue(
            all(
                p['order'] == 'unknown'
                for p in out['lines'][0]['points']
                if p['kind'] in ('loop_cond', 'stmt')
            )
        )
