void tick();

void solve(int n, int m) {
    for (int i = 0; i < n; ++i)
        tick();

    // m 与 n 的关系未知
    for (int j = 0; j < m; ++j)
        tick();
}
