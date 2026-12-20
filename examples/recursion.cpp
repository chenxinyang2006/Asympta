void tick();

void solve(int n) {
    if (n <= 1) return;

    for (int i = 0; i < n; ++i)
        tick();

    solve(n / 2);
    solve(n / 2);
}
