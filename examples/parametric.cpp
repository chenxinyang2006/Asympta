void tick();

void solve(int n) {
    for (int i = 1; i <= n; ++i) {
        int j = 0, s = 0;
        while (s < n) {
            j += i;
            s += j;
            tick();
        }
    }
}
