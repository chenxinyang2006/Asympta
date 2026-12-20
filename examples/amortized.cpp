void tick();

void solve(int n) {
    int cap = 1;
    for (int i = 0; i < n; ++i) {
        if (i == cap) {
            for (int j = 0; j < cap; ++j)
                tick();
            cap *= 2;
        }
    }
}
