void tick();

void solve(int n, const int *a) {
    int x = 0, y = 0;
    for (int i = 0; i < n; ++i) {
        int w = a[i] ? n * n : 1;
        x += 7 * w + i;
        y += w;
    }

    for (int j = 0; j < x - 7 * y; ++j)
        tick();
}
