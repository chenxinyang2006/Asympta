void tick();

void solve(int n) {
    int i = 1;
    int s = 0;
    while (s < n) {
        s += i;
        ++i;
        tick();
    }
}
