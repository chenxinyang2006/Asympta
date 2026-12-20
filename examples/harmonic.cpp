void tick();

void solve(int n) {
    // 依次枚举步长 i
    for (int i = 1; i <= n; ++i) {
        // 每次前进 i 个位置
        for (int j = 0; j < n; j += i) {
            tick();
        }
    }
}
