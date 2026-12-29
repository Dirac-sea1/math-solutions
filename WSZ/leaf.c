/* Independent minimum check. Compile as C99 or later. */
extern int printf(const char *, ...);

typedef long long Cost;
enum { LIMIT = 1622 };
static Cost q[LIMIT], b[LIMIT], a[LIMIT], p[LIMIT];

/* One sweep at a fixed total degree d. All reads of b precede updates. */
static int improve(int n, int d)
{
    for (int i = 1; i <= n - 2; ++i)
        p[i] = a[i] = b[i] + d * q[i];

    /* p[t] is the best cost for j children of total size t.
       Descending t keeps all p[t-i] on the previous row.
       A smallest part i is at most t/j. */
    for (int j = 2; j <= d - 1; ++j) {
        for (int t = n - 2; t >= j; --t) {
            Cost best = a[1] + p[t-1];
            for (int i = 2; i <= t / j; ++i) {
                Cost cost = a[i] + p[t-i];
                if (cost < best) best = cost;
            }
            p[t] = best;
        }
    }
    int changed = 0;
    for (int s = d; s < n; ++s) {
        Cost cost = d * q[s] + p[s-1];
        if (cost < b[s]) {
            b[s] = cost;
            changed = 1;
        }
    }
    return changed;
}

static int check(int n, Cost expected)
{
    /* Feasible stars with a parent edge at the central vertex. */
    for (int s = 1; s < n; ++s) {
        q[s] = (Cost)s * (n - s);
        b[s] = s * q[s] + (Cost)(s - 1) * (s + 1) * (n - 1);
    }
    /* Warm start only. No restriction on the degree in the final test. */
    for (int pass = 0; pass < n; ++pass) {
        int changed = 0;
        for (int d = 2; d <= 6 && d < n; ++d) changed |= improve(n, d);
        if (!changed) break;
    }
    Cost peak = 0;
    for (int s = 1; s < n; ++s)
        if (b[s] > peak) peak = b[s];

    /* A vertex of degree d alone pays at least d*d*(n-1). */
    int d = 2;
    for (; d < n && (Cost)d * d * (n - 1) <= peak; ++d)
        if (improve(n, d)) return 1;

    /* A leaf root contributes n-1. Its only child has order n-1. */
    Cost answer = b[n-1] + q[1];
    printf("n=%d  peak=%lld  last_degree=%d  minimum=%lld\n",
           n, peak, d - 1, answer);
    return answer != expected;
}

int main(void)
{
    return check(3, 12) || check(4, 34) || check(5, 72) || check(6, 130)
        || check(7, 204) || check(8, 306)
        || check(900, 28056932) || check(1622, 102363804);
}
