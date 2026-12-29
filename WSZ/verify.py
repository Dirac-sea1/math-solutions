"""Reconstruct and check the unique optima. Python 3, standard library only."""

from itertools import combinations_with_replacement


def require(test):
    if not test:
        raise ValueError("certificate check failed")


def splits(h, j, t):
    """All possible first sizes for j positive parts <= h totalling t."""
    return range(max(1, t - (j - 1) * h), min(h, t - j + 1) + 1)


def optimum(n):
    h = n // 2
    q = [i * (n - i) for i in range(n + 1)]
    b = [None] * (n + 1)
    b[1] = n - 1
    winners = {}
    # f[d][j][t] is the least cost of j children totalling t at degree d.
    f = {d: [[None] * n for _ in range(d + 1)] for d in range(2, 9)}
    for t in range(1, n):
        for d, row in f.items():
            one = row[1]
            if t <= h:
                one[t] = b[t] + d * q[t]
            for j in range(2, min(t, d) + 1):
                prev = row[j - 1]
                row[j][t] = min(one[i] + prev[t-i] for i in splits(h, j, t))

        s = t + 1
        if s <= h or s == n:
            parent = int(s < n)
            costs = {d: d * q[s] + row[d-parent][t]
                     for d, row in f.items() if d - parent <= t}
            b[s] = min(costs.values())
            winners[s] = [d for d in costs if costs[d] == b[s]]

    # Certify strict exclusion of EVERY degree >= 9.
    checks = 0
    slacks = []
    for s in [*range(9, h + 1), n]:
        if s == n and n - 1 < 9:
            continue
        L = q[s] if s < n else (n - h) * (n - 1)
        R = b[s] - q[s] if s < n else b[n] + 9 * L
        indices = range(1, min(h, s - 1) + 1)
        checks += len(indices)
        slacks.append(min((s - 1) * (b[i] + 9 * q[i] + L) - i * R
                          for i in indices))
    require(all(x > 0 for x in slacks))

    # Unpack singleton sets only. A tie among relevant degrees or feasible
    # size multisets would require a separate analysis and stops this run.
    rules = {1: ()}

    def recover(s):
        if s in rules:
            return
        d, = winners[s]
        j = d - int(s < n)
        t = s - 1
        row = f[d]
        allowed = [t] if j == 1 else [
            i for i in splits(h, j, t)
            if row[1][i] + row[j-1][t-i] == row[j][t]]
        parts, = (p for p in combinations_with_replacement(allowed, j)
                  if sum(p) == t)
        require(d * q[s] + sum(row[1][i] for i in parts) == b[s])
        rules[s] = parts
        for i in parts:
            recover(i)

    recover(n)
    print(f"n={n}  inequalities={checks}  min_slack={min(slacks, default='n/a')}")
    print("root costs (from degree 2)", [r[d][n-1] for d, r in f.items() if d < n])
    for s in sorted(rules):
        print(f"  {s:4}  {rules[s]}")
    return b[n], rules


def graph_check(n, rules, expected):
    # Expand every occurrence separately, then use graph distances alone.
    adj = []

    def build(s):
        v = len(adj)
        adj.append([])
        for t in rules[s]:
            u = build(t)
            adj[v].append(u)
            adj[u].append(v)
        require(len(adj) - v == s)
        return v

    build(n)
    edges = [(v, u) for v in range(n) for u in adj[v] if v < u]
    require(len(edges) == n - 1)
    degree = list(map(len, adj))
    closer = [0] * len(edges)
    ecc = []
    for start in range(n):
        dist = [-1] * n
        dist[start] = 0
        queue = [start]
        for v in queue:
            for u in adj[v]:
                if dist[u] == -1:
                    dist[u] = dist[v] + 1
                    queue.append(u)
        require(len(queue) == n)
        ecc.append(max(dist))
        for i, (v, u) in enumerate(edges):
            closer[i] += dist[v] < dist[u]

    score = sum((degree[v] + degree[u]) * a * (n - a)
                for (v, u), a in zip(edges, closer))
    require(score == expected)
    centers = [v for v in range(n) if ecc[v] == min(ecc)]
    require(degree[0] > max(degree[1:]))
    if n == 8:
        require(len(centers) == 2 and 0 in centers and min(ecc) == 3)
        require(rules[n] == (2, 2, 3) and degree[0] == 3)
        require(any(v in adj[0] and degree[v] == 2 for v in centers))
    else:
        require(centers == [0] and degree[0] == 6)
    if n == 900:
        path = (900, 159, 60, 11, 5, 2, 1)
        require(all(t in rules[s] for s, t in zip(path, path[1:])))
        require([len(rules[s]) + (s != n) for s in path] == [6, 4, 5, 3, 3, 2, 1])
        require(rules[n] == (148,) * 5 + (159,) and min(ecc) == 6)
    if n == 1622:
        require(rules[n] == (261,) * 4 + (262, 315) and min(ecc) == 7)
        require(rules[262] == (65, 65, 65, 66) and rules[315] == (103, 103, 108))
    print(f"PASS  minimum={score}  radius={min(ecc)}  centers={len(centers)}")


if __name__ == "__main__":
    for order, target in [(8, 306), (900, 28056932), (1622, 102363804)]:
        minimum, tree = optimum(order)
        require(minimum == target)
        graph_check(order, tree, target)
