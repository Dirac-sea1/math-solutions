"""Finite certificates for the physical origin of a long 179 blocker.

Only the published 1000-row table is used. No trajectory extension.
The gap languages deliberately allow independent evolution.
"""
from collections import Counter
from functools import lru_cache
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled, without -O or -OO.")

DATA = sys.stdin.buffer.read().decode("ascii")
rows = [line.split()[1] for line in DATA.splitlines()]
V = rows[999]
P = V[:207]
D = "3"+P[179:]
assert len(V) == 1000 and set(V) == set("123")
assert D == "32131231321231213123212312132"
assert all(w[:207] == P and len(w) == n for n, w in enumerate(rows[271:1000], 272))
assert all(D not in w for w in rows[271:1000])


def whole(w):
    return all(w[i:i+p] != w[i+p:i+2*p]
               for p in range(1, len(w)//2+1) for i in range(len(w)-2*p+1))


def words():
    level = [""]
    for n in range(1, 24):
        level = [v for w in level for c in "123" for v in [w+c]
                 if all(v[-2*p:-p] != v[-p:] for p in range(1, n//2+1))]
        if n == 22:
            old = level
    return old, level


def expand():
    # Construct transitions by deletion, with the actual alphabet.
    old, new = words()
    assert len(old) == 4146 and len(new) == 5418
    E = {u: {""} for u in old}
    edges = []
    for v in new:
        for j in range(1, 22):
            u = v[:j]+v[j+1:]
            if u in E:
                edges.append((u, j, v))
    while True:
        count = sum(map(len, E.values()))
        for u, j, v in edges:
            if j == 11:
                E[u].update({a+v[j]+b for a in E[v[:-1]] for b in E[v[1:]]})
            else:
                E[u].update(E[v[1:] if j < 11 else v[:-1]])
        assert max(len(s) for e in E.values() for s in e) <= 4
        if count == sum(map(len, E.values())):
            break

    # Recheck all closure inclusions by direct insertion. Adjacent
    # letters would immediately create a square, so skip those.
    checks = 0
    for u in old:
        assert "" in E[u]
        for j in range(1, 22):
            c = str(6-int(u[j-1])-int(u[j]))
            v = u[:j]+c+u[j:]
            if not whole(v):
                continue
            checks += 1
            if j == 11:
                assert all(a+c+b in E[u] for a in E[v[:-1]] for b in E[v[1:]])
            else:
                assert E[v[1:] if j < 11 else v[:-1]] <= E[u]
    assert checks == len(edges)
    print("gap states, transitions, entries", len(E), checks, count)
    print("maxima", sorted(Counter(max(map(len, e)) for e in E.values()).items()))
    return E


E = expand()


def gap(j):
    assert 207 <= j <= 989
    return E[V[j-11:j+11]]


def scan():
    # Track partial matches of D through the first 990 physical letters.
    # Keep the unused earlier characters of the first block, too.
    live = set()
    hits = set()
    for j in range(207, 990):
        new = set()
        for z in gap(j):
            block = z+V[j]
            tries = [(k, before, part+block) for k, before, part in live]
            tries += [(j, block[:a], block[a:]) for a in range(len(block))]
            for k, before, s in tries:
                if s.startswith(D):
                    hits.add((k, before, j, s[len(D):]))
                elif D.startswith(s):
                    new.add((k, before, s))
        live = new
    return hits, live


def backward(k, before):
    # Compare against an arbitrary suffix of P[:179], in reverse.
    # Count original letters, even a match that ends partway in a block.
    rev = P[:179][::-1]
    if not rev.startswith(before[::-1]):
        return 0
    lengths = {len(before)}
    for j in range(k-1, 206, -1):
        if not any(rev.startswith(V[j], t) for t in lengths):
            return k-j-1
        lengths = {t+len(z)+1 for t in lengths for z in gap(j)
                   if rev.startswith(V[j]+z[::-1], t)}
        if not lengths:
            return k-j
    return k-207


@lru_cache(None)
def emit(j, pending):
    assert j < 990
    return [(v[0], j+int(len(v) == 1), v[1:]) for v in
            ([pending] if pending else [z+V[j] for z in gap(j)])]


def forward(end):
    # Synchronize two independent expansions, consuming one symbol
    # per step. Index j means original letters < j have been emitted.
    live = {(207, "", end+1, "")}
    maximum = steps = 0
    while live:
        maximum = max(maximum, max(a-207 for a, _, _, _ in live))
        live = {(u, x, v, y) for a, p, b, q in live
                for c, u, x in emit(a, p) for d, v, y in emit(b, q) if c == d}
        steps += bool(live)
    return maximum, steps


def verify():
    hits, live = scan()
    assert len(hits) == 13 and all(not rest for _, _, _, rest in hits)
    assert live == {(984, "", "32131231"), (985, "1", "32131231"), (986, "", "32131")}
    print("partial at 990", sorted(live))
    counts = {}
    for k, end in sorted({(k, end) for k, _, end, _ in hits}):
        base = [s for a, s, b, _ in hits if a == k and b == end]
        left = max(backward(k, s) for s in base)
        right, length = forward(end)
        counts[k] = (end, left, right, length)
        assert left+right < k-207
        print("start, end, before, after, matched, needed", k, end, left, right, length, k-207)
    assert counts == {342: (369, 50, 72, 116), 552: (579, 50, 72, 116),
                      736: (763, 10, 85, 132), 807: (834, 81, 45, 71),
                      874: (901, 10, 45, 68), 910: (936, 4, 11, 15), 911: (936, 0, 11, 15)}
    print("PASS")


if __name__ == "__main__":
    verify()
