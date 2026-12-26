"""Finite obligations for a second loss after a direct choice at 179."""
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled, without -O or -OO.")

P = sys.stdin.buffer.read().decode("ascii").splitlines()[207].split()[1][:207]
Q = P[:179]+"3"+P[179:]
checks = [(1, "3"), (17, "2"), (20, "2"), (33, "3"), (36, "3"),
          (67, "2"), (88, "2"), (91, "2")]


def ok(v, k):
    return all(v[i:i+p] != v[i+p:i+2*p] for p in range(1, len(v)//2+1)
               for i in range(max(0, k+1-2*p), min(k, len(v)-2*p)+1))


def put(w, k, c):
    return w[:k]+c+w[k:]


def graph():
    seen = [Q]
    edges = 0
    for q in seen:
        for k in range(177, 208):
            for c in "123":
                v = put(q, k, c)
                if ok(v, k):
                    assert k >= 196
                    edges += 1
                    if v[:-1] not in seen:
                        seen.append(v[:-1])
    assert len(seen) == 11 and edges == 16
    print("states and edges", len(seen), edges)
    return seen


def test(seen):
    pairs = []
    for k, c in checks:
        low = set()
        for q in seen:
            v = put(q, k, c)
            assert ok(v, k)
            for s in range(k+1):
                for p in range(1, 210-s):
                    h = s+p
                    if h+p <= k:
                        continue
                    if v[s:h].startswith(v[h:h+p]):
                        low.add((p, h))
        pairs.append((min(p for p, h in low), min(h for p, h in low)))
    print("lower bounds (period, midpoint)", pairs)
    assert pairs == [(199, 200), (190, 199), (180, 181), (169, 191),
                     (144, 144), (133, 181), (119, 181), (109, 181)]
    # If h >= 210 then p >= 210-k, also enough for both bounds.
    assert all(210-k >= p for (k, _), (p, _) in zip(checks, pairs))
    bounds = [109]
    for _ in range(7):
        bounds.append(bounds[-1]+max(bounds[-1], 144)-91)
    assert bounds == [109, 162, 233, 375, 659, 1227, 2363, 4635]
    print("ordered periods", bounds)
    print("PASS")


if __name__ == "__main__":
    test(graph())
