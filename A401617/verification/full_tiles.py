"""Independent occupied-parent check of the five-run budgets. No imports."""
def check(m):
    x = 1 << m
    live = set(range(x))
    missed = total = 0
    for d in range(m + 1, -1, -1):
        unit = 1 << d
        old = len(live)
        binary = {n for n in live if d and n // (unit // 2) % 64 in (31, 32)}
        lost = binary.copy()
        costs = [len(binary), 0, 0]
        b = 3
        while b**4 * unit < x:
            t = 1
            while t < unit:
                t *= b
            if t < 2 * unit:
                parents = {n // (b**4 * t) for n in live} - {0}
                total += len(parents)
                costs[min(b-2, 2)] += t * len(parents)
                hits = 0
                for i in parents:
                    q = i
                    for _ in range(4):
                        q = q * b + i % b
                    cut = live.intersection(range(t*q, t*(q+1)))
                    hits += bool(cut)
                    lost.update(cut)
                missed += len(parents) - hits
                if (m, d, b) == (8, 1, 3):
                    assert parents == {1} and t == 3 and q*t == 363 and hits == 0
            b += 1
        assert all(1000*a <= c*old for a,c in zip(costs, (55,34,29)))
        live.difference_update(lost)
        assert len(live) >= old - sum(costs)
        if d == m+1:
            assert live == set(range(x)) and x % (unit//2) == 0
    print(m, len(live), total, missed)
    if m == 18:
        assert (len(live), missed) == (146237, 3053)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    print('M survivors occupied omitted')
    for m in (*range(9), 12, 16, 18):
        check(m)
