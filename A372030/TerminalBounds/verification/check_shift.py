"""Finite controls for the shifted endpoint identities, independent of the induction.

All arrays use the original positive indexing with an ignored padding
word at zero. No numerical observation is used as an infinite bound.
"""
from bisect import bisect_right, insort
from itertools import accumulate
from math import comb

if not __debug__:
    raise SystemExit("Enable assertions")


def direct(rows):
    # Search from one at every step. The bound is used only as a check.
    a = [0, 1]
    seen = {1}
    for i in range(1, rows + 1):
        x, d = 1, a[i]
        while x in seen or x + d in seen:
            x += 1
        a.extend([x, x + d])
        seen.update((x, x + d))
        assert len(seen) == 2*i + 1
    return a


def check(limit):
    a = direct(limit)
    evens = a[::2]
    sa = list(accumulate(evens))
    sb = list(accumulate(a))
    shifts = cutoffs = inv = 0
    earlier = []
    before = {1}
    for i in range(1, limit + 1):
        e, o, d = a[2*i], a[2*i + 1], a[i]
        L = None
        for shift in sorted({1, d, e, o + 3}):
            lost = {y for y in before if y <= shift or y - shift in before}
            both = 0
            for j in range(1, i):
                x, y = a[2*j], a[2*j + 1]
                assert x in lost or y in lost
                both += int(x in lost and y in lost)
            live = {y - shift for y in before if y > shift and y - shift not in before}
            assert len(live) == i - 1 - both
            if shift == d:
                L = both
            shifts += 1
        R = sum(a[2*j + 1] <= d for j in range(1, i))
        h = sum(x not in before for x in range(1, e))
        assert 0 <= R <= L and h <= i - 1 - L and e <= 3*i - 1 - L
        assert 10*e <= 30*i + 5 - 2*d
        assert 2*e <= 5*(2*i) and 2*o <= 5*(2*i + 1)
        assert 200*L >= i - 600 and 200*e <= 599*i + 400
        # Check all the simultaneous prefix inequalities in the matching.
        T = d + 3*(L - R)
        assert 2*T <= 10*L + 15
        high = set()
        hit = set()
        odd_and_even = {1: 0}
        for u in range(1, i//2):
            x, y = a[2*u], a[2*u+1]
            if x > d:
                parent = odd_and_even[d + a[u]]
                assert 0 < parent < u
                high.add(u)
                if parent in high:
                    hit.add(parent)
            odd_and_even[x] = odd_and_even[y] = u
            assert len(high) - len(hit) <= L - R
            assert sa[u] <= sb[u] + u*T
            cutoffs += 1
        assert 10*sb[i] <= 9*i*i + 40*i
        inv += len(earlier) - bisect_right(earlier, e)
        insort(earlier, e)
        u = 5*i//9
        assert 10*inv <= 4*u*(u+1) + 5*u + 10*comb(i-u, 2)
        assert 18*inv <= 4*i*i + 5*i
        before.update((e, o))
    print("PASS", limit, "rows,", shifts, "shift identities,", cutoffs, "matched cutoffs")
    print("Inversions at last prefix", inv)


if __name__ == "__main__":
    check(1200)
