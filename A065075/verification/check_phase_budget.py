"""Finite diagnostics for PhaseBudget.md, with no use of claimed target hits."""
from collections import Counter
from functools import cache

import numpy as np


def s(x):
    return sum(map(int, str(x)))


def power_exits(kmax):
    """Compute both power crossings by exact decimal block composition.

    The entry domain is *all* offsets 0..9*kmax (large enough at every
    composition).  A skipped block simply subtracts its length.  No
    constant-image shortcut or phase pruning is used.
    """
    cap = 1 + 9 * kmax
    t = np.arange(cap, dtype=np.int32)
    # Rows 1,...,cap are the starts with a positive high prefix sum d.
    # Relative to an interval of length one, t=0 takes one jump of d.
    rows = np.broadcast_to(t - 1, (cap + 1, cap)).copy()
    rows[1:, 0] = np.arange(cap, dtype=np.int32)
    cur = 0  # first crossing of 1
    out = []
    for k in range(1, kmax + 1):
        # From 10^(k-1) through the remaining nine children to 10^k.
        for u in range(1, 10):
            cur = int(rows[u, cur])
        assert 0 <= cur < 9 * k
        cap -= 9
        # E(d,k) is the composition of E(d+u,k-1) for u=0,...,9.
        new = rows[1:cap + 1].copy()
        idx = np.arange(1, cap + 1, dtype=np.int32)[:, None]
        for u in range(1, 10):
            new = rows[idx + u, new]
        rows = np.vstack((np.zeros_like(new[0]), new))
        e = int(rows[1, cur])
        assert 0 <= e < 1 + 9 * k and (2 + e) % 3
        out.append((cur, e))
    return out


def direct_small(out, n):
    """Check the first two boundaries per exponent directly from 1."""
    x, i = 1, 0
    for j in range(1, n + 1):
        for z in (1, 2):
            y = z * 10**j
            while x < y:
                x += s(x)
                i += 1
            assert x - y == out[j - 1][z - 1]
            assert x % 9 == pow(2, i, 9)


def rank_table(d, q, g):
    """Two independent exit evaluations for the rank upper bound."""
    length = 10**g
    table = [None] * length
    for v in reversed(range(length)):
        w = v + d + s(v)
        table[v] = w - length if w >= length else table[w]

    @cache
    def exit_at(prefix, width, entry):
        if width == 0:
            return prefix - 1 if entry == 0 else entry - 1
        for u in range(10):
            entry = exit_at(prefix + u, width - 1, entry)
        return entry

    image = set()
    for t in range(10**q):
        e = table[t]
        assert e == exit_at(d, g, t)
        if (d + t) % 3:
            image.add(e)
            assert (d + 1 + e) % 3
    return sorted(image)


def check_example():
    m, q, g, d, a = 113, 3, 4, 100, 12
    assert d == m - 1 - a and d % 9 == 1 and (m - 2 - a) % 9 == 0
    c = 10**q
    kmax = (c - 11) // 9
    out = power_exits(kmax)
    direct_small(out, 6)
    print("All power phases through", kmax, sorted(Counter((2 + e) % 9 for _, e in out).items()))
    image = rank_table(d, q, g)
    assert len(image) == 10
    print("Full admissible exit image for d=100, g=4, C=1000", image)
    pairs = [(j, e) for j, (_, e) in enumerate(out, 1)
             if m + 9*g <= 1 + 9*j <= c - 10 and s(e) == a]
    assert pairs == [(17, 93), (22, 147), (25, 84), (28, 147),
                     (46, 174), (55, 354), (70, 147), (72, 66),
                     (83, 345), (92, 426), (97, 255), (102, 822),
                     (104, 39), (107, 246)]
    assert len(pairs) > len(image) - 1
    print("Recorded (j,e_j) for a=12", pairs)
    print("PASS", len(pairs), "distinct caps against the conditional maximum", len(image) - 1)


if __name__ == "__main__":
    check_example()
