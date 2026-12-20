"""Exact finite falsification tests for the fixed-offset argument. Python 3, no dependencies."""
from itertools import product
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import sys


def check_direct(N, stream_path):
    a = bytearray((0, 1, 1))
    for n in range(3, N + 1):
        i, j = (n - 1) // a[n - 1], (n - 2) // a[n - 2]
        assert 1 <= i < n and 1 <= j < n
        a.append(a[i] + a[j])
    assert len(a) == N + 1
    h = bytearray([0])
    for i in range(1, N + 1):
        h.append(a[i // a[i]])
    for i in range(3, N + 1):
        assert a[i] == h[i - 1] + h[i - 2]
    Q, L = 28, 14
    assert a[1:15] == bytearray([1,1,2,2,2,2,3,3,2,3,4,3,3,4])
    for l in range(3, 7):
        p = 1 << l
        last = Q
        Q, L = p*(Q + 1), p*L + 2
        assert (Q % 3) == [2, 0, 1, 1][l % 4]
        assert a[L:Q+1] == bytes([p]) * (Q + 1 - L)
        assert Q + last <= N
        for n in range(Q, Q + last + 1):
            assert a[n] in (p, p+1) and h[n] in (p//2, p//2+1)
            if a[n] == p+1:
                assert h[n] == p//2
            if n % p >= 2 and n // p >= last + 1:
                q = n // p
                if a[q] == p//2:
                    assert a[n] == p
                elif a[q-1] == p//2 and q % 3 == (last+1) % 3:
                    assert a[n] == p + bool((n - Q) % 3)
    assert (a.index(40), a.index(39)) == (172516,174488)
    # Every 10 -> 11 rise is before the lower bound 16 from the next plateau.
    rises10 = [i for i in range(1, 2*(1 << 10)) if a[i] == 10 and a[i+1] == 11]
    assert len(rises10) == 18
    assert not any(a[21*(q+1)-1] == a[21*(q+1)] == 21 for q in rises10)
    assert a.index(21) == 6261
    if stream_path:
        lines = Path(stream_path).read_text(encoding="ascii").splitlines()
        rows = [list(map(int, line.split())) for line in lines[lines.index(
            "value first last count rises longest start lifts first_lift")+1:]]
        assert len(rows) >= 64
        for d, first, last, freq, rises, longest, start, lifts, first_lift in rows[:64]:
            assert a.index(d) == first
            if d < 64:
                assert last == a.rindex(d)
                assert freq == a.count(d)
                assert rises == a.count(bytes([d, d+1]))
                pairs = [n for n in range(2*d, last+1, d)
                         if a[n-1] == a[n] == d and a[n//d-1] == d//2
                         and a[n//d] == d//2+1]
                assert len(pairs) == lifts and (pairs or [0])[0] == first_lift
                needle = bytes([d])*longest
                assert a.find(needle) == start and needle+bytes([d]) not in a
    print("direct", N, "through level", l, "rises10", len(rises10), "odd10", 0)


def check_dynamics():
    # Independent from the formula for the period. Enumerate all feasible pairs.
    for x in range(1, 257):
        for u, v in product({0, 1, x}, repeat=2):
            trace = []
            for _ in range(28):
                trace.append(u + v)
                u, v = v, 1 if u + v == 0 else x if u + v == 1 else 0
            hits = [i for i, z in enumerate(trace[8:]) if z == x+1]
            period = 4 if x > 1 else 3
            assert hits and hits == list(range(hits[0],20,period))
    # At the first synchronization a zero block resets the incoming pair.
    for length in range(1, 1000, 3):
        u = v = 0
        for i in range(length):
            u, v = v, int(u+v == 0)
        for i in range(30):
            assert (u+v == 2) == (i % 3 == 1)
            u, v = v, int(u+v <= 1)
    print("periods", 256, "onsets", 333)


def check_paths():
    for s in range(1, 8):
        weights = [1 << (s-i) for i in range(1,s+1)]
        targets = {tuple(weights[i:]):i for i in range(s+1)}
        count = 0
        def visit(d, left):
            nonlocal count
            if len(d) == s:
                count += 1
                factors = tuple(sorted([x*w for x,w in zip(d,weights) if x], reverse=True))
                if factors in targets:
                    i = targets[factors]
                    assert d == [0]*i+[1]*(s-i)
                return
            w = weights[len(d)]
            for x in range(left//w+1):
                visit(d+[x],left-x*w)
        visit([], (1<<s)-1)
        assert count >= len(targets)
        print("paths",s,count)
    # Exact changes modulo 3 by the binary choices in Sections 4 and 6.
    for s in range(1,9):
        for residues in product(range(3), repeat=s):
            m = 0
            for i, b in enumerate(residues, 1):
                y = F(1) + F(1, 2**(s+2)) + b - F(3*m,2**i)
                if y % 3 < 1:
                    m += 2**(i-1)
            for i, b in enumerate(residues, 1):
                y = F(1) + F(1, 2**(s+2)) + b - F(3*m,2**i)
                assert y % 3 >= 1 and y.denominator != 1
        for i in range(1, s+1):
            step = 3 * 2**(i-1)
            assert (step*(1-F(1,2**i))) % 3 == F(3,2)
            assert all((step*(1-F(1,2**j))) % 3 == 0 for j in range(1,i))
    print("binary shifts through",s)


def check_schedules():
    # Stress (1) directly, without discarding non-generic J.
    def E(i): return i*(i+1)//2
    for J in [101, 4097, 8193, 16385, 32769, 65537]:
        max_d = 0
        H, A, G = 6, 11, 9
        digits = {}
        i = (isqrt(1+8*J)-1)//2+1
        for a in range(J-1, i-1, -1):
            intervals = []
            for h in range(1,H+1):
                center = (isqrt(1+8*(E(a)+h*J))-1)//2
                bound = (max_d+A+G)//a + 2
                for b in range(max(a+1,center-bound),min(J,center+bound+1)):
                    c = E(b)-E(a)-h*J
                    intervals.append((c, c+digits[b]+G))
            v = A
            for l,r in sorted(intervals):
                if l < v < r:
                    v = r
            max_d = max(v, max_d)
            digits[a] = v
            assert all(v <= l or v >= r for l,r in intervals)
        # Recheck the produced schedule by binary search in the ordered digits.
        from bisect import bisect_right
        places = sorted(E(a)+d for a,d in digits.items())
        repeated = len(places) - len(set(places))
        print("schedule", J, "minimum scale", i, "max offset", max_d, "duplicates", repeated)
        if J == 101:
            assert max_d == 3944 and repeated > 0 and i <= max_d
        if i > max_d:
            assert repeated == 0
        if J >= 16385:
            assert i > max_d
        if J <= 101:
            for b, d in digits.items():
                for a, e in digits.items():
                    if a < b:
                        for h in range(1,H+1):
                            w = E(b)-h*J
                            assert E(a)+e <= w or E(a)+e >= w+d+G
        for b,d in digits.items():
            for h in range(1,H+1):
                w = E(b)-h*J
                j = bisect_right(places, w)
                assert j == len(places) or places[j] >= w+d+G



if __name__ == "__main__":
    assert __debug__
    check_dynamics()
    check_paths()
    check_schedules()
    check_direct(8_000_000, sys.argv[1] if len(sys.argv)>1 else None)
