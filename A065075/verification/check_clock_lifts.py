"""Arithmetic margins for ClockCoverage and direct checks at real starts."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import csv


def s(n):
    return sum(map(int, str(n)))


def constants():
    # k/(k+1) increases. These comparisons at 100 hold on the whole tail.
    assert F(225, 100)**2*100/(33*101) > F(15, 100)
    assert F(165, 100)**2*100/(F(165, 10)*101) > F(15, 100)
    assert F(31)/(F(99, 400)-F(1, 100)) < 131
    assert sum(F(15**i, factorial(i)) for i in range(31)) > 3000000
    assert F(1310*114, 3000000) < F(1, 20)
    assert F(1, 18)-F(1, 10**100) > F(11, 200)
    M = 10**100
    P = M//10
    w0 = (2*P+8)//9
    for g in range(1, 10):
        A = g*M+P
        W = 100*M*M
        assert W >= 10*M*A
        assert F(W-2*A, A+1200) >= F(99*W, 100*A)
        rows = [D for D in range(g*M-9*101-54, g*M+55) if D%9 == 2]
        assert len(rows) <= 114
        for D in rows:
            d = D-1
            assert d+9*w0 < 2*A
            assert g*M+M//4 >= d+9*w0
            assert 0 < A-650-d <= 9*(w0-202)
    for r in range(2, 60):
        T = (10**r-1)//9
        assert max(a+s(a)-T for a in range(max(0, T-9*r), T)) <= r+5


def genuine():
    # Earlier actual constant-exit row. Independent full replay in check_exits.py.
    with Path(__file__).with_name("exits.csv").open() as fh:
        row = next(csv.DictReader(fh))
    assert row["min"] == row["max"] == "258854"
    e = int(row["min"])
    assert int(row["d"]) == 10**6 and int(row["k"]) == 22
    for delta, n, b in ((13, 7, 6), (21, 4, 15), (22, 1, 15),
                        (24, 0, 24), (25, 5, 15)):
        M = 10**6
        D = M+b-s(e)
        assert (M+1-D)%9 == 0 and 0 <= (M+1-D)//9 <= (M-1)//9
        z0 = z = e%10000
        y = e
        for i in range(n+1):
            assert 0 <= z < 10000
            gap = b+s(i)+s(z)-s(z0)
            assert y == i*M+(e//10000)*10000+z
            assert y < 10**22
            assert gap+M == D+s(y)
            if i == n:
                assert gap == delta
                print("Real lifted example", delta, D, i, y)
            z += gap
            y += D+s(y)


def long_example():
    # Direct integer path on a potential start for k=100. This example
    # does not assert an occurrence of this particular starting offset.
    M = 10**100
    e = M-134
    D = 5*M-19-s(e)
    assert (2+e)%9 == 4 and D%9 == 2
    y = e
    for n in range(739199):
        jump = D+s(y)
        if jump == 5*M+23:
            break
        y += jump
    assert n == 739198 and D+s(y) == 5*M+23
    assert y == (5*n+1)*M-10**9+989699997
    print("Long case", n, "steps from 10^100-134")


if __name__ == "__main__":
    constants()
    genuine()
    long_example()
    print("PASS margins and lifts")
