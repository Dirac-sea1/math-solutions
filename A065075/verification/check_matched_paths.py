"""Two real paths from the earlier exit table and the small range extension.

The fixed table is an input already verified by check_exits.py. This adds
new forward paths without modifying the older evidence.
"""
from hashlib import sha256
from pathlib import Path
import csv
from random import Random


def digit(x):
    return sum(map(int, str(x)))


def entry(row, D):
    r, rem = divmod(row["d"]+1-D, 9)
    assert rem == 0 and r >= 0 and 9*r < row["d"]
    assert row["k"] == 22 and row["min"] == row["max"]
    assert (D+row["min"]) % 9 == row["phase"]
    return row["min"]


def paths(row, D, steps):
    t = entry(row, D)
    y = t
    # Second computation adds digits in place and maintains their sum by carries.
    a = [int(c) for c in reversed(str(t).zfill(22))]
    score = sum(a)
    p = (D+t) % 9
    assert p % 3
    for i in range(steps):
        assert 0 <= y < 10**22 and digit(y) == score
        x = 0
        for v in reversed(a):
            x = 10*x+v
        assert x == y
        j = D+digit(y)
        assert j % 9 == p
        yield y, j
        y += j
        q, carry, carries = D+score, 0, 0
        add = q
        for h in range(len(a)):
            q, v = divmod(q, 10)
            carry, a[h] = divmod(a[h]+v+carry, 10)
            carries += carry
            if q == 0 and carry == 0:
                break
        assert q+carry == 0
        score += digit(add)-9*carries
        p = 2*p % 9


def twins(rows, D, n, m):
    left = list(paths(rows[12], D, n+1))
    right = list(paths(rows[21], D, n+1))
    for i, ((x,j), (y,k)) in enumerate(zip(left, right)):
        assert (x//100000 == y//100000) == (i < n)
        assert x % 9 == y % 9 and j % 9 == k % 9
    scans = [[i for i, (_, j) in enumerate(P[:n]) if j == m] for P in (left, right)]
    assert bool(scans[0]) != bool(scans[1])
    if D == 999995:
        assert scans == [[], [499]]
        print("First old gap, second path local state and jump", right[499])
    print("D, equal positions, m, counts", D, n, m, list(map(len, scans)))
    return {x[1] for P in (left,right) for x in P[:n]}


def v2(x):
    return (x & -x).bit_length()-1


def test_increments():
    """Check the two local slope cases including a cancellation at two."""
    rng = Random(65575)
    count, secondary = 0, 0
    a = 4
    for i in (3, 5, 7, 13, 19, 25, 55, 125, 625, 3125, 7777):
        for trial in range(200):
            A = rng.randrange(10**14)
            C = rng.randrange(10**14)
            if i % 5:
                inv = pow(i, -1, 10**(a+2))
                x0 = next(x for l in (1,2) if
                          ((x := (-(A+l)*inv) % 10**(a+2))+C+1) % 10**a)
                x, y = x0+10**a, x0+10**(a+1)
            else:
                x0 = (-C-1) % 10**(a+3)
                if trial % 2 == 0:
                    # Ensure a label with v_2=a+1, requiring the second P.
                    A = 2*10**a*(10**12+1)-i*x0-1
                label = next((A+i*x0+l for l in range(1,i+1)
                              if (A+i*x0+l) % 10**a == 0), None)
                P = a+int(label is not None and v2(label) == a+1)
                secondary += P != a
                x, y = x0+2*10**P, x0+10**(P+1)

            def diff(v):
                return digit(A+i*v)-digit(C+v)

            inc1, inc2 = diff(x+1)-diff(x), diff(y+1)-diff(y)
            assert abs(inc1-inc2) == 9
            count += 1
    assert secondary >= 500
    print("Paired slope increments, alternative P", count, secondary)


def check():
    test_increments()
    file = Path(__file__).with_name("exits.csv")
    assert sha256(file.read_bytes()).hexdigest() == (
        "90fd610e0b65f44c6a980a304dc40218779e81d1be0f0b87412951d0690cf129")
    with file.open(encoding="utf-8-sig") as f:
        rows = [{k: int(v) for k,v in row.items()} for row in csv.DictReader(f)]
    assert len(rows) == 32 and all(r["d"] == 1000000+i for i,r in enumerate(rows))
    assert rows[12]["min"] == 978606 and rows[21]["min"] == 967896
    hits = set()
    for row in rows:
        D = row["d"]+1
        e = entry(row, D)
        assert (row["d"]-1) % 9+2+digit(e) == row["first"]
        assert D+digit(e) == row["last"]
        hits.update(range(row["first"], row["last"]+1, 9))
    x = 1
    while x < 10000:
        hits.add(digit(x))
        x += digit(x)
    assert next(i for i in range(1,1000103) if i % 3 and i not in hits) == 1000063
    assert sum(i <= 1000062 for i in hits) == 666708
    hits.update(twins(rows, 999995, 514, 1000063))
    assert sum(i <= 1000065 for i in hits) == 666710
    assert next(i for i in range(1,1000103) if i % 3 and i not in hits) == 1000066
    for D,n,m in ((899951,18612,900028), (999950,35993,1000033)):
        hits.update(twins(rows, D, n, m))
    for row in rows:
        hits.update(j for _,j in paths(row, row["d"]+1, 1024))
    assert next(i for i in range(1,1000103) if i % 3 and i not in hits) == 1000102
    assert all((i in hits) == (i % 3 != 0) for i in range(1,1000102))
    assert sum(i <= 1000101 for i in hits) == 666734
    print("Verified eligible through 1000101", 666734, "next unused", 1000102)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    check()
