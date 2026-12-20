"""Check the A065075 exit certificates in reflected coordinates, using NumPy."""
from pathlib import Path
import csv
import sys

import numpy as np


def digit(n):
    return sum(map(int, str(n)))


def direct(b, k, t):
    x = t
    while x < 10**k:
        x += b - 9*k + digit(x)
    return x - 10**k


def reflected(lower, upper, k, start):
    # Maps use the index b = maximum digit sum in the interval. Each
    # input is measured from the left. For reflection use u = width-1-t.
    # Advance u to u + s(u) - b until negative, return its complement.
    # For a skipped interval, u was already negative.
    assert 0 <= start <= k and lower > 9*k
    length = 10**start
    bound = upper
    assert bound < 2**31 and length < 2**31
    one = np.arange(bound, dtype=np.int32)
    low = lower - 9*(k - start)
    assert length <= low - 9*start
    # At most one step in the base interval. Build reversed sums by
    # concatenating copies with digit offsets instead of decimal division.
    sm = np.array([0], dtype=np.int32)
    for _ in range(start):
        sm = np.concatenate([sm+i for i in range(10)])
    orig = length - 1 - one
    result = {}
    for b in range(low, upper+1):
        neg = orig.copy()
        neg[:length] += sm[::-1] - b
        assert neg.max() < 0
        result[b] = -1 - neg
    for level in range(start+1, k+1):
        low += 9
        # Pull the index downwards. In reflected coordinates the leading
        # digit 9 comes first. Delete each map after its final read.
        child, result = result, {}
        for b in range(upper, low-1, -1):
            z = child[b-9]
            for j in range(8, -1, -1):
                z = child[b-j][z]
            result[b] = z
            del child[b]
    return result


def small_tests():
    for k, start in [(1,0),(2,0),(3,1),(4,1),(5,2)]:
        b = 9*k + 10**start
        table = reflected(b, b+3, k, start)
        for a, row in table.items():
            expected = [direct(a,k,t) for t in range(len(row))]
            assert expected == row.tolist()
    # Early illustrative example in the work record.
    e = reflected(2221,2221,10,3)[2221]
    assert set(e[(np.arange(2221)+2131)%3 != 0].tolist()) == {0}
    print("PASS direct comparisons and B=2221 example", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    small_tests()
    if "--small" in sys.argv:
        return
    rows = []
    with Path(__file__).with_name("exits.csv").open(encoding="utf-8-sig") as stream:
        for r in csv.DictReader(stream):
            rows.append({k:int(v) for k,v in r.items()})
    assert len(rows) == 32
    assert [(r["d"],r["k"],r["B"]) for r in rows] == [
        (10**6+i,22,10**6+i+198) for i in range(32)]
    table = reflected(rows[0]["B"],rows[-1]["B"],22,6)
    hits = set()
    total = 0
    for r in rows:
        b,d,k = r["B"],r["d"],r["k"]
        assert b == d + 9*k and 10**k > b
        vals = table[b][:b][(np.arange(b)+d)%3 != 0]
        total += len(vals)
        assert len(vals) == r["count"]
        e = r["min"]
        assert vals.min() == e == vals.max() == r["max"]
        a = (d-1)%9
        assert a+2+digit(e) == r["first"]
        assert d+1+digit(e) == r["last"]
        assert r["phase"] == (d+1+e)%9 and r["phase"]%3
        hits.update(range(r["first"],r["last"]+1,9))
    # Independent boundary cases on the actual orbit without translation.
    x = 1
    while x < 10000:
        z = digit(x)
        hits.add(z)
        x += z
    missing = next(i for i in range(1,10**6+100) if i%3 and i not in hits)
    assert missing == 1000063
    assert total == 21337888
    assert sum(i <= 1000000 for i in hits) == 666667
    assert sum(i <= 1000062 for i in hits) == 666708
    assert all((i in hits) == (i % 3 != 0) for i in range(1,1000063))
    assert all(t%3 for t in hits)
    print("PASS",len(rows),"blocks",total,"eligible starts")
    print("First admissible value outside the certificate union",missing)
    print("Admissible targets through 1000000",sum(i <= 10**6 for i in hits))
    print("Admissible targets through 1000062",sum(i <= 1000062 for i in hits))


if __name__ == "__main__":
    main()

