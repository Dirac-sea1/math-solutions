"""Finite obligations of the unbounded recent-history obstruction."""
from itertools import product
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled, without -O or -OO.")

B = "12010210120212010210121020102101202120102101202"
DATA = sys.stdin.buffer.read()


def prefix():
    i, x = DATA.decode("ascii").splitlines()[999].split()
    assert i == "1000" and len(x) == 1000 and set(x) == set("123")
    return x.translate(str.maketrans("123", "012"))


def difference(t):
    return "".join(str(1+b-a) for a, b in zip(t, t[1:]))


def tm(n):
    return difference([i.bit_count() % 2 for i in range(n+1)])


def free(x):
    # A square of period p is an aligned equality run of length p.
    for p in range(1, len(x)//2+1):
        run = 0
        for a, b in zip(x, x[p:]):
            run = run+1 if a == b else 0
            if run == p:
                return False
    return True


def finite():
    D = tuple(map(int, "01101001"))
    pair = (D, tuple(1-x for x in D))
    factors = {difference((u+v)[i:i+8]) for u, v in product(pair, repeat=2)
               for i in range(8)}
    print("7-letter superset", len(factors), sorted(factors))
    assert len(factors) == 22
    assert len(B) == 47 and free(B)
    legal = [(i, a) for i in range(48) for a in "012" if free(B[:i]+a+B[i:])]
    assert legal == [(0, "0"), (0, "2")]
    print("B legal pairs", legal)
    L, R = prefix()+"0", "120210"+B
    C = tm(2**12+356)[13:]
    assert (len(L), len(C), len(R)) == (1001, 4439, 53)
    assert len(C) >= 2*(len(L)+7) and len(C) >= 2*(len(R)+7)
    assert len(C) >= len(L)+len(R)+12
    boundary = {L[-1]+C[:6], C[-6:]+R[0]}
    assert boundary == {"0102012", "0121021"} and boundary.isdisjoint(factors)
    assert free(L+C+R)
    print("L C R", len(L), len(C), len(R), "boundary", sorted(boundary))
    for x, a in [(tm(127), "2"), (tm(127).translate(str.maketrans("012", "210")), "0")]:
        markers = {x[32:38]+a, a+x[38:44]}
        print("insertion", a, "markers", sorted(markers))
        assert markers.isdisjoint(factors) and free(x[:38]+a+x[38:])
    print("PASS")


if __name__ == "__main__":
    finite()
