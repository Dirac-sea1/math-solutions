"""Rational margins and finite bases for Sections 13-15 and the separate Lean reduction."""
from fractions import Fraction as F

from check_transfer import N, constants, generate


def margins():
    constants()
    p, h, eta = F(59, 100000), F(1, 6272), F(1, 2000000)
    d1, d2 = F(1821, 1000), F(687, 1000)
    scales = [F(j, w) for w in (3, 7, 15) for j in (1, 2)]
    retained = [x*y for x in scales for y in scales if x*y >= F(3, 40)]
    assert sum(retained) >= 2
    assert N * min(retained) > 300001
    assert 26 + 27*d1 + d1*d1 - 100*sum(retained) < -120
    v0 = eta + d2*(h+eta) + d2*d2*p
    assert v0 < F(389, 1000000)
    assert v0/(1-2*v0) < F(390, 1000000)
    assert F(9, 20000) - F(1, N) > v0
    v, c, R = F(390, 1000000), F(8, 25), F(409, 400)
    assert 3/F(160669, 100000) < F(187, 100)
    assert F(187, 100) + F(87, 100)*c < F(215, 100) < F(97, 100)*F(9, 4)
    assert 1 - 1/F(16067, 10000) < F(38, 100)
    a = v*(1+c)**2 * R**2 / (c*(R**2-1)) + F(19, 100)*c
    assert a < F(11, 100)
    assert h + F(1, N) < c*(R-1)**2
    gain = p - (F(111, 100)*h + v*R**2)
    assert gain > 0
    conv = F(1, 976) - (F(16067, 10000)*p+(F(16067, 10000)-F(98, 61))/2)
    assert conv > 0
    print("tail margins PASS", "retained", sum(retained), "v0", v0, "a", a)
    print("gains PASS", "induction", gain, "H3", conv)


def base():
    labels, _ = generate()
    q = 0
    minimum = None
    exact = 0
    first = strict = None
    assert 0 <= 321339 * (59 * 0**2 + 60000 * 0)  # empty prefix
    for k in range(1, N+1):
        q += max(0, 100000*labels[2*k] - 160669*k)
        # Lean's posSum at scale B = 321339 / 200000.
        exact += max(0, 200000*labels[2*k] - 321339*k)
        gap = 321339 * (59*k*k + 60000*k) - 100000 * exact
        assert gap >= 0
        if first is None or gap < first[0]:
            first = (gap, k)
        if k >= 300000:
            reserve = 321339 * (59*k*k - 10000000*k) - 100000 * exact
            assert reserve >= 0
            if strict is None or reserve < strict[0]:
                strict = (reserve, k)
            slack = 160669*(59*k*k - 10000000*k) - 100000*q
            assert slack >= 0, k
            if minimum is None or slack < minimum[0]:
                minimum = (slack, k)
    print("rational direct", exact, "minimum slacks for nonempty prefixes", first, strict)
    print("strong base PASS", "range", 300000, N, "minimum cleared slack, index", minimum)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    margins()
    base()
