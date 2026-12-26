"""Exact base and arithmetic checks for the conditional rank transfer.

Use CPython with unbounded integer arithmetic. The compact arrays store
only labels below 8*N and 64-bit block masks. No external inputs.
"""
from array import array
from fractions import Fraction as F
from hashlib import sha256


N = 4_000_000


def constants():
    c_lo, c_hi = F(160669, 100000), F(16067, 10000)
    w = [2**s - 1 for s in range(1, 25)]
    partial = sum(F(1, x) for x in w)
    assert c_lo < partial < partial + F(2, 2**24) < c_hi
    d1, d2 = F(1821, 1000), F(687, 1000)
    assert 3 * (c_hi - 1) < d1
    assert 5 * (sum(F(1, x*x) for x in w[1:]) + F(4, 3 * 4**24)) < d2
    p, h = F(29, 50000), F(1, 10000)
    eta = F(1, 2000000)
    v2, v1 = h + eta + d2*p, 1 + 26 + d1
    z2, z1 = eta + d2*v2, 26 + d1*v1
    assert z2 < F(344, 1000000) and z1 < 79
    assert z2 + z1/N < F(3, 100)**2/2 - 1/N
    x, rho = F(27, 25), F(97, 100)
    assert (1/rho - 1) * x < (x - 1)/2
    assert F(4, 1)/c_lo + F(1, 2) < F(3, 2)*rho*F(9, 4)
    assert F(3, 2)*h + x*x*z2 + (F(3, 2) + x*z1)/N < p
    delta = c_hi - F(98, 61)
    assert c_hi*p + delta/2 + (c_hi + delta/2 - 1)/N < F(1, 976)
    print("constants PASS", "z2", z2, "z1", z1)


def generate():
    assert N * 8 < 2**32 and array("I").itemsize == 4
    a = array("I", [0, 1])  # unused index zero is never queried
    used = bytearray(8*N + 1)
    used[1] = 1
    lo, p, q, h, largest = 2, 0, 0, 0, 0
    assert 16*p == 0 and q == 0
    for i in range(1, N+1):
        while used[lo]:
            lo += 1
        d = a[i]
        x = lo
        while used[x] or used[x+d]:
            if not used[x]:
                h += 1
            x += 1
        assert 1 <= x < 4*i and 1 <= d <= 4*i
        used[x] = used[x+d] = 1
        a.append(x)
        a.append(x+d)
        p += max(0, 61*x - 98*i)
        q += max(0, 100000*x - 160669*i)
        assert 16*p <= i*(i+976), i
        assert 50000*q <= 160669*i*(29*i+50000), i
        assert 10000*h <= i*(i+10000), i
        if x > largest:
            largest = x
    assert list(a[1:12]) == [1, 2, 3, 4, 6, 5, 8, 7, 11, 9, 15]
    print("direct PASS", "n", N, "p", p, "q", q, "h", h, "max_e", largest)
    print("label array sha256 (native uint32, unused zeroth word included)", sha256(a).hexdigest())
    return a, h


def certify(a, expected_h):
    # Verify the direct trace as a certificate, 64 positions at a time.
    # M includes zero. Check all earlier starts in each touched mask.
    mask = 2**64 - 1
    blocks = array("Q", [0]) * ((8*N)//64 + 3)
    blocks[0] = 3
    first, h = 0, 0
    for i in range(1, N+1):
        d, x, y = a[i], a[2*i], a[2*i+1]
        assert x > 0 and y == x+d and y > x
        b, c = x//64, y//64
        bx, by = 1 << (x%64), 1 << (y%64)
        assert not (blocks[b] & bx or blocks[c] & by), i
        while blocks[first] == mask:
            first += 1
        assert first <= b
        offset, shift = divmod(d, 64)
        for j in range(first, b+1):
            below = mask if j < b else bx-1
            open_starts = below & ~blocks[j]
            h += open_starts.bit_count()
            shifted = blocks[j+offset] >> shift
            if shift:
                shifted |= blocks[j+offset+1] << (64-shift)
            assert open_starts & ~shifted == 0, i
        blocks[b] |= bx
        blocks[c] |= by
    assert h == expected_h
    print("independent blocked-start certificate PASS", "n", N, "h", h)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    constants()
    certify(*generate())
