"""Reconstruct inversions from prefix maxima without counting greedy skips."""
from array import array
from collections import Counter
from hashlib import sha256
import sys

N = 4_000_000
EXPECTED = "727e5b88f93530a9bbce8b9cdc74d5c8d701278f752fb0321310c2856daedf71"


def run():
    assert __debug__ and sys.byteorder == "little" and array("I").itemsize == 4
    a = array("I", [0,1])
    owner = array("i", [0]) * (6*N+2)
    owner[1] = -1
    maximum = array("I", [0])
    lo = 2
    for j in range(1,N+1):
        while owner[lo]:
            lo += 1
        x = lo
        while owner[x] or owner[x+a[j]]:
            x += 1
        a.extend((x,x+a[j]))
        # Signed code of the earlier row. An odd output has a negative code.
        owner[x],owner[x+a[j]] = j+1,-j-1
        maximum.append(max(x,maximum[-1]))
    assert sha256(a).hexdigest() == EXPECTED
    assert all(owner[x] for x in range(1,maximum[-1]+1))
    rank = array("I",[0]) * (N+1)
    r = 0
    for code in owner:
        if code > 0:
            r += 1
            rank[code-1] = r
    assert r == N
    checks = Counter()
    dist = Counter()
    by_target = Counter()
    direct_depth = Counter()
    open_change = array("i", [0]) * (N+1)
    holes_change = array("i",[0]) * (N+1)
    W = K = T = 0
    mx = first = 0
    for j in range(1,N+1):
        y = a[2*j]
        W += max(0,rank[j]-j)
        i = j-1
        qty = ends = 0
        prior = 0
        # The loop stops at a proved running maximum, with no fixed cutoff.
        while maximum[i] > y:
            if a[2*i] > y:
                code = owner[y + a[i]]
                assert 1 < abs(code) <= i
                l = abs(code)-1
                opening = 2*l
                assert a[opening+(code<0)] == y+a[i]
                if code > 0:
                    kind = "earlier even"
                elif a[opening] > y:
                    kind = "odd link"
                else:
                    assert a[opening] < y
                    kind = "direct odd"
                    ends += 1
                    t = i+1
                    depth = 0
                    while t % 2 == 0:
                        t //= 2
                        depth += 1
                    direct_depth[depth] += 1
                qty += 1
                checks[kind] += 1
                dist[j-i] += 1
                open_change[i] += 1
                open_change[j] -= 1
                prior = i
                if j-i > mx:
                    mx = j-i
                    first = (y,i,j)
            i -= 1
        if qty:
            assert prior and ends
            holes_change[prior] += 1
            holes_change[j] -= 1
            by_target[qty,ends] += 1
        K += qty
        T += ends
        assert 6272*W <= j*(j+6272) and K <= j*T
    high = vacancies = active = top = 0
    at_peak = at_top = 0
    freq = Counter()
    for i in range(1,N+1):
        active += open_change[i]
        vacancies += holes_change[i]
        assert active >= vacancies >= 0
        if high < active:
            high,at_peak = active,i
        if top < vacancies:
            top,at_top = vacancies,i
        freq[vacancies] += 1
    assert active == vacancies == 0
    print("K W T targets",K,W,T,sum(by_target.values()))
    print("type",sorted(checks.items()))
    print("lags",sorted(dist.items()),"first longest",mx,first)
    print("source depth",sorted(direct_depth.items()))
    print("multiplicity",sorted(by_target.items()))
    print("active",high,at_peak,"vacancies",top,at_top,sorted(freq.items()))
    print("PASS finite inversion enumeration by prefix maxima")


if __name__ == "__main__":
    run()
