"""Finite integer certificates for the interval widths in Sections 7 to 12 of the article.

Construct by a triangular inverse, verify by direct ordered sweeps.
No real-valued approximation or large search is involved.
"""

if not __debug__:
    raise SystemExit("Enable assertions")
from math import isqrt
from hashlib import sha256


def E(j):
    return j*(j+1)//2


def inverse(n):
    return (isqrt(8*n+1)-1)//2


def widths(K):
    first = inverse(K-3)+1
    out = {}
    for l in range(first,K-2):
        F = E(l)-K
        if F < 3:
            w = 6
        else:
            d = E(inverse(F)+1)-F
            if K-F >= d+4:
                w = d+2
            elif F < E(first)-8:
                w = K-F+7
            else:
                i = inverse(F+8)
                w = out[i]+7-(F-E(i))
        out[l] = max(6,w)
    return out


def verify(K, cert):
    # Independently recover all low and high constraints in sorted order.
    T = [0]
    for j in range(1,K+1):
        T.append(T[-1]+j)
    first = next(j for j in range(K) if T[j] >= K-2)
    assert sorted(cert) == list(range(first,K-2))
    a = 0
    i = first
    initial = []
    last = -1
    minimum = K
    count = 0
    for l in range(first,K-2):
        F = T[l]-K
        w = cert[l]
        assert 6 <= w <= l-(10 if l in (K-5,K-4) else 6), (K,l,w)
        minimum = min(minimum,l-w)
        if F < 3:
            continue
        while T[a] <= F:
            a += 1
        assert T[a-1] <= F < T[a]
        if K >= T[a]+4:
            assert w >= T[a]-F+2
        elif F < T[first]-8:
            assert w >= K-F+7
            initial.append(F)
        else:
            while F >= T[i+1]-8:
                i += 1
            assert last < i < l and T[i]-8 <= F < T[i+1]-8
            assert w >= cert[i]+7-(F-T[i])
            last = i
            count += 1
    assert len(initial) <= 2 and (len(initial)<2 or initial[1] >= K+5)
    assert last == K-4
    return minimum,count


if __name__ == "__main__":
    digest = sha256()
    cases = levels = aux = 0
    worst = (10000,0)
    for K in range(406,4800,4):
        cert = widths(K)
        margin,count = verify(K,cert)
        digest.update((str(K)+" "+",".join(map(str,cert.values()))+"\n").encode("ascii"))
        cases += 1
        levels += len(cert)
        aux += count
        worst = min(worst,(margin,K))
    print("widths PASS",cases,"cases",levels,"levels",aux,"assigned auxiliaries")
    print("minimum margin and first K",worst,"digest",digest.hexdigest())
    # Independent arithmetic check of the uniform bound at the larger inputs.
    max_bound = 0
    for d0 in range(1,20):
        N = sum(((15+d-1)//d)*(15-(3*d)//4) for d in range(d0,20))
        max_bound = max(max_bound,4*d0*(20+N)+8)
    assert max_bound == 4712
    print("maximal threshold from the 19 sums",max_bound)
