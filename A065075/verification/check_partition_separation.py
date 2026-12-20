"""Check Section 7 arithmetic by recovering candidate coefficients.

This tests short lists of parameter points on both sides of the size
ranges. The density bound and the asymptotic transfer are analytic.
"""
from bisect import bisect_left

if not __debug__:
    raise RuntimeError("enable assertions")


def probes(m,K,n,h):
    # For any hypothetical representation, F*10^q-z lies strictly
    # between 0 and 10^p. Thus the next p-place multiple determines F.
    # The algebraic bounds of (10) give the wider box used below.
    limit = 10**(h//10)
    qmax = (K+n+1)//2
    powers = [1]
    for _ in range(qmax):
        powers.append(powers[-1]*10)
    checks = 0
    for p in range(K-h//10,K+n+2):
        P = 10**p
        f = m//P+1
        if f > limit:
            continue
        r = f*P-m
        assert 0 < r <= P
        q = bisect_left(powers,(r+f-1)//f,1)
        # Every larger q only increases z.
        if q <= p//2:
            z = f*powers[q]-r
            assert z > limit
        checks += 1
    return checks


def main():
    count = checks = 0
    for n in (1,2):
        h = 1000*n
        for e in (0,n):
            b = h
            positions = [10**b]
            for j in range(1,4):
                b += h+10*j*n+e
                positions.append(10**b)
            K = b
            base = 3*positions[3]-sum(positions[:3])
            for G in (1,10**n-1,10**n):
                for s in (0,1,10**n-1):
                    m = G*base+s
                    assert 2*G*10**K < m < 10**(K+n+1)
                    assert 4*h <= K <= 4*h+63*n
                    checks += probes(m,K,n,h)
                    count += 1
    print("PASS separated test points, possible leading coefficients",count,checks)


if __name__ == "__main__":
    main()
