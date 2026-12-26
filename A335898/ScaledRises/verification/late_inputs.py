"""Deterministic search for the finite late lifts. The separate checker
uses only the emitted integers. No search completeness is assumed.
"""

if not __debug__:
    raise SystemExit("Enable assertions")
from math import isqrt


def E(i):
    return i*(i+1)//2


def cells(intervals, mul, den, low, span):
    """Filter integer z by mul*z/den in low+[0,span) modulo 3."""
    out = []
    for a, b in intervals:
        v = (a*mul//den-low)//3
        while True:
            start = ((3*v+low)*den + mul-1)//mul
            if start >= b:
                break
            end = ((3*v+low+span)*den + mul-1)//mul
            if max(a,start) < min(b,end):
                out.append((max(a,start),min(b,end)))
            v += 1
    return out


def pick(k):
    p = 1 << k
    P = 2*p
    M = [0,0,29]
    for i in range(3,k):
        M.append((M[-1] << i)+1)
    a = M[k-1]+102*M[k-1]//(100*P)
    b = M[k-1]+198*M[k-1]//(100*P)
    first = (isqrt(8*(k-2)+1)-1)//2+1
    for i in range(first,k-1):
        D = 1 << (E(k-1)-E(i))
        length = (80 if i == k-3 else 32 if i == k-2 else 6)*D
        if b-a > length:
            a = (a+b-length)//2
            b = a+length
        ranges = [(a,b)]
        for A,B in ((1,1),(P+1,P),(P+1,P+2)):
            ranges = cells(ranges,A,B*D,M[i]%3,2)
        assert ranges, (k,i)
        if i == k-2:
            for d in (P,P+2):
                ranges = cells(ranges,1,d,1,1)
            for lo,hi in ranges:
                L, U = lo//(P+2), lo//P
                bot = max(lo,(P+2)*L+100,P*U+100)
                end = min(hi,(P+2)*(L+1)-99,P*(U+1)-99)
                z = bot+(6*L-bot)%12
                if z < end:
                    return z
            raise ValueError(k)
        if i == k-3:
            # Favor a small difference modulo 3 of the final two positions.
            S = P*(p+1)
            def score(interval):
                left,right = interval
                diff = ((left+right)//2) % (3*S)
                return (min(diff,3*S-diff),left-right)
            a,b = min(ranges,key=score)
        else:
            a,b = max(ranges,key=lambda ab:ab[1]-ab[0])
    raise ValueError(k)


if __name__ == "__main__":
    for k in range(9,402,4):
        print(k,hex(pick(k)),flush=True)
