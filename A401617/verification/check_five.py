"""Independent checks for the all-base five-run exclusion.
Python 3.10 or later, standard library only. A checked range illustrates
the general theorem, which is proved in the accompanying Lean files.
"""
from fractions import Fraction as Q
from math import isqrt


def need(ok, message):
    if not ok:
        raise ArithmeticError(message)


def direct(n, length=5):
    b = 2
    while b**(length-1) <= n:
        prev = -1
        count = 0
        x = n
        while x:
            x, r = divmod(x, b)
            count = count+1 if r == prev else 1
            if count >= length:
                return b
            prev = r
        b += 1
    return 0


def sieve(M):
    X = 2**M
    strips = [[] for _ in range(M+1)]
    for s in range(M):
        t = 2**s
        for a in range(31*t, X, 64*t):
            strips[s+1].append((2, a, a+2*t))
    for b in range(3, isqrt(isqrt(X))+1):
        h = 1+b+b*b+b**3
        t = 1
        while t*b**4 < X:
            level = t.bit_length()-1
            for j in range(1, (X-1)//(t*b**4)+1):
                a = t*(j*b**4+(j % b)*h)
                if a < X:
                    strips[level].append((b,a,a+t))
            t *= b
    live = bytearray([1])*X
    counts = [X]*(M+5)
    for d in reversed(range(M)):
        old = counts[d+1]
        loss = [0, 0, 0]
        for b, a, z in strips[d]:
            if any(live[a:z]):
                loss[min(b-2, 2)] += z-a if b > 2 else live[a:z].count(1)
        for b, a, z in strips[d]:
            live[a:min(z, X)] = bytes(min(z, X)-a)
        now = live.count(1)
        counts[d] = now
        starts = live.count(b'\x00\x01')
        h = 1 << max(0, d-1)
        cuts = sum((i % h != 0 and live[i-1] != live[i]) for i in range(1, X))
        need(1000*loss[0] <= 55*old and 1000*loss[1] <= 34*old and
             1000*loss[2] <= 29*old, ('loss', M, d, loss))
        need(100*2**d*starts <= 31*now and 100*2**d*cuts <= 33*now, ('cuts', M, d))
        need(3*now >= 2*counts[d+4], ('four stages', M, d))
    need(M % 4 != 0 or counts[0] >= Q(32,3)**(M//4), ('lower bound', M))
    return live


def check_constants():
    B, T, U = Q(55,1000), Q(34,1000), Q(29,1000)
    C = B+T+U
    g, h, a = Q(3,2), Q(31,100), Q(33,100)
    need(1 <= g*(1-C)**2*(1-B-T)*(1-B), 'four layers')
    need(h/2+C <= h*(1-C), 'new gaps')
    need(a/2+2*(T+U) <= a*(1-C), 'new misaligned edges')
    need(g*(Q(1,32)+a/64) <= B, 'binary')
    need(g*g*(Q(1,81)+4*h/512) <= T, 'ternary')
    lo = g**2*(Q(1,256)+2*h/512)
    mid = g**3*sum(Q(1,b**4)+4*h/8192 for b in (5,6,7))
    tail = g**4*(Q(1,3*7**3)+32*h/2**17)/(1-g/8)
    need(lo+mid+tail <= U, 'all other bases')
    print('Exact budget margin for bases 4 and above', U-(lo+mid+tail))


def best(n):
    # Enumerate all bases still capable of a strictly longer run.
    # For n >= 3 the expansion in base n-1 is 11.
    top = 2 if n >= 3 else 1
    b = 2
    while b**top <= n:
        x, prev, count = n, -1, 0
        while x:
            x, r = divmod(x, b)
            count = count+1 if prev == r else 1
            prev = r
            top = max(top, count)
        b += 1
    return top


def check_levels(hi):
    levels = [best(n) for n in range(1 << hi)]
    need(levels[:4] == [1,1,1,2] and levels[13]==3 and levels[80]==4, 'examples')
    need(all(b <= a+1 for a,b in zip(levels,levels[1:])), 'jump')
    need(max(levels) == hi, 'longest')
    for M in range(0,hi+1,4):
        X = 1 << M
        vals = levels[:X]
        for k in range(4,M):
            w = 2**(k+1)
            for start in range(0, X, w):
                tile = vals[start:start+w]
                # Crossings that lie after a safe point must remain in this tile.
                last = max((i for i,v in enumerate(tile) if v < 5), default=None)
                if last is not None:
                    need(k in tile[last:], ('tile',k,start,last))
            need(w*vals.count(k) >= Q(32,3)**(M//4), ('exact',k,M))
    print('Maximum frequencies', {k:levels.count(k) for k in sorted(set(levels))})


def main():
    check_constants()
    check_levels(16)
    for M in [0,1,2,3,4,5,6,7,8,12,16,18]:
        live = sieve(M)
        for x, val in enumerate(live):
            need(bool(val) == (not direct(x)), ('disagreement', M, x))
        print(M, len(live), live.count(1), flush=True)


if __name__ == '__main__':
    main()
