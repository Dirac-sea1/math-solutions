"""Targeted integer diagnostics for LocalClock and GrowingClockLift.

The two finite clock scans are separate dependencies. The small-parent
runs here test the rank argument and the copy formulas, not their
asymptotic premises or the truth of the full conjecture.
"""
from collections import defaultdict
from fractions import Fraction
from math import factorial
from random import Random

if not __debug__:
    raise RuntimeError("assertions required")


def ds(x):
    assert x >= 0
    return sum(map(int, str(x)))


def endpoints():
    assert sum(Fraction(15**j, factorial(j)) for j in range(31)) > 3000000
    assert 2*1310*114*10 < 3000000
    count = 0
    for k in [100, 101, 120, 199, 200, 201, 300, 900, 2000]:
        M = 10**k
        p0 = (99*k+99)//100
        for p in range(p0, k):
            P = 10**p
            w0 = (2*P+8)//9
            r = len(str(k*k-1))+1
            T = (10**r-1)//9
            assert 12*k < T < P and 100*(r+5) <= 11*k
            assert 100*(k+1-p) <= k+100
            assert 100*(13*k//2-r-5-9*(k+1-p))-450*(k+1) >= 165*k
            for g in range(1, 10):
                A = g*M+P
                W = 100*M*M
                assert W >= A*10**(k+1)
                assert M < A < 10*M and (A//P)%10 == 1
                a0, a1 = g*M-9*(k+1)-55, g*M+53
                for a in (a0, a1):
                    assert 0 < A-(13*k//2)-a <= 9*(w0-2*k-2)
                    assert a+9*w0 < 2*A
                lo, hi = g*M+5*P//2, g*M+15*P//2
                cases = [(a0-a0%9, P), (9,(10*M+8)//9),
                         (1, (g*M+8*P+8)//9), (g*M-P, P), (a0, P)]
                for d, v in cases:
                    assert 0 < d <= a0 and g*M+8*P <= d+9*v <= 20*M
                    left = (lo-d+8)//9
                    right = (hi-d)//9
                    assert 100*(right-left+1) > 55*P
                    assert k+10 < w0 <= left <= right < v
                    assert (d+9*left-a1)//9 >= w0
                    assert (a1-a0)//9 + 1 <= k+14
                    count += 1
    print("PASS cap, shift and tail endpoints", count)


def local_ranks():
    cases = nodes = triples = 0
    rng = Random(65075)
    for d in (1, 4, 9, 16, 43, 70, 99, 230):
        v = 6
        bound = d+9*v
        step = 100 if bound < 100 else 1000
        wmin = len(str(step))-1
        top = 10**v
        for z in sorted({0,1,bound-2,bound-1,rng.randrange(bound)}):
            if not (d+z)%3:
                continue
            # Direct positions on this one local trajectory, including
            # its potentially nonzero initial displacement.
            x = z
            entries = [z]
            while x < top:
                x += d+ds(x)
                if x >= step*len(entries):
                    entries.append(x-step*len(entries))
            assert len(entries) == top//step+1
            R = defaultdict(set)
            T = defaultdict(set)
            for w in range(wmin,v+1):
                stride = 10**(w-wmin)
                for n in range(10**(v-w)):
                    a = d+ds(n)
                    e = entries[(n+1)*stride]
                    assert 0 <= e < a+9*w
                    R[a,w].add(e)
                    if w < v and n%10 == 0:
                        T[a,w].add(e)
                        assert (a+1+e)%3
                        assert a+1 == d+ds(n+1)
                    nodes += 1
            for w in range(wmin,v):
                for a in range(d,bound+1):
                    assert R[a,w+1] <= R[a+9,w]
                    assert T[a,w] <= R[a,w]
                    assert len(R[a,w+1]) <= len(T[a,w])
                    triples += 1
                e = entries[10**(w-wmin)]
                for j in range(w-wmin+1):
                    assert e in R[d+9*j,w-j]
            cases += 1
    print("PASS local trajectories, subblocks, triples",cases,nodes,triples)


def outer_arithmetic():
    rng = Random(92026)
    counts = [0,0,0]
    aligned = 0
    for G in (1,9,10,99,211,9999,10**17+1):
        for u in (2,5,13):
            U = 10**u
            h, R = 3*u+40, 7*u+120
            H, N = 10**h, 10**R
            M = H*N
            A = G*(M-H)
            for d in (1,U//2-1):
                e = 0
                while 10**e*d < G*U:
                    e += 1
                B = 4
                V = 10**(e+B)
                assert 10*G*U >= 10**e*d >= G*U
                for _ in range(60):
                    i = rng.randrange(1,N)
                    l = rng.randrange(0,G*N+i)
                    r = (G*i-l-1)//N
                    p = G*i-r-1
                    q = G*i-l-1-r*N
                    assert -G <= r < G and 0 <= q < N and 0 <= p < (G+2)*N
                    assert p-q == l+r*(N-1)
                    v = rng.randrange(H)
                    x = i*A+l*H+v
                    assert x == p*M+(N-1-q)*H+v
                    assert ds(x) == ds(p)+9*R-ds(q)+ds(v)
                    counts[(r>0)-(r<0)+1] += 1
                    # Enforce the alignment by a displacement <V and
                    # test the stable central range on a shorter clock.
                    l -= (l+r*(N-1))%V
                    q = G*i-l-1-r*N
                    if not 0 <= q < N:
                        continue
                    assert p%V == q%V
                    m = (2*U+d-1)//d+1
                    if not G*m < p%V < V-G*m:
                        continue
                    L = rng.randrange(1,H//(10**B*U)-1)
                    j = rng.randrange(10**(B-1),10**B-1)
                    j += int(j%10 == 0)
                    v0 = (10**B*L+j)*U
                    delta = ds(L)+ds(j)+ds(p//V)-ds(q//V)
                    D = A-9*R+d-delta
                    for t in (-1,0,1,m):
                        y = rng.randrange(U)
                        v = v0+y-(U if t<0 else 0)
                        x = (i+t)*A+l*H+v
                        assert D+ds(x) == A+d+ds(y)-int(t<0)
                    aligned += 1
    assert min(counts) > 0 and aligned > 2000
    print("PASS negative/zero/positive r, selected cells",*counts,aligned)


if __name__ == "__main__":
    endpoints()
    local_ranks()
    outer_arithmetic()
