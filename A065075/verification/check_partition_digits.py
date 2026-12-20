"""Integer tests for PartitionDigits, including the finite difference test."""
from collections import Counter
from fractions import Fraction
from itertools import product

if not __debug__:
    raise RuntimeError("enable assertions")


def exact_cover(A, classes):
    assert all(0 <= h < d and A % d == 0 for h, d in classes)
    assert all(sum(i % d == h for h, d in classes) == 1 for i in range(A))
    return [(1, A, Fraction(0))] + [
        (-1, A//d, Fraction(-h, d)) for h, d in classes]


def patterns():
    for b in (3, 7, 9):
        yield exact_cover(b, [(h, b) for h in range(b)])
    yield exact_cover(21, [(1,3),(2,3)] + [(3*h,21) for h in range(7)])
    classes = [(h,21) for h in range(21) if h%3 == 0 and h%7 != 0]
    classes += [(0,77)]
    classes += [(h,33) for h in range(33) if h%3 and h%11]
    classes += [(h,231) for h in range(231)
                if not any(h%d == j for j,d in classes)]
    assert len(classes) == 49
    yield exact_cover(231, classes)
    # Positive and negative signs both have several nontrivial slopes.
    x = exact_cover(3, [(h,3) for h in range(3)])
    y = exact_cover(7, [(h,7) for h in range(7)])
    yield x + [(-s, c, t+5*c) for s,c,t in y]


def residue(x, V):
    return x.numerator * pow(x.denominator, -1, V) % V


def partition_test():
    ds = [sum(map(int,str(i))) for i in range(10000)]
    rows = tests = 0
    for pattern in patterns():
        a, b = (Counter((t+l)/c for s,c,t in pattern if s == sign
                        for l in range(1,c+1)) for sign in (1,-1))
        assert a == b
        assert sum(s*c for s,c,t in pattern) == 0
        S = sum(s for s,c,t in pattern)
        assert S%2 == 0
        for k in range(1,5):
            V = 10**k
            terms = [(s,c,residue(t,V)) for s,c,t in pattern]
            for z in range(V):
                value = sum(s*ds[(c*z+t)%V] for s,c,t in terms)
                assert value == 9*k*(S//2)
                if len(pattern) == 50:
                    assert value == -216*k
                tests += 1
            rows += 1
    for b in (3,7,9,11,21,231):
        for k in range(1,5):
            V = 10**k
            for p in range(V):
                assert sum(ds[(p+j*V)//b] for j in range(b)) == ds[p]+9*k*(b-1)//2
    print("PASS partition rows, affine inputs, floor inputs",rows,tests,6*11110)


def finite_differences():
    # Enumerate full small periods and test the derivative formula and
    # forced coarser balance, including shortened runs across a wrap.
    rows = checks = constant = 0
    longest = 0
    for K in (1, 2, 3):
        V = 10**K
        ds = [sum(map(int,str(i))) for i in range(V)]
        for slopes in [(1,-1), (1,-3), (3,-1,-1,-1),
                       (3,-3), (7,-1), (3,1,-3,-1)]:
            J = (sum(map(abs,slopes))-1)//9
            values = range(4 if len(slopes)>2 else 12)
            for ts in product(values,repeat=len(slopes)):
                pattern = [(1 if a>0 else -1,abs(a),t) for a,t in zip(slopes,ts)]
                scores = [sum(s*ds[(c*i+t)%V] for s,c,t in pattern) for i in range(V)]
                roots = [[0]*10**j for j in range(1,K+1)]
                for s,c,t in pattern:
                    for l in range(1,c+1):
                        z = (-(t+l)*pow(c,-1,V))%V
                        for row in roots:
                            row[z%len(row)] += s
                run = best = 0
                for i in range(2*V):
                    diff = scores[(i+1)%V]-scores[i%V]
                    if i < V:
                        predicted = sum(slopes)-9*sum(row[i%len(row)] for row in roots)
                        assert diff == predicted-roots[-1][i]
                        checks += 1
                    run = run+1 if diff == 0 else 0
                    best = min(V,max(best,run))
                for p in range(1,K+1):
                    w = p-1-J
                    if best >= 10**p and w >= 1:
                        assert sum(slopes) == 0 and not any(roots[w-1])
                if V>sum(map(abs,slopes)):
                    assert (best == V) == (not any(roots[-1]))
                if best == V:
                    constant += 1
                else:
                    longest = max(longest,best)
                rows += 1
    print("PASS derivative periods, entries, constant periods, longest other run",
          rows,checks,constant,longest)


if __name__ == "__main__":
    partition_test()
    finite_differences()
