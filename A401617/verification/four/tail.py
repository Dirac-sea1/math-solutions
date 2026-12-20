"""Integer and rational checks for the four-run exclusion. Standard library only."""
from fractions import Fraction as F
from functools import cache

W = (0, 100000, 83928, 54369)
M = (0, 12, 10, 6)  # hull widths in fifteenths
C = F(147, 100)
LAM = F(33, 20)
D = F(13, 18)
ELL = F(183928, 100000)
GROUPS = [(12,37,565), (14,43,507), (16,58,436), (20,61,421), (32,105,344), (50,156,308), (64,206,282), (128,259,242)]


def check_baseline():
    assert 2**13 <= LAM**18
    for i in (1,2,3):
        kids = W[1] + (W[i+1] if i<3 else 0)
        assert kids >= ELL*W[i]
        assert (F(W[i],100000)/C)**18 <= F(M[i],15)**13


def combine(i, x):
    return min(W[i], (20*x+32)//33)


@cache
def profile(i, left, depth):
    """List (distance, upper capacity) from one end of a positive-state hull.
    Distance unit is 1/(15*2**depth). Negative states reflect the order.
    """
    if depth == 0:
        return [(0,W[i])]
    children = [-1] + ([i+1] if i < 3 else [])
    if not left:
        children.reverse()
    out, old, offset = [], 0, 0
    for j in children:
        for x,v in profile(abs(j), left if j>0 else not left, depth-1):
            out.append((offset+x, combine(i,old+v)))
        old += W[abs(j)]
        offset += (M[abs(j)]+2) * 2**(depth-1)
    assert out[-1][1] == W[i]
    return out


def check_capacity(depth=9):
    den = 15*2**(depth+1)
    gap = 2**(depth+1)
    for s in (1,2):
        # Suffix of the negative left child, prefix of the positive right child.
        a,c = profile(1,True,depth), profile(s+1,True,depth)
        for x,v in a:
            for y,u in c:
                z = combine(s, v+u)
                assert (z*C.denominator)**18 * den**13 <= (
                    (100000*C.numerator)**18 * (gap+x+y)**13)
        print('capacity', s, len(a)*len(c), 'PASS')


def check_group(b, A, q):
    """b is the minimum base in this group. All y are dimensionless."""
    assert 2*A < b and A*b*b > 15
    assert 2*A*F(4,5) < b-1
    # Smaller horizon and larger count caps can only decrease the lower cost.
    # It is enough to test the left endpoint of each interval of constant caps.
    breaks = {A}
    for i in (1,2,3):
        for k in range(1, int(2*A)+1):
            y = F(15*k,M[i])
            if A <= y < 2*A:
                breaks.add(y)
    checks = 0
    for y in sorted(breaks):
        h = 0
        while 2**(h+1)*A <= y*b:
            h += 1
        assert h >= 1

        @cache
        def lower(i, j):
            cap = 1 + int(y*M[i]/(15*2**j))
            if j == h:
                return [F(0)]*(1+cap)
            v = lower(1,j+1)
            u = lower(i+1,j+1) if i<3 else [F(0)]
            z = [F(0)]
            for k in range(1, 1+min(cap,len(v)+len(u)-2)):
                z.append(F(W[i],100000)+min(v[t]+u[k-t]
                         for t in range(max(0,k+1-len(u)),min(k+1,len(v))))/LAM)
            return z

        for i in (1,2,3):
            for k,z in enumerate(lower(i,0)):
                if k:
                    assert ((k+LAM-1)/(q*z))**18 <= y**13, (b,A,q,y,i,k)
                    checks += 1
        lower.cache_clear()
    print('group',b,'A',A,'q',q,'cases',checks,'PASS')


def upper_power(t, p):
    """Round t**(-p/18) upwards to a multiple of 10**-12."""
    target = 10**(12*18)
    lo,hi = 0,10**12
    while hi-lo>1:
        mid = (lo+hi)//2
        if mid**18 * t**p >= target:
            hi = mid
        else:
            lo = mid
    assert hi**18*t**p >= target
    return F(hi,10**12)


def check_tail():
    charge = mass = F(0)
    for j,(b,t,z) in enumerate(GROUPS):
        A,q = F(t,10),F(z,1000)
        check_group(b,A,q)
        if b<128:
            end = GROUPS[j+1][0]
            s = sum(upper_power(i**3+i*i+i,13)
                    for i in range(b,end) if i not in (16,32))
        else:
            s = F(6,7)*upper_power(127,21)
        charge += LAM*C*q*s
        mass += s
        assert A**5 <= 3**18
    assert charge < F(463,10000)
    assert LAM**2 + 3 < 6
    assert 6*C*mass < F(5,10)
    print('tail charge upper',charge,'root upper',6*C*mass)
    assert F(1166+257+463,10000)+LAM <= ELL


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    check_baseline()
    check_capacity()
    check_tail()
