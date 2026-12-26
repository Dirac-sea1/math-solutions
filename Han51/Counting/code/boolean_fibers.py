"""Independent finite checks of the Boolean quotient dimension."""
from math import comb


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length()-1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def admissible(t):
    pos = 0
    while t:
        pos += 1
        v = t&(-t)
        if v.bit_length()<2*pos:
            return False
        t -= v
    return True


def supersets(s,k,layers):
    return sum(1<<i for i,t in enumerate(layers[k]) if s&t==s)


def check(m):
    layers = [[] for _ in range(m+1)]
    for x in range(1<<m):
        layers[x.bit_count()].append(x)
    # Neither calculation below uses an assumed multiplication rule in a basis.
    dims = [0]*5
    for k,layer in enumerate(layers):
        basis = [supersets(s,k,layers)
                 for j in range(min(k,m-k)+1) for s in layers[j] if admissible(s)]
        assert len(basis)==len(layer)==rank(basis)
        rows = []
        for h in range(len(dims)):
            if h and 2**(h-1)<=k:
                rows.extend(supersets(s,k,layers) for s in layers[k-2**(h-1)])
            dims[h] += len(layer)-rank(rows)
    for h,d in enumerate(dims):
        assert d == sum(comb(m,k) for k in range(m+1) if (k-m//2)%2**h==0)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    for n in range(13):
        check(n)
    print("PASS: all subset bases and quotient dimensions m=0..12, q=1,2,4,8,16.")
