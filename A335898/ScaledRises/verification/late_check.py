"""Independent integer checks for the small late lifts in Sections 7 to 12 of the article.
Supply the witness text file with
one pair k, hex(z) on each line, as emitted by late_inputs.py.
"""

if not __debug__:
    raise SystemExit("Enable assertions")
from functools import lru_cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import sys


Q = [0,0,28]
for i in range(3,403):
    Q.append((Q[-1]+1) << i)


@lru_cache(maxsize=8192)
def first_strip(l, j):
    """Exact sample recursion. The sole possible pulse is phase positions back."""
    assert 2*j >= Q[l] and l >= 2
    if j <= Q[l]:
        return 0
    if l == 2:
        assert j <= 33
        return int(j in (29,30,32,33))
    assert j <= Q[l]+Q[l-1]
    phase = (j-Q[l])%3
    if not phase:
        return 0
    return first_strip(l-1, (j-phase) >> l)


def successor(pair, table):
    a,b = pair
    return b, table[a+b] if a+b < len(table) else 0


def iterate(pair, table, count):
    # Skip repeated states by the actual period, without a prescribed modulus.
    seen = {}
    while count:
        if pair in seen:
            count %= seen[pair]-count
            if not count:
                break
            seen.clear()
        seen[pair] = count
        pair = successor(pair,table)
        count -= 1
    return pair


def check(k, z):
    assert 9 <= k <= 401 and k%4 == 1 and z%6 == 0
    p = 1 << k
    P = 2*p
    q = p*z
    u = (P+1)*q
    x = u+P+1
    N,J = u//P, u//(P+2)
    U,V = divmod(z,P)
    L,H = divmod(z,P+2)
    assert U%3 == L%3 == 1 and z//2%2 == L%2
    assert min(V,P-V,H,P+2-H) >= 100
    assert all(first_strip(k-1,i)==1 for i in (z,z+U,z-L-1))
    assert first_strip(k-1,z-1)==0
    assert (N-24)//p == z+U and (N-24)//(p+1) == z-L-1
    assert (J-15)//p == (J+2)//p == z-L-1
    assert u == (P+2)*J+H and H%12 == 0 and J%6 == 4
    assert Q[k] < q-15 and q+1 <= Q[k]+Q[k-1]
    assert Q[k] < J-15 and J+2 <= Q[k]+Q[k-1]
    assert Q[k]+Q[k-1]+24 < N and N+5 < (p+2)*(Q[k-1]+1)
    assert (N+5)//p <= Q[k-1]+Q[k-2]
    assert Q[k+1] < u-12*P-2 and x < (P+3)*(Q[k]+1)
    assert N%3 == 0 and u == P*N
    assert first_strip(k,q) == 0 and first_strip(k,q+1) == 1
    assert all(first_strip(k,j) == 0 for j in range(q-15,q+1))
    assert all(first_strip(k,j) == int(j%3!=0) for j in range(J-15,J+3))
    assert all(first_strip(k-1,j//den) == 1
               for j in (N-24,N+5) for den in (p,p+1))
    for den in (p,p+1):
        assert (N-24)//den == (N+5)//den

    # Lower triples. A pair 00 or 10 at a residue 0 is preserved.
    allowed = {(0,0),(1,0)}
    for a,b in product(((0,0,0),(1,0,0),(1,1,1)),(0,1)):
        pairs = allowed
        for option in a:
            pairs = {successor(pair, (option,b)) for pair in pairs}
        assert pairs <= allowed
    pairs = allowed
    left = {}
    for j in range(N-24,N+6):
        if j >= N-15:
            assert len(pairs) == 1
            left[j] = sum(next(iter(pairs)))
            assert left[j] == (1,1,2)[j%3]
        pairs = {successor(pair,(1,1)) for pair in pairs}

    # Independently split at every quotient change in all three options.
    # The two positions before the starting pair have the same bounds.
    def options(j):
        i0,i1,i2 = (j//den for den in (P,P+1,P+2))
        assert q-15 <= i1 <= q and J-15 <= i2 <= J+2
        return left[i0],first_strip(k,i1),first_strip(k,i2)
    start = u-12*P
    assert max(options(start-2)+options(start-1)) <= 2
    pairs = set(product(range(3),repeat=2))
    blocks = 0
    for target in (x-1,x):
        while start < target:
            table = options(start)
            end = min(target,*((start//den+1)*den for den in (P,P+1,P+2)))
            assert start < end and options(end-1) == table
            pairs = {iterate(pair,table,end-start) for pair in pairs}
            start = end
            blocks += 1
        assert {sum(pair) for pair in pairs} == {1}
    return blocks


def records():
    if len(sys.argv) != 2:
        raise SystemExit("Supply the late witness text file")
    for line in Path(sys.argv[1]).read_text(encoding="ascii").splitlines():
        k, z = line.split()
        yield int(k), int(z, 16)


if __name__ == "__main__":
    digest = sha256()
    ks = []
    count = 0
    for k,z in records():
        ks.append(k)
        count += check(k,z)
        digest.update(f"{k} {hex(z)}\n".encode("ascii"))
        first_strip.cache_clear()
    assert ks == list(range(9,402,4))
    print("late lift PASS",len(ks),"cases",ks[0],ks[-1],count,"quotient blocks")
    print("input SHA-256",digest.hexdigest())
