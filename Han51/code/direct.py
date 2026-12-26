"""Replay the projective state against exact rational Hankel systems."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

files = Path(__file__).parent
dyn = run_path(str(files/"dynamics.py"))
Jet, step_word, prefix, act = (dyn[n] for n in ("Jet", "step_word", "prefix", "act"))


def coef(size):
    row = [1]
    d = 1
    while d < size:
        new = [0] * (len(row) + 2*d)
        for i, v in enumerate(row):
            for shift in (0, d, 2*d):
                new[i + shift] += v
        d *= 2
        row = new
    return row[:size]


def determinant(rows):
    if not rows:
        return 1
    a = [r.copy() for r in rows]
    den = sign = 1
    for i in range(len(a) - 1):
        if not a[i][i]:
            pivot = next((j for j in range(i + 1, len(a)) if a[j][i]), None)
            if pivot is None:
                return 0
            a[i], a[pivot] = a[pivot], a[i]
            sign *= -1
        for b in a[i + 1:]:
            for j in range(i + 1, len(a)):
                b[j], rem = divmod(b[j]*a[i][i] - b[i]*a[i][j], den)
                assert rem == 0
        den = a[i][i]
    return sign*a[-1][-1]


def direct_states(n, s):
    # One elimination on H_n. Its last inverse column also gives Q_(n-1)/h_(n-1).
    rows = [[F(z) for z in s[i:i+n]] + [F(-s[n+i]), F(i == n-1)] for i in range(n)]
    for i in range(n):
        p = next(j for j in range(i, n) if rows[j][i])
        rows[i], rows[p] = rows[p], rows[i]
        rows[i] = [x/rows[i][i] for x in rows[i]]
        for j, r in enumerate(rows):
            if j == i or not r[i]:
                continue
            rows[j] = [u-r[i]*v for u, v in zip(r, rows[i])]
    Q = [r[n] for r in rows] + [F(1)]
    h = sum(a*b for a, b in zip(Q, s[n:]))
    numerator = [r[-1]*h for r in rows]
    assert h and all(sum(a*b for a,b in zip(Q,s[i:])) == 0 for i in range(n))
    return numerator, Q


def valuation(n):
    if n == 0:
        return float("inf")
    return (n & -n).bit_length()-1


def residue(q, m):
    return q.numerator * pow(q.denominator, -1, m) % m


def series(poly, d):
    a, b = [0]*(d+1), [0]*(d+1)
    for v in poly[::-1]:
        a, b = [v-b[0]] + [2*x-y for x,y in zip(b,b[1:])], [x-y for x,y in zip(a,b)]
    return list(zip(a, b))


def quotient(p, q, d):
    P, Q = series(p,d), series(q,d)
    # Low-to-high triangular solve in Q[x]/(x^2+x+1-2u).
    c, h = Q[0]
    norm = c*c-c*h+h*h
    out = []
    for i in range(d+1):
        u, v = P[i]
        for j, (a,b) in enumerate(out):
            y,z = Q[i-j]
            u -= a*y - b*z + 2*b*Q[i-j-1][1]
            v -= b*y + a*z - b*z
        out.append(((u*(c-h)+v*h)/norm,(v*c-u*h)/norm))
    return out

def expected(poly, den, r, d):
    ((U,V), *terms) = quotient(poly, den, d)
    eps = int(r in (1, 2))
    scale = 2 if r < 2 else 1
    a,b = terms[0]
    base = ((V-eps)/2, a/scale, (b+int(r>=2)*a)/(2*scale),
            *(v*2**j/scale for j,pair in enumerate(terms[1:]) for v in pair))
    # Homogeneous scalar coordinates, including singular input.
    X, Y = poly[0]+(V-U)*den[0], den[0]
    z = (Y/X if r == 0 else X/(Y-X) if r == 1 else
         (X-Y)/(2*Y) if r == 2 else X/(2*Y))
    return base,z


def replay():
    bits = 10
    m = 1 << bits
    e = Jet(bits+1,bits+2)
    s = [0]+coef(100)
    for n in range(2,49):
        p,q = direct_states(n, s)
        b,z = expected(p,q,n%4,e.d)
        r,actual,L = step_word(e,2,e.initial(),prefix(n),bits)
        assert r == n%4
        assert tuple(residue(x,m) for x in b) == actual, n
        assert residue(z,m//2) == act(L,0,m//2), n
        D = determinant([s[i+1:i+n+1] for i in range(n)])
        extra = valuation(D) - (n-2)
        want = (1+valuation(z.numerator) if r == 0 else
                1+valuation((z+1).numerator) if r == 1 else 0)
        assert extra == want and (D == 0) == (n == 4)
    print("PASS: n = 2..48, direct rational Hankel systems, weighted jets mod 1024,")
    print("scalar mod 512 and exact shifted determinant valuations including n = 4.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    replay()
