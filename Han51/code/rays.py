"""Exact certificates for infinitely many shifted Stern Hankel determinants.

Standard Python 3.11 or newer, no packages. Run python -I -B rays.py.
All array coefficients are given in ascending degree. The small certificate
uses elimination in a finite field. The larger one uses only integer arithmetic.
"""
from math import gcd


def require(statement, context):
    if not statement:
        raise ArithmeticError(context)


def exact(x, y):
    q, r = divmod(x, y)
    require(r == 0, "inexact recurrence division")
    return q


def stern(last):
    values = [0, 1]
    for j in range(2, last + 1):
        k = j // 2
        values.append(values[k] + (values[k + 1] if j % 2 else 0))
    return values


def remainder(q):
    c = sum(q[2::3])
    return sum(q[::3]) - c, sum(q[1::3]) - c


def mod_det(rows, p):
    a = [[x % p for x in row] for row in rows]
    det = 1
    for i in range(len(a)):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            det = -det
            a[i], a[pivot] = a[pivot], a[i]
        v = a[i][i]
        det = det * v % p
        inv = pow(v, -1, p)
        for j in range(i + 1, len(a)):
            t = a[j][i] * inv % p
            for k in range(i, len(a)):
                a[j][k] = (a[j][k] - t * a[i][k]) % p
    return det


def small_certificate():
    """An independent proof for powers of two starting from order 16."""
    s = stern(34)
    q = [14, 23, 25, 26, 33, 15, 5, 17, 32, 25, 28, 21, 21, 32, 6, 36, 1]
    h = mod_det([s[i:i+16] for i in range(16)], 37)
    residuals = [sum(c * s[j+i] for i, c in enumerate(q)) % 37 for j in range(18)]
    a, b = remainder(q)
    require((h, q[0], a % 37, b % 37) == (5, 14, 28, 35), "base data")
    require((a*a - a*b + b*b) % 37 == 30, "coprimality")
    require(residuals == [0]*17 + [30], "residuals")
    initial = [mod_det([s[i+1:i+n+1] for i in range(n)], 37) for n in range(1, 16)]
    require([n for n, d in enumerate(initial, 1) if not d] == [4], "small orders")
    print("order 16, mod 37: H=5, constant=14, norm=30, next residual=30")


def scaled_rows(limit):
    """Yield (n, p_n), where p_n is the bordered determinant over 2^(n-2)."""
    s = stern(2*limit + 2)
    prev = [1, 1, -1]
    row = [1, -2, 0, 1]
    yield 2, prev
    for n in range(3, limit + 1):
        yield n, row
        if n == limit:
            return
        c = row[-1]
        d = exact(sum(x*y for x, y in zip(row, s[n:n+n+1])), 2)
        u = exact(sum(x*y for x, y in zip(row, s[n+1:n+n+2])), 2)
        require(c != 0 and d != 0, ("unshifted singularity", n))
        a = c*u + row[-2]*d
        l, b, den = c*d, d*d, c*c
        out = [exact(l*x - a*y - b*z, den)
               for x, y, z in zip([0]+row, row+[0], prev+[0, 0], strict=True)]
        require(out[-1] == d, ("leading coefficient", n))
        prev, row = row, out


def prime_support_complement(a, b):
    """Return the largest divisor of |a| relatively prime to b, for a nonzero."""
    a = abs(a)
    require(a >= 1, "zero modulus")
    while (d := gcd(a, b)) > 1:
        a //= d
    return a


def pairs(limit=4095):
    """For each m use one arbitrary prime of the returned coprime divisor."""
    previous = None
    for n, row in scaled_rows(limit + 1):
        c, e = row[-1], (-1)**n * row[0]
        require(c and (e != 0 or n == 4), ("initial values", n))
        if previous is not None:
            m, h, d, norm = previous
            # Any prime divisor of the remaining integer is a valid witness.
            test = prime_support_complement(c, 2*h*d*e*norm)
            yield m, test
        a, b = remainder(row)
        previous = (n, c, e, a*a - a*b + b*b)


def main():
    small_certificate()
    bound = 4095
    cert = dict(pairs(bound))
    require(set(cert) == set(range(2, bound + 1)), "incomplete seed range")
    missing = [m for m in cert if cert[m] == 1]
    print("direct seed tests without a witness:", missing)
    # Check every odd part. All orders before the first good seed are
    # within the independently specified finite range of the recurrence.
    last = 0
    for odd in range(1, bound + 1, 2):
        m = odd
        while m <= bound and cert.get(m, 1) == 1:
            m *= 2
        require(m <= bound, ("no seed", odd))
        last = max(last, m // odd)
    print("odd parts certified:", (bound + 1)//2, "largest start multiplier:", last)


if __name__ == "__main__":
    main()
