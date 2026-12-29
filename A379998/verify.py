"""Exact arithmetic checks for the length-four recurrence of OEIS A379998."""

from collections import Counter
from itertools import accumulate, combinations, product
from math import gcd

CUTS = tuple(combinations(range(5), 3))
WEIGHTS = (8, 11, 7, 2, 2)


def check(label, actual, expected):
    if actual != expected:
        raise AssertionError(f"{label}: got {actual!r}, expected {expected!r}")


def quotient(x, y):
    q, r = divmod(x, y)
    check("exact division", r, 0)
    return q


def plane_weights():
    # Subtract the fourth letter. The remaining three coordinates describe
    # the word up to translation. Each block equality gives a plane.
    normals = []
    for i, j, k in CUTS:
        row = [0] * i + [k - j] * (j - i) + [i - j] * (k - j) + [0] * (4 - k)
        check("translation invariance", sum(row), 0)
        normals.append(row[:3])

    # Cross products give the pairwise intersection lines. Normalize sign
    # and gcd, then find all planes through each line by dot products.
    lines = set()
    for (a, b, c), (d, e, f) in combinations(normals, 2):
        v = (b*f - c*e, c*d - a*f, a*e - b*d)
        g = gcd(*v)
        check("distinct planes", g > 0, True)
        if v < (0, 0, 0):
            g = -g
        lines.add(tuple(quotient(x, g) for x in v))
    widths = Counter()
    multiplicity = Counter()
    for v in lines:
        m = sum(a*v[0] + b*v[1] + c*v[2] == 0 for a, b, c in normals)
        multiplicity[m] += 1
        w = max(0, *v) - min(0, *v)
        widths[w] += m - 1
    check("line multiplicities", multiplicity, {2: 15, 4: 5})
    check("width weights", widths, dict(enumerate(WEIGHTS, 1)))


def count(n):
    tau = (0, 1, -1)[n % 3]
    events = quotient(19*n**3 + n + 4*tau, 3) + 2*n*(n % 2)
    total = n**4 - events + 9*n
    for w, c in enumerate(WEIGHTS, 1):
        r = n % w
        total += c * (quotient(n*n + r*(w-r), w) - n)
    return total


def direct_counts(limit):
    # A word first appears when n is one more than its largest letter.
    first = [0] * (limit + 1)
    for a, b, c, d in product(range(limit), repeat=4):
        s = (0, a, a+b, a+b+c, a+b+c+d)
        for i, j, k in CUTS:
            if (s[j] - s[i]) * (k-j) == (s[k] - s[j]) * (j-i):
                break
        else:
            first[1 + max(a, b, c, d)] += 1
    return list(accumulate(first))


def remainder(poly, monic):
    # Coefficients are in increasing degree throughout.
    p = poly.copy()
    while len(p) >= len(monic):
        t = p[-1]
        for i, x in enumerate(reversed(monic), start=1):
            p[-i] -= t*x
        check("monic cancellation", p.pop(), 0)
    return p


def check_series():
    den = [1]
    for w in range(1, 6):
        den = [x-y for x, y in zip(den + [0]*w, [0]*w + den)]
    check("lags", den, [1, -1, -1, 0, 0, 1, 1, 1, -1, -1, -1, 0, 0, 1, 1, -1])
    num = [0]*4 + [38, 110, 220, 344, 458, 476, 458, 356, 236, 122, 62]
    values = [count(n) for n in range(315)]
    for n in range(len(values)):
        residual = sum(c * values[n-j] for j, c in enumerate(den) if j <= n)
        check(f"coefficient {n}", residual, num[n] if n < 15 else 0)
    for divisor, expected in [
        ([-1, 1], [2880]),
        ([1, 1], [64]),
        ([1, 1, 1], [-54, -24]),
        ([1, 0, 1], [-8, 8]),
        ([1, 1, 1, 1, 1], [-8, 0, 4, 4]),
    ]:
        check(f"remainder modulo {divisor}", remainder(num, divisor), expected)


if __name__ == "__main__":
    plane_weights()
    print("PASS  45 pairs of planes, 20 lines, weights", WEIGHTS)
    counts = direct_counts(32)
    check("all alphabet sizes through 32", counts, [count(n) for n in range(33)])
    check("first entries", counts[:10], [0, 0, 0, 0, 38, 148, 406, 898, 1762, 3098])
    check("first triangle recurrence", counts[19], 92490)
    print("PASS  direct enumeration for n = 0..32, a(19) =", counts[19])
    check_series()
    print("PASS  lags, numerator, residuals through n = 314, five remainders")
