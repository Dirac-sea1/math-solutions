"""Independent check using a positive expansion of the lower integral."""
from fractions import Fraction as F
from math import comb, factorial

# This computation starts from the rational endpoints alone.
P, R = (F(k, 10**20) for k in (189934925527740357379, 189934925527740357380))
a, b = (F(k, 10**17) for k in (61847851934879655, 61847851934879656))
unit = F(1, 10**38)


def bounds(x, y):
    if x > y:
        raise ValueError("reversed interval")
    return (x // unit) * unit, -((-y) // unit) * unit


# pi = 6 arcsin(1/2), successive ratios below 1/4.
s = sum(F(3*comb(2*k, k), 16**k * (2*k+1)) for k in range(70))
pi0, pi1 = bounds(s, s + F(4, 4**70))


def length(p, q):
    # sin(pi/p) = cos(pi/p - pi/2).
    def cos(t, terms):
        if not 0 < t < 1:
            raise ValueError("cosine domain")
        return sum((-t*t)**k / factorial(2*k) for k in range(terms))
    return bounds((pi0/q) / cos(pi0*(1/q-F(1, 2)), 15),
                  (pi1/p) / cos(pi1*(1/p-F(1, 2)), 14))


def raise_to(x, p):
    if not 1 < x < 2 or not 1 < p < 2:
        raise ValueError("power domain")
    # log x = 2 atanh t. Omitted sum <= 2*t^91/(1-t^2).
    t = (x-1)/(x+1)
    g = 2*sum(t**(2*j+1)/(2*j+1) for j in range(45))
    low, high = bounds((2-p)*g, (2-p)*(g + 2*t**91/(1-t*t)))
    if not 0 < low <= high < 1:
        raise ValueError("exponential domain")
    def exp(w, n):
        return sum((-w)**k / factorial(k) for k in range(n))

    return bounds(x*x*exp(high, 22), x*x*exp(low, 23))


def power(p, q, u):
    x, y = length(p, q)
    v = u/(1-u*u)
    return raise_to(x*v, p)[0], raise_to(y*v, q)[1]


def integral(p, y):
    # Integral from 0 to 1 of 1/(1+y*t^p).
    r = y/(1+y)
    term = total = 1-r
    for k in range(1, 251):
        term *= r*(k*p)/(k*p+1)
        total += term
    return total, total + r**251


def gap(p):
    y0, y1 = power(p, p, a)
    v = a/(1-a*a)
    return a-v*integral(p, y0)[1], a-v*integral(p, y1)[0]


def compare(u):
    y0, y1 = power(P, R, u)
    h = (3-u*u)*(u/(1-u*u))**2
    return h/y1-1, h/y0-1


def test(name, interval, left, right):
    low, high = interval
    if not left < low <= high < right:
        raise ArithmeticError(name)
    print(name, "in", (low // unit, -((-high) // unit)), "x 10^-38")


if __name__ == "__main__":
    # H = (2-p)(1+y)(3-y) - 2y(1-y) on the entire proposed box.
    if not ((2-P)*(1+b*b)*(3-a*a) < 2*a*a*(1-b*b)):
        raise ArithmeticError("H")
    test("C(a)", compare(a), 0, F(1, 10**18))
    test("C(b)", compare(b), -F(1, 10**18), 0)
    test("D(P,a)", gap(P), F(1, 10**21), F(2, 10**21))
    test("D(R,a)", gap(R), -F(1, 10**21), -F(9, 10**22))
    l0, l1 = length(P, R)
    test("x", (l0*a, l1*b), F("1.0265402771452918"), F("1.0265402771452919"))
