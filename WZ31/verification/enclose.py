"""Rational bounds for the optional numerical part of Wang-Zhao Problem 3.1."""
from fractions import Fraction as Q
from math import factorial


P = Q("1.89934925527740357379")
R = Q("1.89934925527740357380")
A = Q("0.61847851934879655")
B = Q("0.61847851934879656")


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def outward(low, high):
    """Keep denominators small, rounding outwards on a fixed rational grid."""
    scale = 10**32
    check(low <= high, "interval order")
    return Q((scale * low) // 1, scale), Q(-((-scale * high) // 1), scale)


def atan_sum(q, n):
    return sum(Q((-1)**k, (2*k + 1) * q**(2*k + 1)) for k in range(n))


def pi_bounds():
    # Machin's formula. Even term counts give lower bounds.
    return outward(16*atan_sum(5, 26) - 4*atan_sum(239, 27),
                   16*atan_sum(5, 27) - 4*atan_sum(239, 26))


def sinc_sum(x, n):
    check(0 < x < 2, "sinc argument")
    return sum((-x*x)**k / factorial(2*k + 1) for k in range(n))


def inverse_length(p, q):
    """Bound 1/L for every parameter in [p,q] by decreasing sinc."""
    lo, hi = pi_bounds()
    return outward(sinc_sum(hi/p, 20), sinc_sum(lo/q, 21))


def power_bounds(w, p):
    """Expand w^p at 1. From degree two the terms are positive."""
    check(1 < p < 2 and Q(1, 2) < w < 1, "binomial domain")
    term = total = Q(1)
    for k in range(90):
        term *= (k-p) * (1-w) / (k+1)
        total += term
    # Subsequent ratios are below 1/2, so the omitted sum is below term.
    return total, total + term


def v(u):
    return u / (1-u*u)


def z_bounds(p, q, u):
    """Enclose (L v)^(-parameter) throughout [p,q] at this u."""
    lo, hi = inverse_length(p, q)
    return outward(power_bounds(lo/v(u), q)[0], power_bounds(hi/v(u), p)[1])


def c_bounds(u):
    lo, hi = z_bounds(P, R, u)
    factor = (3-u*u) * v(u)**2
    return factor*lo - 1, factor*hi - 1


def tail_sum(p, z, n):
    check(0 < z < 1 and p > 1, "tail series")
    return sum((-1)**(k-1) * z**k / (p*k-1) for k in range(1, n+1))


def gap_bounds(p, u):
    lo, hi = z_bounds(p, p, u)
    return (u-1 + v(u)*tail_sum(p, lo, 70),
            u-1 + v(u)*tail_sum(p, hi, 71))


def main():
    check(1 < P < R < 2 and 0 < A < B < 1, "box")
    # H_p(y) = p*y^2 - 2*(p-1)*y + 3*(2-p), y = u^2.
    check(R*B**4 - 2*(P-1)*A**2 + 3*(2-P) < 0, "H upper bound")
    al, ah = c_bounds(A)
    bl, bh = c_bounds(B)
    eps = Q(1, 10**18)
    check(0 < al <= ah < eps and -eps < bl <= bh < 0, "C bounds")
    check(gap_bounds(P, A)[0] > Q(1, 10**21) > eps*(B-A), "lower parameter")
    check(gap_bounds(R, A)[1] < -Q(9, 10**22), "upper parameter")
    sl, sh = inverse_length(P, R)
    check(Q("1.0265402771452918") < A/sh < B/sl < Q("1.0265402771452919"),
          "original coordinate")
    print("PASS: H < 0, 0 < C(a) < 1e-18, -1e-18 < C(b) < 0")
    print("PASS: D(P,a) > 1e-21, D(R,a) < -9e-22")
    print("PASS: bounds for x = L u")


if __name__ == "__main__":
    main()
