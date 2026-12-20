"""Arithmetic checks for ShiftedCut.md. No orbit of exponential width is unrolled."""
from math import ceil, exp, gcd, log10
from random import Random


def s(x):
    return sum(map(int, str(x)))


def analytic_parameters():
    rng = Random(77)
    cases, improvements = 0, 0
    for t in (601, 800, 1000, 2001, 3300, 4096):
        for B in (10**(t-1), 10**t-1, rng.randrange(10**(t-1), 10**t)):
            for p in (ceil(100*log10(t)), t//2, t-4):
                P = 10**p
                assert P <= B//100 and p >= 100*log10(t)
                h = next(i for i in range(B//P-1, B//P-7, -1)
                         if B-6*P <= i*P <= B-P and gcd(i, 10) == 1)
                M = h*P
                a, T = 2*t+2, 10**ceil(2*log10(t))
                gap = M-9*t+2*p-(B-9*P)
                assert 0 < 3*P-9*t+2*p <= gap <= 8*P-9*t+2*p <= 9*(P-a)
                assert 12*t < T < P and 18*ceil(2*log10(t)) <= p
                assert 9*(P+t) < B//2
                assert 2*130*t >= 81*(2*t+2)
                assert 2*9*130*t >= 16*81*(t+2)
                assert 2*p-9 >= 3*p/2
                assert 10**a >= 100*M*M
                assert 10**(t+2-p)*10**t*M == 10**a*h
                improvements += 300*(t/p)*exp(-p*p/(130*t)) < 1
                cases += 1
    assert improvements > 0
    print("Symbolic large coefficient cases, nontrivial bounds", cases, improvements)


def reduced_paths():
    # Smaller lengths and cuts for direct arithmetic tests only.  The
    # concentration estimate is asymptotic and is not used in these models.
    total_steps = total_positive = total_negative = total_paths = 0
    for M in (300, 700, 900, 1100, 1300, 1700):
        P, T = 100, 50
        h = M//P
        assert gcd(h, 10) == 1
        W = 10**6
        for shift in (4, 21, 32):
            seen_tail = {}
            for z in range(0, 2*M, 11):
                x = z
                path = []
                while x < W:
                    path.append(x)
                    x += M-shift+s(x)
                seen_tail.setdefault(x-W, path)
            visited = set()
            for e, path in seen_tail.items():
                total_paths += 1
                assert not visited.intersection(path)
                visited.update(path)
                corrections = 0
                excess = 0
                for x in path:
                    delta = s(x)-shift
                    y = x+M+delta
                    corr, v = divmod((x-T) % M+delta, M)
                    assert v == (y-T) % M and corr in (-1, 0, 1)
                    if corr > 0:
                        u, a = divmod(x, M)
                        assert T-delta <= a < T and s(x) == s(u*h)+s(a)
                        total_positive += 1
                    total_negative += corr < 0
                    excess += delta
                    corrections += corr
                assert excess == (W+e-T) % M-(path[0]-T) % M+M*corrections
                total_steps += len(path)
    assert total_positive > 0 and total_negative > 0
    print("Distinct paths, steps, positive and negative wraps",
          total_paths, total_steps, total_positive, total_negative)


if __name__ == "__main__":
    analytic_parameters()
    reduced_paths()
