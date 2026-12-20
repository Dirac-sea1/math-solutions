"""Generate both return paths, with exact outward rounding of normalized lengths."""
from fractions import Fraction as F
from pathlib import Path
import sys


def generate(b, N, cost, down, up, lam=16500):
    if not __debug__:
        raise RuntimeError('Assertions required')
    assert b in (3, 5, 6, 7, 9, 10, 11) and 100 <= N <= 100000 and N % (2*b) == 0
    assert 1 <= cost <= 1800 and 16000 <= lam <= 17000
    assert lam + cost <= 18392
    assert 1 < down < 50000 and 1 < up < 50000
    def power(h, sign):
        y = F(1, 2**h)
        while y < F(1, b):
            y *= b
        return y if sign < 0 else y*b
    alpha, beta = power(down,-1), power(up,1)
    assert F(99,100) < alpha < 1 < beta < F(101,100)
    a, z = alpha/2, beta/2
    half = F(1,2)
    out = [f'enum {{b={b}, N={N}, cost={cost}, lam={lam}, minR={int(N*a)}}};']
    def path(idx, h, lo, hi, factor):
        x,y = lo,hi
        out.append(f'static const int path{idx}[][3]={{')
        for _ in range(h):
            g = b if y*b <= 2 else 1
            x = x*g/2
            y = y*g/2
            assert 0 < x <= y <= 1
            m, n = (N*x)//1, -((-N*y)//1)
            assert 0 <= m <= n <= N and g+n-m <= N
            out.append(f'{{{g},{m},{n}}},')
        out.append('};')
        assert x == lo*factor and y == hi*factor and a <= x <= y <= z
    path(1, down, half, z, alpha)
    path(2, up, a, half, beta)
    return '\n'.join(out)+'\n'


if __name__ == '__main__':
    Path('phase.h').write_bytes(generate(*map(int,sys.argv[1:])).encode('ascii'))

