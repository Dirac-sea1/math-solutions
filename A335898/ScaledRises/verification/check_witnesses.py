"""Second replay of the 99 late witnesses in Scaled Rises.

Read only the integers, recompute term offsets by descent and evaluate a
finite window by powers of transition maps. The proof inputs are the
plateau, first-strip identity and the allowed pair before a lower triple.
The program does not use proposed phases for the upper sequence, a forced
starting state, the predicted upper period, or a search procedure.
"""
from functools import cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import sys

# This script must be run with assertions enabled.
if not __debug__:
    raise SystemExit("Enable assertions")

base = [0, 1, 1]
for j in range(3, 34):
    base.append(sum(base[t // base[t]] for t in (j-1, j-2)))
Q, low = {2: 28}, {2: 14}
for i in range(3, 404):
    Q[i] = (Q[i-1] + 1) * (1 << i)
    low[i] = low[i-1] * (1 << i) + 2
    assert 2*low[i] <= Q[i]


@cache
def strip(i, j):
    """Term minus 2^i on the plateau and first strip."""
    while i > 2:
        if j <= Q[i]:
            assert j >= low[i]
            return 0
        assert j < Q[i] + Q[i-1] + 1
        # Exactly one or neither of j-2, j-1 can be in the pulse phase.
        t = j-1 if (j-1-Q[i]) % 3 == 0 else j-2
        if (t-Q[i]) % 3:
            return 0
        j, i = t >> i, i-1
    assert i == 2 and low[2] <= j < len(base)
    return base[j]-4


def advance(pair, table):
    x, y = pair
    return y, table[x+y] if x+y < len(table) else 0


# Verify the invariant used to start a local lower recurrence.
allowed = {(0, 0), (1, 0)}
for mask, right, start in product((0, 4, 7), (0, 1), sorted(allowed)):
    state = start
    for bit in (2, 1, 0):
        state = advance(state, ((mask >> bit) & 1, right))
    assert state in allowed


@cache
def lower(k, j):
    if j < Q[k] + Q[k-1] + 1:
        return strip(k, j)
    p = 1 << k
    assert k % 4 == 1 and Q[k] % 3 == 0 and (p+1) % 3 == 0
    assert Q[k] // (p+1) >= low[k-1]
    assert Q[k] <= j <= Q[k+1] and j // p <= Q[k-1]+Q[k-2]
    assert j // (p+2) <= Q[k-1] and Q[k] // (2*p) >= low[k-1]
    # Start at the beginning of a triple, leaving three full triples.
    begin = j-j % 3-9
    assert begin >= Q[k]
    states = allowed
    for t in range(begin, j):
        options = strip(k-1, t//p), strip(k-1, t//(p+1))
        states = {advance(s, options) for s in states}
    sums = {sum(s) for s in states}
    assert len(sums) == 1
    return sums.pop()


# Represent each possible ordered pair of samples truncated at three.
# Any sum at least three forces the next quotient onto the plateau.
all_pairs = tuple(product(range(4), repeat=2))


@cache
def jump(options, e):
    if e == 0:
        return tuple(4*b+c for b, c in
                     (advance(s, options) for s in all_pairs))
    step = jump(options, e-1)
    return tuple(step[i] for i in step)


def check(k, z):
    p, P = 1 << k, 2 << k
    assert z > 0
    q = p*z
    x = (P+1)*(q+1)
    assert (lower(k, q), lower(k, q+1)) == (0, 1)
    begin = x-14*P
    assert Q[k+1]+2 <= begin and x <= Q[k+2]
    assert (begin-2)//(2*P) >= low[k] and (x-1)//(P+3) <= Q[k]
    # Cut at the union of denominator multiples. Values inside each
    # half-open run share the same set of three sample options.
    cuts = {begin, x-1, x}
    for den in (P, P+1, P+2):
        cuts.update(range((begin//den+1)*den, x, den))
    points = sorted(cuts)
    states = set(range(16))
    for lo, hi in zip(points, points[1:]):
        options = tuple(lower(k, lo//d) for d in (P, P+1, P+2))
        assert all(0 <= a <= 3 for a in options)
        assert all(lo//d == (hi-1)//d for d in (P, P+1, P+2))
        distance = hi-lo
        while distance:
            bit = distance.bit_length()-1
            f = jump(options, bit)
            states = {f[s] for s in states}
            distance -= 1 << bit
        if hi in (x-1, x):
            assert {sum(all_pairs[s]) for s in states} == {1}
    lower.cache_clear()
    strip.cache_clear()
    return len(points)-1


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Supply the late witness text file")
    lines = Path(sys.argv[1]).read_text("ascii").splitlines()
    expected = range(9, 402, 4)
    assert len(lines) == len(expected)
    total = 0
    digest = sha256()
    for k, line in zip(expected, lines):
        idx, val = line.split()
        z = int(val, 16)
        assert idx == str(k) and 0 < z < 1 << (k*k)
        total += check(k, z)
        digest.update(f"{k} {z:#x}\n".encode("ascii"))
    print("Second replay PASS", len(lines), "witnesses", total, "runs")
    print("Input SHA-256", digest.hexdigest())
