"""Recover the four new A382055 examples using exact integer arithmetic.

The hints specify a family and the four least significant digits of t.
Search the remaining choices along that branch. This is a witness search.
No statement of minimality or global exhaustion is made.

Run with Python 3.10 or later. No dependencies or input files.
Prepared by OpenAI Codex (GPT-6).
"""
from math import isqrt

# Each tuple gives h, D, p, rho and t modulo b**4.
HINTS = {
    44: (21, 43, 19, 0, 1128652),
    48: (23, 47, 55, 46, 1976078),
    49: (23, 96, 551, 8, 4924447),
    50: (24, 49, 47, 0, 2006714),
}


def digits(x, b):
    out = []
    while x:
        x, d = divmod(x, b)
        out.append(d)
    return out


def recover(b):
    h, D, p, rho, hint = HINTS[b]
    B = b**h
    R = b-1
    a = rho + R*((p*B - 2*D*rho + 2*D*R - 1)//(2*D*R))
    e = D*(2*a+1) - p*B
    H, L = divmod(a*(a+1), B)
    # The largest offset with no spill from the low block.
    upper = (isqrt(e*e+4*D*D*(B-1-L))-e)//(2*D*D)
    width = (h+1)//2
    while True:
        room = (b**width-1-H % b**width)//p
        T = min(upper, room)
        if T >= b**((h+1)//2-2):
            break
        width += 1
        if width > b-2-h:
            raise ArithmeticError(b)
    if H//b**width != (H+p*T)//b**width or T >= b**width or e < 0:
        raise ArithmeticError('Invalid search window')
    fixed = digits(H//b**width, b)
    u = H+p*hint
    v = L+e*hint+D*D*hint*hint
    for _ in range(4):
        u, hi = divmod(u, b)
        v, lo = divmod(v, b)
        fixed.extend((hi, lo))
    used = {0, b-1, *fixed}
    if len(used) != len(fixed)+2:
        raise ArithmeticError('The supplied hint repeats a digit')
    mask = sum(1 << x for x in used)
    # Sort by the change in the next digit of the upper block.
    order = sorted(range(b), key=lambda d: (p*d) % b)
    nodes = 0

    def walk(place, t, high, low, seen):
        nonlocal nodes
        nodes += 1
        if place > T:
            m = a+D*t
            if sorted(digits(m*(m+1), b)) == list(range(1, b-1)):
                return t
            return None
        # high and low are the unprocessed parts for the current t.
        for d in order:
            nt = t+d*place
            if nt > T:
                continue
            uh, hi = divmod(high+p*d, b)
            if seen >> hi & 1:
                continue
            vl, lo = divmod(low+(e+D*D*(t+nt))*d, b)
            if lo == hi or seen >> lo & 1:
                continue
            found = walk(place*b, nt, uh, vl, seen | (1 << hi) | (1 << lo))
            if found is not None:
                return found
        return None

    t = walk(b**4, hint, u, v, mask)
    if t is None:
        raise ArithmeticError('No witness on this branch')
    return a+D*t, t, nodes


if __name__ == '__main__':
    for base in HINTS:
        root, offset, visited = recover(base)
        print(f'Base {base}   m={root}   t={offset}   nodes={visited}', flush=True)
