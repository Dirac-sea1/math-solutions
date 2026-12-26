"""Verified ranks for arbitrary ternary square-free insertion histories.

Words are normalized by the first two letters. Right-boundary potentials
use reversal. Exact finite checks, no probabilistic equality tests.
"""
from collections import Counter

if not __debug__:
    raise SystemExit("Run with assertions enabled, without -O or -OO.")


def canonical(w):
    a, b = w[:2]
    assert a != b
    c = str(3-int(a)-int(b))
    return w.translate(str.maketrans(a+b+c, "012"))


def free(w):
    return all(w[a:a+p] != w[a+p:a+2*p]
               for p in range(1, len(w)//2+1)
               for a in range(len(w)+1-2*p))


def tables():
    # Generate by appending. Construct transitions by deletion.
    table = {2: ["01"]}
    for m in range(3, 24):
        table[m] = [w for u in table[m-1] for a in "012" for w in [u+a]
                    if all(w[-2*p:-p] != w[-p:] for p in range(1, m//2+1))]
    return table


def constraints(table, d):
    # A window has d letters left and 11 right, with 2 <= d <= 11.
    # An insertion beyond the 11 visible letters on the right is inert.
    n = d+11
    result = {w: set() for w in table[n]}
    for v in table[n+1]:
        for i in range(n):
            u = v[:i]+v[i+1:]
            if not free(u):
                continue
            src = canonical(u)
            stay = canonical(v[:-1])
            grow = canonical(v[1:]) if d == 11 else v
            children = ((grow,) if i < d else
                        (stay,) if i > d else (stay, grow))
            result[src].add(children)
    return result


def assemble(table):
    ranks = {}
    for d in range(11, 1, -1):
        moves = constraints(table, d)
        ranks.update(dict.fromkeys(moves, 0))
        while True:
            update = {w: max([0]+[len(v)-1+sum(ranks[y] for y in v) for v in paths])
                      for w, paths in moves.items()}
            if all(update[w] == ranks[w] for w in moves):
                break
            assert max(update.values()) <= 21
            ranks.update(update)
        hist = Counter(ranks[w] for w in moves)
        print("left", d, "states", len(moves), "rank counts", sorted(hist.items()))
        assert max(hist) == {2: 21, 3: 10, 4: 9, 5: 6, 6: 5}.get(d, 4)
        if d == 11:
            assert hist == {0:463, 1:54, 2:132, 3:38, 4:4}
            assert all(ranks[w] == ranks[canonical(w[::-1])] for w in moves)
    return ranks


def direct(table, ranks):
    # Use insertion, every possible letter, and a direct all-factor check.
    # Independently check every inequality on the computed ranks.
    for d in range(2, 12):
        for w in table[d+11]:
            for i in range(d+11):
                for a in "012":
                    v = w[:i]+a+w[i:]
                    if not free(v):
                        continue
                    total = int(i == d)
                    if i >= d:
                        total += ranks[canonical(v[:d+11])]
                    if i <= d:
                        total += ranks[canonical(v[-22:])]
                    assert ranks[w] >= total


def left_sum(w, ranks):
    return sum(ranks[canonical(w[max(j-11, 0):j+11])]
               for j in range(2, len(w)-10))


def rises(table, ranks):
    for i, limit in [(0,10), (1,14)]:
        delta = []
        for v in table[23]:
            u = v[:i]+v[i+1:]
            if free(u):
                delta.append(left_sum(v, ranks)-left_sum(u, ranks))
        print("cut", i, "cases", len(delta), "largest rise", max(delta))
        assert max(delta) == limit


if __name__ == "__main__":
    T = tables()
    R = assemble(T)
    direct(T, R)
    rises(T, R)
    print("PASS")
