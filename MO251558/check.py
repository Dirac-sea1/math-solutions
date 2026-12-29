"""Check two illustrative permutation certificates. Standard library only."""
import json
from collections import defaultdict
from pathlib import Path


def neighbors(v, n):
    if v:
        yield v - 1
    if v + 1 < n:
        yield v + 1


def check_escape(prefix, common):
    # A served independent set must have a prefix member. Every chosen
    # prefix position forces the other occurrence of each neighbor's letter.
    mate = {}
    for i, j in common.values():
        mate[i], mate[j] = j, i
    for start in range(len(prefix)):
        forced, stack = {start}, [start]
        while stack:
            i = stack.pop()
            if any(z in forced for z in neighbors(i, len(prefix))):
                break
            for y in neighbors(i, len(prefix)):
                z = mate[y]
                if z not in forced:
                    forced.add(z)
                    stack.append(z)
        else:
            raise AssertionError(f"no forced adjacency from {start}")


def ball(adj, start, blocked, radius):
    seen = front = {start}
    for _ in range(radius):
        front = {z for y in front for z in adj[y]} - seen - {blocked}
        seen = seen | front
    return seen


def check(k, permutations):
    a, b, c = permutations
    m = len(a)
    assert 3 <= k < m
    adj = [set() for _ in range(m)]
    for p in permutations:
        assert p[0] == 0 and sorted(p) == list(range(m))
        for i, j in zip(p, p[1:] + p[:1]):
            assert i != j and j not in adj[i]
            adj[i].add(j)
            adj[j].add(i)
    for first, second in ((a, b), (b, a)):
        parity = {x: i % 2 for i, x in enumerate(first)}
        assert {parity[x] for x, y in zip(second, second[1:])
                if parity[x] == parity[y]} == {0, 1}

    plant = {frozenset((1 + i, 1 + (i + 1) % k)) for i in range(k)}
    assert all(y in adj[x] for x, y in plant)
    for x, row in enumerate(adj):
        for y in row:
            if x >= y or frozenset((x, y)) in plant:
                continue
            # Any other cycle of length <= 2k-3 has a non-plant edge xy.
            # Its complementary x-to-y path would have a midpoint at
            # distance <= k-2 from both ends without using xy.
            assert ball(adj, x, y, k - 2).isdisjoint(ball(adj, y, x, k - 2))

    common = defaultdict(list)
    for i, letter in enumerate(a + b):
        common[letter].append(i)
    check_escape(a + b, common)
    word = a + b + [x for x in c for _ in range(40)]
    n = len(word)
    # B consists of the fresh labels n+i for private positions i.
    rows = {n + i: frozenset((*common[word[i]], i)) for i in range(2 * m, n)}
    assert all(len(row) == 3 and h - n in row for h, row in rows.items())
    assert set().union(*rows.values()) == set(range(n))
    cuts = [i for i in range(n - 1) if frozenset(word[i:i + 2]) in plant]
    assert len(cuts) == k and all(j > i + 1 for i, j in zip(cuts, cuts[1:]))
    exposed = defaultdict(list)
    for i in cuts:
        exposed[word[i]].append(i)
        exposed[word[i + 1]].append(i + 1)
    assert set(exposed) == set(range(1, k + 1))

    walk = [list(neighbors(v, n)) for v in range(n)]
    jump = {}
    for i in cuts:
        walk[i].remove(i + 1)
        walk[i + 1].remove(i)
    for x, (i, j) in exposed.items():
        private = j if j >= 2 * m else 2 * m + 40 * c.index(x)
        h = n + private
        assert {i, j} <= rows[h] and h not in jump.values()
        walk[i].append(j)
        walk[j].append(i)
        jump[frozenset((i, j))] = h

    sequence, used, origins = [0], {0}, {}
    while sequence[-1] != n - 1:
        x = sequence[-1]
        y, = [z for z in walk[x] if z not in used]
        edge = frozenset((x, y))
        if edge in jump:
            origins[x] = jump[edge]
            assert edge <= rows[origins[x]]
        else:
            assert abs(x - y) == 1
        used.add(y)
        sequence.append(y)
    assert len(sequence) == len(used) == n
    assert len(origins) == len(set(origins.values())) == k
    assert n - 1 not in origins and len(sequence) + len(origins) > n
    for template in [[(0, 1)] * 3, [(0, 1), (1, 2), (2, 3), (3, 0)],
                     [(0, 1)] * 2 + [(2, 3)] * 2]:
        offset = 2 * len(template) - 4
        marked = [{i, j, offset + s} for s, (i, j) in enumerate(template)]
        d = len(set().union(*marked))
        assert d + 4 == 3 * len(marked)
        for i, row in enumerate(marked):
            assert len(row - set().union(*(marked[:i] + marked[i + 1:]))) == 1
        assert (d + 1) * 4 * m <= n - 1
    print(f"PASS k={k} m={m} n={n} cuts={cuts} jump origins and labels={origins}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for cost, data in json.loads(Path(__file__).with_name("examples.json").read_bytes()).items():
        check(int(cost), data)
