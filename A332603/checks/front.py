"""Finite check after the known twentieth word, with arbitrary positive cuts."""
from collections import deque

if not __debug__:
    raise SystemExit("Run with assertions enabled, without -O or -OO.")


def free(x):
    return all(x[i:i+p] != x[i+p:i+2*p] for i in range(len(x))
               for p in range(1, (len(x)-i)//2+1))


def choices(x):
    for i in range(1, len(x)):
        for a in "012":
            y = x[:i]+a+x[i:]
            if free(y):
                yield i, y[:-1]


def run():
    start = "01020120210120102012"
    assert free(start)
    queue = deque([start])
    seen = {start}
    edges = []
    while queue:
        x = queue.popleft()
        for i, y in choices(x):
            edges.append((x, i, y))
            if y not in seen:
                queue.append(y)
                seen.add(y)
    print("reachable states", len(seen), "nontrivial arcs", len(edges))
    # Sorting these eight prefixes in the following order gives a
    # nondecreasing index. Only the last four characters of the prefix
    # graph may change on a step staying in the same class.
    classes = ("0102012021012", "0210201202101", "0121020120210",
               "0120102012021", "0120210201202", "0212010201202",
               "0212021020120", "0212012102012")
    values = (3, 2, 1, 1, 1, 0, 0, 0)
    assert set(classes) == {x[:13] for x in seen}
    ix = {p: k for k, p in enumerate(classes)}
    abstract = set()
    for x, i, y in edges:
        a, b = ix[x[:13]], ix[y[:13]]
        assert a <= b and values[a] >= values[b] + (i == 1)
        assert i >= 16 or a < b
        if a != b:
            abstract.add((a, i, b))
    print("class, cut, class", sorted(abstract))
    for x in sorted(seen):
        print(ix[x[:13]], x, " ".join(str(i) for i, _ in choices(x)))


if __name__ == "__main__":
    run()
