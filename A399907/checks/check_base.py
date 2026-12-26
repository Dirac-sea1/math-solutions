"""Finite H1 for the moving-window criterion, with two distinct greedy traversals."""
from itertools import accumulate
from json import dumps

if not __debug__:
    raise SystemExit("Checks require Python assertions. Remove -O and -OO.")

ROWS = 41
LIMIT = 2100
HEIGHT = LIMIT * (LIMIT + 1) // 2


def tri(i):
    return i * (i + 1) // 2


def by_row():
    # A mask lists the still-unused labels. A smaller rejected bit must have
    # landed on a previously occupied sum. Terminate only at a height cutoff.
    used_sums = set()
    rows = []
    for _ in range(ROWS):
        mask = (1 << LIMIT) - 1
        total = 0
        row = []
        while total < HEIGHT:
            possible = mask
            while possible:
                bit = possible & -possible
                value = bit.bit_length()
                if total + value not in used_sums:
                    break
                possible -= bit
            if not possible:
                assert total + LIMIT >= HEIGHT
                break
            if total + value > HEIGHT:
                break
            row.append(value)
            mask ^= bit
            total += value
        sums = set(accumulate(row))
        assert len(sums) == len(row) and not (sums & used_sums)
        used_sums.update(sums)
        rows.append(row)
    return rows


def by_site():
    # Visit every site in increasing order, giving it to the first row with
    # an unused distance. Ignore later rows since they never preempt these.
    labels = [[] for _ in range(ROWS)]
    seen = [set() for _ in range(ROWS)]
    last = [0] * ROWS
    for site in range(1, HEIGHT + 1):
        for r in range(ROWS):
            jump = site - last[r]
            if jump not in seen[r]:
                labels[r].append(jump)
                seen[r].add(jump)
                last[r] = site
                break
    return labels


def verify(rows):
    """Check every clause of H1 including the packed endpoint."""
    first = [row[0] for row in rows]
    assert len(rows) == 41
    assert first[:7] == [1, 2, 4, 11, 17, 30, 40]
    assert first[40] == 1998 and rows[2][1:3] == [3, 1]
    assert all(a < b for a, b in zip(first, first[1:]))
    packed = profiles = endpoints = 0
    histogram = [0] * 4
    for r, row in enumerate(rows[:40]):
        f = first[r]
        assert all(v > 0 for v in row) and len(row) == len(set(row))
        assert len(row) >= f - 1
        if r >= 3:
            for i in range(1, f - 1):
                assert row[i] + 1 < f
                packed += 1
        if f >= 40:
            previous = set(first[:r])
            totals = list(accumulate(row))
            for i in range(1008, f - 1):
                e = totals[i] - tri(i) - f
                assert 0 <= e <= 3
                if e == 2:
                    assert f - 2 in previous
                if e == 3:
                    assert {2*i + 2 - f, 2*i + 4 - f} <= previous
                histogram[e] += 1
                profiles += 1
                endpoints += int(i + 2 == f)
    assert (packed, profiles, endpoints) == (25194, 4681, 11)
    return dict(height=HEIGHT, first=first, row_count=len(rows),
                labels=sum(map(len, rows)), packing=packed, profiles=profiles,
                endpoints=endpoints, by_excess=histogram)


if __name__ == "__main__":
    baseline = by_row()
    assert baseline == by_site()
    print(dumps(verify(baseline), indent=2))
