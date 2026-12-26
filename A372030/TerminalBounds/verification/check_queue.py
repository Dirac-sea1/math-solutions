"""Check aggregate certificates with a queue of unseen starts.

Inputs are generated only from the positive-index greedy rule. This uses
no output of the reference implementation and no default value at index
zero. The convention for the extra padding word in the final digest is zero.
"""
from array import array
from hashlib import sha256
from heapq import heappush, heappop
import sys

N = 4_000_000


def replay(rows):
    if not __debug__ or sys.byteorder != "little" or array("I").itemsize != 4:
        raise SystemExit("Enable assertions on a little-endian 32-bit unsigned array build")
    terms = array("I", [0, 1])
    old = []
    cursor = 2
    occupied = bytearray(8 * rows + 1)
    occupied[1] = 1
    seen = [0, 0, 0]
    max_h = max_x = 0
    smallest = None
    sum_labels = sum_indices = selected = 0
    head_min = tail_min = None
    first_h1 = None
    for i in range(1, rows + 1):
        step = terms[i]
        # The heap holds all examined starts not taken as an even label.
        # Remove any stale entry that has become an odd label.
        blocked = []
        while True:
            if old:
                x = heappop(old)
            else:
                x = cursor
                cursor += 1
            if occupied[x]:
                continue
            if not occupied[x + step]:
                break
            blocked.append(x)
        h = len(blocked)
        for y in blocked:
            heappush(old, y)
        assert 1 <= step <= 4 * i and 0 < x < 4 * i and x + step <= 8 * i
        occupied[x], occupied[x + step] = 2, 1
        terms.extend((x, x + step))
        if max_h < h:
            max_h = h
        if max_x < x:
            max_x = x
        seen[0] += max(61 * x - 98 * i, 0)
        seen[1] += max(100000 * x - 160669 * i, 0)
        seen[2] += h
        # Prefix checks with integer division, evaluated after each pair.
        assert seen[0] <= (i * i + 976 * i) // 16
        assert seen[1] <= 160669 * i + 160669 * 29 * i * i // 50000
        assert seen[2] <= i + i * i // 10000
        # The independent direct implementation sums positive parts.
        # Here we keep two integer totals only at selected rows.
        if 200000*x > 321339*i:
            sum_labels += x
            sum_indices += i
            selected += 1
        total = 200000*sum_labels - 321339*sum_indices
        cap = 321339*i*(60000 + 59*i)
        assert total <= cap//100000
        head_min = min(head_min or (cap, i), (cap - 100000*total, i))
        if i >= 300000:
            cap = 321339*i*(59*i - 10000000)
            assert total <= cap//100000
            tail_min = min(tail_min or (cap, i), (cap - 100000*total, i))
            allowance = 59*i*i - 10000000*i
            assert seen[1] <= (160669 * allowance) // 100000
            gap = 160669 * allowance - 100000 * seen[1]
            if smallest is None or gap < smallest[0]:
                smallest = (gap, i)
        if i > 1150:
            assert seen[2] <= i*(i+976)//6272
            gap = i*(i+976) - 6272*seen[2]
            if first_h1 is None or gap < first_h1[0]:
                first_h1 = (gap, i)
    assert len(terms) == 2 * rows + 2
    print("rational queue", total, "minimum slacks for nonempty prefixes", head_min, tail_min)
    print("selected rows", selected, "label and index totals", sum_labels, sum_indices)
    print("all prefixes 0 through", rows, "passed")
    print("positive 61/98, positive 100000/160669, skips", *seen)
    print("stronger induction base since 300000, min scaled slack and index", smallest)
    print("skip bound above 1150, min scaled slack and index", first_h1)
    print("max skips per row", max_h, "maximum even label", max_x)
    print("SHA-256 of little-endian label words with zero at offset 0",
          sha256(terms).hexdigest())
    # W using the final finite odd set bounds W for the infinite complement.
    # It is computed only as diagnostic data, never extrapolated.
    ranks = array("I", [0]) * (max_x + 1)
    for j in range(1, max_x + 1):
        ranks[j] = ranks[j - 1] + (occupied[j] != 1)
    w = 0
    for i in range(1, rows + 1):
        w += max(ranks[terms[2 * i]] - i, 0)
        assert w <= i + i * i // 10000
    assert w <= seen[2]
    print("positive rank displacement with horizon", rows, "is", w)


if __name__ == "__main__":
    replay(N)
