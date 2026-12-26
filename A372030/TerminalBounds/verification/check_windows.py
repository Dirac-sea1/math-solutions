"""Finite checks of the window estimates at selected prefix lengths."""
from array import array
from hashlib import sha256
from math import isqrt
import sys

N = 4_000_000
EXPECTED = "727e5b88f93530a9bbce8b9cdc74d5c8d701278f752fb0321310c2856daedf71"


def up_root(n, d):
    lo, hi = 0, n
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** d < n:
            lo = mid + 1
        else:
            hi = mid
    return lo


def v2(j):
    assert j > 0
    return (j & -j).bit_length() - 1


def check():
    if not __debug__ or sys.byteorder != "little" or array("I").itemsize != 4:
        raise SystemExit("Use little-endian 32-bit array words with assertions")
    labels = array("I", [0, 1])
    birth = array("I", [0]) * (8*N + 1)
    birth[1] = 1
    inv = array("I", [0])
    fen = array("I", [0]) * (3*N + 1)
    assert 2*N+1 < 2**32 and 8*N < 2**32
    cursor = 2
    skips = total = 0
    probes = {1, 2, 5, 6, 7, 14, 1150, 1151, 299999, 300000, 300001, N}
    probes.update(1 << j for j in range(N.bit_length()) if 1 << j <= N)
    for i in range(1, N + 1):
        while birth[cursor]:
            cursor += 1
        x = cursor
        while birth[x] or birth[x + labels[i]]:
            skips += int(not birth[x])
            x += 1
        y = x + labels[i]
        birth[x], birth[y] = 2*i, 2*i + 1
        labels.extend((x, y))
        assert 1 <= x < 3*i and 2*labels[i] <= 5*i
        # Count earlier larger even labels by a binary indexed tree.
        j = x
        incoming = i - 1
        while j:
            incoming -= fen[j]
            j -= j & -j
        assert 0 <= incoming < i and x >= i - incoming
        if i <= 1000:
            assert incoming == sum(x < z for z in labels[2:-2:2])
        inv.append(incoming)
        total += incoming
        j = x
        while j < len(fen):
            fen[j] += 1
            j += j & -j
        assert total <= skips
        if i in probes:
            b = max(isqrt(total) + 1, up_root(3*i, 3))
            p = up_root(3*i*b, 2)
            assert (b-1)**2 < total+1 or (b-1)**3 < 3*i
            assert total < b*b and 3*i <= b**3
            assert (p-1)**2 < 3*i*b <= p**2
            assert skips <= 4*total + 8080*i*p
    assert sha256(labels).hexdigest() == EXPECTED
    B, P, K = b, p, total
    print("trace", N, "K", K, "H", skips, "B", B, "P", P, "prefix probes", len(probes), flush=True)
    del fen
    max_e = max(labels[2::2])
    pos = array("I", [0]) * (N + 1)
    rank = array("I", [0]) * (N + 1)
    occupied = vacant = slack = displacement = crossing = 0
    holes = []
    for y in range(1, max_e + 1):
        born = birth[y]
        if born == 0:
            vacant += 1
            if occupied <= N - 6*P:
                holes.append(y)
        elif born % 2 == 0:
            j = born // 2
            occupied += 1
            pos[j] = occupied
            rank[j] = occupied + vacant
            assert pos[j] >= j - inv[j]
            displacement += max(0, pos[j] - j)
            crossing += max(0, rank[j] - j)
            if occupied <= N - 6*P:
                assert vacant <= 2000*P
                slack = max(slack, vacant)
    assert occupied == N and displacement <= K
    assert len(holes) >= slack and len(holes) <= 2000*P
    if N - 6*P < 0:
        assert not holes
    assert crossing <= K + 2018*N*P and skips <= 4*crossing
    assert crossing == 580403 and skips == 586803
    print("finite rank cost", crossing, "positive finite permutation displacement", displacement)
    print("all vacancies below largest even label", vacant, "holes under rank cutoff", len(holes), flush=True)
    # A horizon using only observed odd labels gives an upper bound on W.
    # Make no assumption that the other labels appear or are permanent omissions.
    cuts = array("i", [0]) * (N+2)
    for i in range(1, N+1):
        if i < pos[i]:
            cuts[i] += 1
            cuts[pos[i]] -= 1
    current = high = 0
    for i in range(1, N+1):
        current += cuts[i]
        assert 0 <= current and current*current <= K
        high = max(current, high)
    assert current == 0
    print("largest M_b", high)
    seen = bytearray(N+1)
    checks = 0
    for s in range(1, (N+1).bit_length()):
        q = 1 << s
        A = bad = used = 0
        for i in range(q-1, N+1, 2*q):
            cost = 0
            for a in range(s+1):
                j = i >> a
                assert (j + 1) == (i + 1) >> a and v2(j+1) == s-a
                assert seen[j] < s
                seen[j] = s
                cost += inv[j]
                used += 1
            A += cost
            bad += int(cost > B)
        assert A <= K and bad <= B
        checks += used
    print("distinct ancestor incidences across exact-depth classes", checks)
    count = 0
    for t in range((3*N-1).bit_length()):
        L = 1 << t
        if L < 1024*B:
            assert L*L <= 500**2 * L*B
            continue
        Q = 1 << (isqrt(L//B).bit_length()-1)
        assert 32 <= Q <= B and L >= 32*B*Q and L < 4*B*Q*Q and Q*B <= P
        assert L % (4*Q) == 0 and B+2*Q*(B+1) <= 5*P
        assert 12*Q*(1+B) < L
        assert Q*Q + (4*B + 6)*Q + 24*L < 99*B*Q*Q
        count += 1
    print("large dyadic scales checked", count)
    print("PASS finite bookkeeping, not an asymptotic estimate on K")


if __name__ == "__main__":
    check()
