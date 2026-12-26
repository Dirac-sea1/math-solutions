"""Small certificates for the simultaneous-blocker construction.

This script never expands the large word or follows a greedy orbit.
P is the first 207 letters of A332603 at length 208, from the table
of Michael S. Branicky. Letters are 1, 2 and 3. Offsets start at zero.
"""
if not __debug__:
    raise SystemExit("Run with assertions enabled, without -O or -OO.")

P = "121312313212312131231323121312321231213123132123121312321231213212313231213123132123121312313231213123212312131231321231213123213231213212313231213123132123121312313231213123212312131231321231213123212312132"
Q = P[:179]+"3"+P[179:]
tail = "1232131213231"
L = 221
mark = "13121"


def free(w):
    for p in range(1, len(w)//2+1):
        run = 0
        for x, y in zip(w, w[p:]):
            run = run+1 if x == y else 0
            if run == p:
                return False
    return True


def put(w, k, c):
    return w[:k]+c+w[k:]


def blocks():
    assert len(P) == 207 and len(Q) == 208 and free(P) and free(Q)
    trials = [(k, c) for k in range(1, 208) for c in "123" if free(put(Q, k, c))]
    assert trials == [(1, "3"), (17, "2"), (20, "2"), (33, "3"), (36, "3"),
                      (67, "2"), (88, "2"), (91, "2"), (104, "3"), (107, "3"),
                      (123, "2"), (139, "2"), (160, "2"), (163, "2"), (176, "3"),
                      (201, "3")]
    trials.append((208, "3"))
    B = {0: Q+tail, -1: "3"+P+tail}
    assert B[-1][1:] == B[0][:179]+B[0][180:]
    for j, (k, c) in enumerate(trials, 1):
        B[j] = put(B[0], k, c)[1:]
    assert all(len(v) == L for v in B.values())
    for j, (k, c) in enumerate(trials, 1):
        assert B[j][k-1] == c
        # For aligned partial blocks, the suffix must distinguish j
        # from the preceding label, even the modified first block.
        for i in B:
            if i != j:
                assert B[i][k-1:] != B[j][k-1:]
            if i >= 1 and i != j:
                assert B[i][:k] != B[j][:k]
    return B


def verify():
    B = blocks()
    pairs = [(0, 1), (-1, 1)]
    pairs += [(i, j) for i in range(1, 18) for j in range(1, 18) if i != j]
    assert len(pairs) == 274
    comparisons = 0
    for i, j in pairs:
        pair = B[i]+B[j]
        assert free(pair)
        assert [a for a in range(2*L) if pair.startswith(mark, a)] == [212, 433]
        # A square covering the middle block can split its only mark
        # at the midpoint if that midpoint is at local offset t.
        for t in range(213, 217):
            for p in range(t+1, 225):
                if p == L:
                    continue
                r = L+t-p
                assert pair[r:r+L-t] != pair[L+t:2*L]
                comparisons += 1
    print("labels", len(B), "adjacent pairs", len(pairs),
          "split-marker comparisons", comparisons)
    print("PASS")


if __name__ == "__main__":
    verify()
