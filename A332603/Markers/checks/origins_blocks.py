"""An independent blockwise check of the physical alignment calculations.

Use the first certificate's already checked overapproximation of every
gap. Do not call its matching routines.
"""
from functools import cache
from pathlib import Path
import runpy

if not __debug__:
    raise SystemExit("Run with assertions enabled, without -O or -OO.")

refs = runpy.run_path(str(Path(__file__).with_name("origins.py")))
V = refs["V"]
D = refs["D"]
E = refs["E"]
blocks = {j: [a+V[j] for a in E[V[j-11:j+11]]] for j in range(207, 990)}
exact, dangling = set(), set()


def consume(k, j, s):
    if len(s) >= 29:
        if s.startswith(D):
            assert s == D
            exact.add((k, j-1))
    elif D.startswith(s):
        if j == 990:
            dangling.add((k, len(s)))
        else:
            for block in blocks[j]:
                consume(k, j+1, s+block)


@cache
def reverse(j, r):
    # Maximum number of physical letters producible by a suffix
    # ending in V[j-1] and matching the tail of V[:r].
    if r == 0 or j == 207 or V[j-1] != V[r-1]:
        return 0
    return 1+max([0]+[reverse(j-1, r-len(x)) for x in blocks[j-1]
                      if len(x) <= r and V[r-len(x):r] == x])


@cache
def forward(i, j, p, q):
    # Issue whole blocks. Compare by longest common initial segment.
    # Count a left original letter only after its entire block matches.
    if not p:
        return max(forward(i+1, j, t, q) for t in blocks[i])
    if not q:
        return max(forward(i, j+1, p, t) for t in blocks[j])
    if q.startswith(p):
        return 1+forward(i, j, "", q[len(p):])
    if p.startswith(q):
        return forward(i, j, p[len(q):], "")
    return 0


for k in blocks:
    for block in blocks[k]:
        for start in range(len(block)):
            consume(k, k+1, block[start:])
assert len(exact) == 7 and dangling == {(984, 8), (985, 8), (986, 5)}
for k, end in sorted(exact):
    # Any unmatched head of block k has at most four symbols.
    # Ignore its value and overestimate the backward match.
    a = max(reverse(k, 179-u) for u in range(5))
    b = forward(207, end+1, "", "")
    print(k, end, a, b, k-207)
    assert a+b < k-207
print("PASS")
