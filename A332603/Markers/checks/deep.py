"""A deeper marker test using only insertions in the original chain."""
import sys
from collections import Counter

if not __debug__:
    raise SystemExit("Run with assertions enabled, without -O or -OO.")

DATA = sys.stdin.buffer.read().decode("ascii")


def free(w):
    return all(w[i:i+p] != w[i+p:i+2*p] for p in range(1,len(w)//2+1)
               for i in range(len(w)+1-2*p))


def project(w, d, hi):
    # Eleven letters before the least allowed cut. Every new
    # candidate is checked up to the extra letter before truncation.
    states = [w[d-11:hi]]
    seen = set(states)
    edges = 0
    for x in states:
        for j in range(11, len(x)):
            for c in "123":
                y = x[:j]+c+x[j:]
                if not free(y):
                    continue
                edges += 1
                if y[:-1] not in seen:
                    seen.add(y[:-1])
                    states.append(y[:-1])
    print("project", d, hi, "states", len(states), "arcs", edges)
    return states, edges


def tests():
    table = DATA.splitlines()
    U = table[271].split()[1]
    P = table[207].split()[1][:207]
    Q = P[:179]+"3"+P[179:]
    assert len(U) == 272 and U[:207] == P
    D = Q[179:208]
    assert len(D) == 29
    print("D", D)
    A, av = project(U, 207, 229)
    B, bv = project(U, 242, 272)
    assert (len(A),av,len(B),bv) == (31,63,30,71)
    cases = Counter()
    for h in range(90, 208):
        for s in range(min(179,h-1)+1):
            p = h-s
            if s+2*p <= 179:
                continue
            left = Q[s:h]
            if not left.startswith(Q[h:h+p]):
                continue
            assert h+p > 208
            forced = Q[:h]+left
            assert forced.startswith(Q)
            old = forced[:179]+forced[180:]
            assert old.startswith(P)
            if not free(old):
                cases["old square"] += 1
            elif all(not x.startswith(old[196:214]) for x in A):
                assert len(old) >= 214
                cases["first projection"] += 1
            else:
                assert old[:250] == U[:250] and len(old) >= 268
                assert all(not x.startswith(old[231:268]) for x in B)
                cases["second projection"] += 1
    print("compatible short cases", cases)
    assert cases == Counter({"old square":107, "first projection":6, "second projection":7})
    return U, A, B


if __name__ == "__main__":
    tests()
