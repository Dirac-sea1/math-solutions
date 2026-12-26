"""Independent interrupted-horizon audit of the finite A372030 trace.
No extrapolation, distribution or infinite permutation hypothesis is used.
"""
from array import array
from collections import Counter
from hashlib import sha256
from heapq import heappop, heappush
from math import isqrt
import sys

N = 4_000_000
EXPECTED = "727e5b88f93530a9bbce8b9cdc74d5c8d701278f752fb0321310c2856daedf71"


def check():
    if not __debug__ or sys.byteorder != "little" or array("I").itemsize != 4:
        raise SystemExit("Use a little-endian system with 32-bit unsigned words and assertions")
    a = array("I", [0, 1])
    born = array("I", [0]) * (6*N + 2)
    born[1] = 1
    predicted = array("I", [0])
    backlog = {}
    queue = []
    cursor = 2
    H = K = T = W = count = 0
    high = lag = lag_at = holes = holes_at = unpaid = unpaid_at = 0
    terminals = Counter()
    end_count = Counter()
    distance = Counter()
    scarce = Counter()
    shifts = Counter()
    prefix = {}
    depths = Counter()
    hist = Counter()
    minimum = None
    for i in range(1, N+1):
        d = a[i]
        blocked = []
        used_rows = set()
        while True:
            if queue:
                x = heappop(queue)
                assert x in backlog and not born[x]
            else:
                x = cursor
                cursor += 1
                if born[x]:
                    continue
            donor = born[x + d]
            if not donor:
                break
            l = donor // 2
            assert 0 < l < i and l not in used_rows
            used_rows.add(l)
            kind = "even"
            if donor % 2:
                assert a[2*l] != x
                kind = "direct" if a[2*l] < x else "chain"
            else:
                assert a[2*l] > x
            backlog.setdefault(x, []).append((i, l, kind))
            blocked.append(x)
        for y in blocked:
            heappush(queue, y)
        assert not born[x] and not born[x+d] and x+d not in backlog
        assert x < 3*i and 2*d <= 5*i and x+d < len(born)
        born[x], born[x+d] = 2*i, 2*i+1
        a.extend((x,x+d))
        high = max(high, x)
        H += len(blocked)
        events = backlog.pop(x, ())
        incoming = len(events)
        K += incoming
        if incoming:
            count += 1
            assert events[0][2] == "direct"
            seen = set()
            direct = 0
            for q,(j,l,kind) in enumerate(events):
                assert l < j < i and a[2*j] > x
                assert x + a[j] == a[2*l + (kind != "even")]
                if kind == "direct":
                    assert a[2*l] < x and a[l] > a[j]
                    T += 1
                    direct += 1
                    depths[((j+1)&- (j+1)).bit_length()-1] += 1
                else:
                    assert a[2*l] > x and l in seen
                seen.add(j)
                terminals[kind] += 1
                distance[i-j] += 1
                if i-j > lag:
                    lag,lag_at = i-j,(x,j,i)
            end_count[incoming] += 1
            hist[(incoming,direct)] += 1
        # All unfilled starts below x are exactly this row's blocked starts.
        # The rank prediction is tested later against the completed prefix.
        r = i - incoming + len(blocked)
        predicted.append(r)
        shifts[r-i] += 1
        W += max(0,r-i)
        assert len(queue) == len(backlog)
        assert len(blocked) <= len(backlog)
        if len(queue) > holes:
            holes,holes_at = len(queue),i
        if H-K > unpaid:
            unpaid,unpaid_at = H-K,i
        scarce[len(queue)] += 1
        assert 0 <= T <= K <= H <= 4*W and W <= H and K <= i*T
        assert 6272*W <= i*(i+6272)
        assert K**5 <= (T << 24)*i**8
        if backlog:
            assert H-K == sum(map(len,backlog.values()))
            # The earliest hole leaves the most even labels to its right.
            z = min(backlog)
            trailing = len(backlog[z])
            assert trailing == max(map(len,backlog.values()))
            assert z < high and not born[z] and trailing < 6*isqrt(3*i)
        else:
            assert H == K
        if i <= 1024:
            assert set(queue) == {v for v in range(1,high) if not born[v]}
            assert [j for j in range(1,i) if a[2*j] > x] == [e[0] for e in events]
            assert all(len(book)==sum(a[2*j]>val for j in range(1,i+1)) for val,book in backlog.items())
        if i in {1150,300000,N} or i & (i-1) == 0:
            prefix[i] = (K,H,W,T)
        slack = i*(i+6272)-6272*W
        if T and (minimum is None or slack < minimum[0]):
            minimum = (slack,i)
    assert not backlog and not queue and not (H-K)
    assert sha256(a).hexdigest() == EXPECTED
    occupied = 0
    for x in range(1, high+1):
        j = born[x]
        assert j
        if j % 2 == 0:
            occupied += 1
            assert predicted[j//2] == occupied
    assert occupied == N
    assert H == K == 586803 and W == 580403
    print("unique verified prefix", N, "trace",sha256(a).hexdigest())
    print("K H W T distinct inverted targets",K,H,W,T,count)
    print("actual occupied lower interval",high,"missing",0)
    print("maximum lag (label, first, fill)",lag,lag_at)
    print("maximum concurrent vacancies and first row",holes,holes_at)
    print("maximum open crossings and first row",unpaid,unpaid_at)
    print("width frequencies",sorted(scarce.items()))
    print("lag frequencies",sorted(distance.items())[:12],"maximum",max(distance))
    print("inversions by blocker",sorted(terminals.items()))
    print("target multiplicities",sorted(end_count.items())[:14],"maximum",max(end_count))
    print("positive terminal targets by (incoming, direct)",sorted(hist.items())[:25])
    print("source depths of direct terminals",sorted(depths.items()))
    print("rank shifts",sorted(shifts.items())[:25],"max",max(shifts))
    print("minimum integer slack for T > 0 and index",minimum)
    print("checkpoints i K H W T")
    for k,data in prefix.items():
        print(k,*data)
    print("PASS for these finite data only. No holes below the deep cutoff in any tested prefix.")


if __name__ == "__main__":
    check()
