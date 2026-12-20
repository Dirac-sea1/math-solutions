"""Independent exact checks of the identities in StraightCopy."""
if not __debug__:
    raise RuntimeError("enable assertions")


def ds(x):
    assert x >= 0
    return sum(map(int,str(x)))


def aligned():
    count = equal = 0
    maximum = -1000
    for g in range(9,1801,9):
        if g%10 == 0:
            continue
        r = len(str(g))
        a = ds(g)//9
        M = 10**(r+a)
        assert (M+g-1)//g <= 10**(1+a)
        for j in (1,10,1009):
            for v in range(1,g+1):
                old = j*M-v
                new = old+g
                diff = ds(new)-ds(old)
                assert diff == ds(j)-ds(j-1)-9*(r+a)+ds(v-1)+ds(g-v)
                assert diff <= -9
                maximum = max(maximum,diff)
                count += 1
    for r in range(1,6):
        for i in range(1,10**r+1):
            assert ds(i*(10**r-1)) == 9*r
            equal += 1
    print("PASS aligned crossings, maximum change, equal-score samples",
          count,maximum,equal)


def signed():
    tests = pieces = 0
    h = 5
    H = 10**h
    for d in (1,31,200):
        for start in (0,1,H//2-1,H-3):
            ys = [start]
            while ys[-1]+d+ds(ys[-1]) < H:
                ys.append(ys[-1]+d+ds(ys[-1]))
            for G in (-37,-9,1,18):
                for low in (-start,1,H//3,H-2):
                    C = low+max(-G,0)*H*(len(ys)+1)
                    rows = {}
                    for i,y in enumerate(ys):
                        X = C+i*G*H+y
                        A,B = divmod(X,H)
                        delta = ds(X)-ds(y)
                        assert (delta-(C+i*G))%9 == 0
                        carry = (C+y)//H
                        if G < 0:
                            B,y = H-1-y,H-1-B
                        rows.setdefault(carry,[]).append((A,B,y,delta))
                        tests += 1
                    assert len(rows) <= 2
                    for row in rows.values():
                        pieces += 1
                        if G < 0:
                            row.reverse()
                        for a,b,y,value in row:
                            assert value == ds(a)+ds(b)-ds(y)
                        for old,new in zip(row,row[1:]):
                            assert new[0]-old[0] == abs(G)
                            assert new[1]-old[1] == new[2]-old[2] > 0
    print("PASS signed samples, pieces",tests,pieces)


def high_cell():
    # Short toy intervals test just the number of samples and restart
    # formulas. They do not assert a numerical threshold for ClockSigns.
    cases = total = 0
    for d in (1,11,71):
        for v,b in ((2,2),(3,1),(3,2)):
            U = 10**v
            W = U*10**b
            for start in (0,1,10**18,10**40+1):
                j = (start+W-1)//W
                P = (j+1)*10**b-1
                assert ds(P) >= 9*b
                target = (j+1)*W
                y = start
                taken = []
                M = d
                while y < target:
                    step = d+ds(y)
                    M = max(M,step)
                    if P*U <= y:
                        offset = y-P*U
                        assert step == d+ds(P)+ds(offset)
                        taken.append(offset)
                    y += step
                assert M*(len(taken)+2) >= U
                for a,z in zip(taken,taken[1:]):
                    assert a+d+ds(P)+ds(a) == z
                total += len(taken)
                cases += 1
    print("PASS localized cells, inner samples",cases,total)


if __name__ == "__main__":
    aligned()
    signed()
    high_cell()
