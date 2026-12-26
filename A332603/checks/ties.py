"""Two exact alternate histories from published V1000. Uses zero-based letters."""
import sys
from itertools import product

if not __debug__:
    raise SystemExit("Run with assertions enabled, without -O or -OO.")


DATA = sys.stdin.buffer.read()
B = "12010210120212010210121020102101202120102101202"


def free(v):
    # Direct factor comparisons independent of the insertion checker.
    return all(v[i:i+p] != v[i+p:i+2*p] for p in range(1, len(v)//2+1)
               for i in range(len(v)+1-2*p))


def blocked(v, i):
    # The predecessor is square-free. Every new square uses position i.
    def witness(j):
        p = abs(j-i)
        if p == 0 or 2*p > len(v):
            return False
        a, b = sorted((i, j))
        right = 0
        while right < p and b+right < len(v) and v[a+right] == v[b+right]:
            right += 1
        left = 0
        while left < a and left+right < p and v[a-left-1] == v[b-left-1]:
            left += 1
        return left+right >= p

    for d in range(1, 17):
        for j in (i-d, i+d):
            if 0 <= j < len(v) and v[i] == v[j] and witness(j):
                return True
    # If p >= 17 the repeated half has eight letters on at least one
    # side of i. Search for all equal nine-letter windows on that side.
    for offset in (0, 8):
        start = i-offset
        if start < 0 or start+9 > len(v):
            continue
        word = v[start:start+9]
        k = v.find(word)
        while k != -1:
            if abs(k-start) > 16 and witness(k+offset):
                return True
            k = v.find(word, k+1)
    return False


def legal(w):
    for i in range(len(w), -1, -1):
        for c in "012":
            if c in w[max(i-1, 0):i+1]:
                continue
            v = w[:i]+c+w[i:]
            if not blocked(v, i):
                yield i, c, v


def advance(w, steps, change=()):
    cuts, ties = [], []
    for _ in range(steps):
        choices = legal(w)
        i, c, v = next(choices)
        if len(w) in change:
            j, b, v = next(choices)
            assert i == j == len(w) and b > c
            ties.append((len(w), c, b))
        assert i > 0
        cuts.append(i)
        w = v
    assert len(ties) == len(change)
    if change:
        print("changed ties", ties)
    return w, cuts


def verify_end(w):
    assert free(w)
    pairs = [(i, c) for i, c, _ in legal(w)]
    assert pairs == [(0, "1"), (0, "2")]
    print("terminal length", len(w), "legal pairs", pairs)


def hidden(v75):
    Y, _ = advance(v75, 29, (75,79,91,98,103))
    assert Y.endswith(B)
    X = (Y[:75]+"0")[5:71]
    for i, c, T in [(79,"0","102"), (91,"1","0212012"),
                    (98,"0","12021020121012"), (103,"1","0212012102")]:
        A = T+X
        X = A+Y[:i]+c+A
    assert len(X) == 2546
    return X, Y


def verify():
    rows = DATA.decode("ascii").splitlines()
    v = rows[999].split()[1].translate(str.maketrans("123","012"))
    v75 = rows[74].split()[1].translate(str.maketrans("123","012"))
    assert len(v) == 1000 and v[:75] == v75 and free(v)
    # Independent validation against full direct comparisons on all
    # small words and on all trials of the 47-letter marker.
    for n in range(8):
        for t in product("012", repeat=n):
            w = "".join(t)
            if free(w):
                assert [(i,c) for i,c,_ in legal(w)] == [
                    (i,c) for i in range(n,-1,-1) for c in "012"
                    if free(w[:i]+c+w[i:])]
    for i in range(len(B)+1):
        for c in "012":
            w = B[:i]+c+B[i:]
            assert blocked(w,i) != free(w)

    z, _ = advance(v, 69, (1040,1044,1056,1063,1068))
    assert z.endswith(B)
    w, cuts = advance(z, 175)
    assert all(0 < i <= n-len(B) for n,i in enumerate(cuts, len(z)))
    print("five changes, then", len(cuts), "exact moves")
    verify_end(w)

    X, Y = hidden(v75)
    P = v+"0102012"
    u = P+X+v75
    assert len(u) == 3628 and free(u)
    z, first = advance(u, 29)
    assert z == P+X+Y
    w, last = advance(z, 585)
    assert all(0 < i <= n-len(B) for n,i in enumerate(last, len(z)))
    print("hidden blockers, then", len(first)+len(last), "exact moves")
    verify_end(w)


if __name__ == "__main__":
    verify()
