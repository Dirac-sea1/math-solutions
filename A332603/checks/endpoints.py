"""Check the twenty-word input and one separate off-trajectory obstruction."""
import sys
from io import StringIO

if not __debug__:
    raise SystemExit("Run with assertions enabled, without -O or -OO.")


def free(w):
    for p in range(1, len(w)//2+1):
        match = 0
        for x, y in zip(w, w[p:]):
            match = match+1 if x == y else 0
            if match >= p:
                return False
    return True


def candidates(w):
    for cut in range(len(w), -1, -1):
        for c in "012":
            u = w[:cut]+c+w[cut:]
            if free(u):
                yield cut, u


def seed():
    table = sys.stdin.buffer.read()
    data = []
    with StringIO(table.decode("ascii")) as stream:
        for n in range(1, 21):
            row, w = next(stream).split()
            assert int(row) == len(w) == n and set(w) <= set("123")
            data.append(w.translate(str.maketrans("123", "012")))
    assert data[0] == "0" and data[-1] == "01020120210120102012"
    for n, (u, v) in enumerate(zip(data, data[1:]), 1):
        i, hit = next(candidates(u))
        assert i > 0 and hit == v
        print(n, i, hit)


def obstruction():
    w = "201202101201021202102012021012010212"
    assert len(w) == 36 and free(w)
    for i in (36,37,38,17,38,41,42,43,44,45):
        cut, w = next(candidates(w))
        assert cut == i
    assert w == "2012021012010212012102012021012010212021012010"
    assert list(candidates(w)) == [(0, "0"+w)]
    print("Only prepend at the length-46 word, starting from the separate length-36 word.")


if __name__ == "__main__":
    seed()
    obstruction()
