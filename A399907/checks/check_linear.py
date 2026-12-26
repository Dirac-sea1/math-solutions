"""Independent entrance selectors and two input traversals for LinearEntrance."""
from pathlib import Path
from runpy import run_path
from json import dumps

from hashlib import sha256

if not __debug__:
    raise SystemExit("Checks require Python assertions. Remove -O and -OO.")

source = Path(__file__).resolve().with_name("check_base.py")
assert sha256(source.read_bytes()).hexdigest() == "855a7be17c87f483395b419af6c0071b5febe109c47992e85279ad6f7642672e"
BASE = run_path(str(source))
COUNT = 61
TOP = 5000
HEIGHT = TOP * (TOP + 1) // 2


def traversal(name):
    f = BASE[name]
    f.__globals__.update(ROWS=COUNT, LIMIT=TOP, HEIGHT=HEIGHT)
    return f()


def enumeration(first):
    previous = 20
    charged = set()
    result = []
    for r in range(40, len(first)):
        h = r // 8
        b = previous + 2*h
        b += (first[r] - b) % 2
        starts = set(first[3:r])
        while any(b+3-h <= x <= b+2*h for x in starts):
            assert b not in charged and b+1 not in charged
            charged.update((b, b+1))
            b += 2
        covers = {y for x in starts for y in range(x-2*h, x+h-1)}
        assert charged <= covers and len(covers) <= r*(3*h-1)
        assert 8*b <= 4*r*r + r - 1712
        previous = b
        result.append((b, len(charged)//2))
    return result


def jumps(first):
    # The candidate interval forbidden by x ends at x+h-3. Jump over that
    # interval at once instead of inspecting each candidate separately.
    selected = []
    previous = 20
    rejects = 0
    for r in range(40, len(first)):
        h = r // 8
        lower = previous + 2*h
        initial = lower if (first[r] + lower) % 2 == 0 else lower+1
        b = initial
        for x in first[3:r]:
            if x-2*h > b:
                break
            if b <= x+h-3:
                b = x+h-2
                if (b + first[r]) % 2:
                    b += 1
        rejects += (b-initial)//2
        selected.append((b, rejects))
        previous = b
    return selected


def trials():
    rows = traversal("by_row")
    other = traversal("by_site")
    assert rows == other
    first = [row[0] for row in rows]
    thresholds = enumeration(first)
    assert thresholds == jumps([row[0] for row in other])
    result = []
    end = 1008
    for r, (b, rejected) in enumerate(thresholds, 40):
        row = rows[r]
        f = row[0]
        h = r//8
        i = (f+b-4)//2
        assert 2*i+4 == f+b and end <= i and i+h <= f-2
        assert len(row) >= i+h+1 and f < TOP
        total = sum(row[1:i+1])
        e = total - i*(i+1)//2
        assert 0 <= e <= h
        unused = set(range(1, i+h+1)) - set(row[1:i+1])
        assert len(unused) == h
        assert sorted(unused) == row[i+1:i+h+1]
        assert sorted(row[1:i+h+1]) == list(range(1, i+h+1))
        end = i+h
        result.append([r, f, h, b, i, e, rejected])
    return dict(height=HEIGHT, rows=len(rows), labels=sum(map(len, rows)),
                columns=["r", "F", "h", "B", "I", "E", "cumulative_rejections"],
                tests=result)


if __name__ == "__main__":
    print(dumps(trials(), separators=(",", ":")))
