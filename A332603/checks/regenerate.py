"""Regenerate the OEIS A332603 table through length 1000 from the insertion rule.

Compare the digest with the public table. No download or stored data are used.
The binary output is input to the other checks through standard input.
"""
from hashlib import sha256
import sys

PIN = "6de30f2439a64b8941321e938a2fddbd4867e50c850ee8d6ad0c6cb0905469b5"


def square_through(v, i):
    for m in range(1, len(v)//2 + 1):
        lo = max(0, i-2*m+1)
        hi = min(i, len(v)-2*m)
        for start in range(lo, hi+1):
            if v[start:start+m] == v[start+m:start+2*m]:
                return True
    return False


def step(w):
    for i in range(len(w), -1, -1):
        for c in "123":
            v = w[:i]+c+w[i:]
            if not square_through(v, i):
                return i, v
    raise RuntimeError(f"No move at length {len(w)}")


def table():
    w = "1"
    lines = ["1 1\n"]
    retreats = {}
    for n in range(1, 1000):
        i, w = step(w)
        assert len(w) == n+1 and i > 0
        retreats[n-i] = retreats.get(n-i, 0) + 1
        lines.append(f"{n+1} {w}\n")
    assert retreats == {0:945, 1:31, 2:20, 4:2, 15:1}
    data = "".join(lines).encode("ascii")
    if sha256(data).hexdigest() != PIN:
        raise RuntimeError("Table mismatch")
    return data


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled.")
    sys.stdout.buffer.write(table())
