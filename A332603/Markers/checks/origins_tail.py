"""Test a short expanded physical suffix against every factor of Q."""
from pathlib import Path
import runpy

if not __debug__:
    raise SystemExit("Run with assertions enabled, without -O or -OO.")

env = runpy.run_path(str(Path(__file__).with_name("origins.py")))
V, gap, D = env["V"], env["gap"], env["D"]
Q = V[:179]+D


def advance(j):
    pairs = {(a, a+1) for a, c in enumerate(Q) if c == V[j]}
    for i in range(j+1, 990):
        pairs = {(a, b+len(z)+1) for a, b in pairs for z in gap(i)
                 if Q.startswith(z+V[i], b)}
    return pairs


def retreat(j):
    pairs = {(a, a+1) for a, c in enumerate(Q) if c == V[989]}
    for i in range(988, j-1, -1):
        expanded = [V[i]+z for z in gap(i+1)]
        pairs = {(a-len(x), b) for a, b in pairs for x in expanded
                 if a >= len(x) and Q[a-len(x):a] == x}
    return pairs


assert advance(948) == retreat(948) == {(54, 96)}
assert advance(947) == retreat(947) == set()
print("Expanded physical interval [947,990) cannot occur in Q.")
print("PASS")
