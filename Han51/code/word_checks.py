"""Finite residue checks for the 2-adic density proof, standard library only."""
from collections import Counter
from pathlib import Path
from runpy import run_path

api = run_path(str(Path(__file__).with_name("dynamics.py")))
Jet, step_word, act, reduce_mod = (api[n] for n in ("Jet", "step_word", "act", "reduce_mod"))
P = "100"
Q = "01100"


def base_graph(bits):
    e = Jet(bits+1, bits+2)
    first = (2, reduce_mod(e.initial(), 1 << bits))
    states = [first]
    seen = {first}
    for r, s in states:
        for digit in (0, 1):
            r1, t, _ = e.transition(r, s, digit)
            child = (r1, reduce_mod(t, 1 << bits))
            if child not in seen:
                seen.add(child)
                states.append(child)
    return states


def check_parity():
    e = Jet(3, 4)
    start = (2, reduce_mod(e.initial(), 4), 0)
    states = [start]
    seen = {start}
    edges = {}
    for state in states:
        r, s, z = state
        edges[state] = []
        for digit in (0, 1):
            r1, t, L = e.transition(r, s, digit)
            child = (r1, reduce_mod(t, 4), act(L, z, 2))
            edges[state].append(child)
            if child not in seen:
                seen.add(child)
                states.append(child)
    recurrent = set(states[1:])
    assert len(recurrent) == 80
    assert all(t in recurrent for s in states for t in edges[s])
    reach = {s: {s} for s in recurrent}
    for _ in range(9):
        reach = {s: reach[t] | reach[u] for s in recurrent for t, u in [edges[s]]}
    assert all(r == recurrent for r in reach.values())
    weights = {s: 1 if s[0] >= 2 and s[1][4] % 2 else 2 for s in recurrent}
    incoming, mass = Counter(), Counter()
    for (r, b, z), w in weights.items():
        mass[(r, z)] += w
        for t in edges[(r, b, z)]:
            incoming[t] += w
    assert all(incoming[t] == 2*w for t, w in weights.items())
    assert mass == {(r, z): 16 for r in range(4) for z in range(2)}
    print("Parity: 1 transient and 80 recurrent states. Power 9 positive. Weights 16/128 per class.")


def check_loops():
    states = base_graph(3)
    assert len(states) == 502
    e = Jet(4, 5)
    counts = Counter()
    for r, start in states:
        if r:
            continue
        b = start
        increments = []
        for word in (P, Q):
            rr, b, _ = step_word(e, 0, b, word*2, 3)
            rr, t, L = step_word(e, rr, b, word, 3)
            assert rr == 0 and b == t
            a, h, c, d = L
            assert (a*d-c*h) % 4 == 1 and c % 2 == 0
            delta = {(act(L, x, 4)-x) % 4 for x in range(4)}
            assert len(delta) == 1
            increments.append(delta.pop())
        counts[tuple(increments)] += 1
    assert counts == {(0, 2): 59, (2, 0): 56}
    print("Loops: 502 reachable bases mod 8, 115 type 0. Complementary steps", sorted(counts.items()))

# Column bit masks for (v,a,ell,c,d,2z), low bit first.
A = (0, 3, 4, 4, 4, 32)
B = (58, 58, 5, 4, 4, 32)
C = (27, 31, 4, 4, 0, 32)
D = (0, 47, 5, 4, 0, 32)
columns = ((A, B), (B, A), (C, D), (D, C))


def matrix_action(cols, bitmask):
    acc = 0
    for j, c in enumerate(cols):
        if bitmask & (1 << j):
            acc ^= c
    return acc


def check_tangent():
    # Jet order 4 includes both coordinates of h_2 and h_3 with the stated scales.
    e = Jet(4, 6)
    states = base_graph(2)
    assert len(states) == 81
    for r, s in states:
        b = s + (0, 0)
        for i in (0, 1):
            _, t, L = e.transition(r, b, i)
            for j in range(len(b)):
                v = list(b)
                v[j] += 4
                _, tt, LL = e.transition(r, v, i)
                diffs = [(y-x) % 8 for x, y in zip(t, tt)]
                assert all(x in (0, 4) for x in diffs)
                assert all(x == 0 for x in diffs[5:])
                for z in (0, 1):
                    w = 2*(act(LL, z, 4)-act(L, z, 4)) % 8
                    assert w in (0, 4)
                    c = sum((x//4) << a for a, x in enumerate(diffs[:5])) + (w//4)*32
                    assert c == (columns[r][i][j] if j < 5 else 0)
            for z in (0, 1):
                assert (act(L,z+2,4)-act(L,z,4)) % 4 == 2
    for word in (P, Q):
        cols = tuple(1 << j for j in range(6))
        r = 0
        for digit in word:
            i = int(digit)
            cols = tuple(matrix_action(columns[r][i], x) for x in cols)
            r = (2*r-i) % 4
        assert r == 0 and cols == (0, 0, 31, 31, 31, 32)
        assert tuple(matrix_action(cols, x) for x in cols) == cols
    print("Tangent: all 81 bases mod 4 and both digits. Common idempotent for 100 and 01100.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    check_parity()
    check_loops()
    check_tangent()
    print("PASS")
