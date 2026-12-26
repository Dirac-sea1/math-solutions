"""Finite-state part of the late odd lift at k = 1 mod 4."""

if not __debug__:
    raise SystemExit("Enable assertions")

from itertools import product


def update(table, pair):
    a, b = pair
    return (b, table[a+b] if a+b < len(table) else 0)


def advance(table, pair, count):
    for _ in range(count):
        pair = update(table, pair)
    return pair


for incoming in ((0, 0), (1, 0)):
    for f0, f1 in product(((0,0,0),(1,0,0),(1,1,1)), range(2)):
        pair = incoming
        samples = []
        for val in f0:
            pair = update((val, f1), pair)
            samples.append(pair[-1])
        assert pair in ((0,0),(1,0))
        if f0 == (1,1,1) and f1 == 1:
            assert samples == [1,1,0]

states = set(product(range(3), repeat=2))
for a, b in product((1,2), range(2)):
    for initial in states:
        table = (a,0,b)
        assert advance(table, initial, 6) == advance(table, initial, 18)


def segment(i, j, length_mod12):
    table = ((1,1,2)[i%3], 0, int((1+j)%3 != 0))
    return {advance(table, pair, 6+(length_mod12-6)%12) for pair in states}


for i in range(-12,0):
    states = segment(i,i,4+2*(i+1))
    states = segment(i,i+1,-2*(i+1))
    print(i+1, sorted(states))
assert states == {(0,2)}
states = segment(0,0,4+2)
assert states == {(0,0)}
states = segment(0,1,-3)
assert states == {(0,0)}
assert advance((1,0,1),(0,0),2)==(1,0)
print("Late cycle PASS")
