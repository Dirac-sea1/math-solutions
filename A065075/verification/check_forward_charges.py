"""Arithmetic replay of the first two joint tests in ForwardCharges.md."""
from pathlib import Path
from runpy import run_path

phase = run_path(str(Path(__file__).with_name("check_phase_budget.py")))
s = phase["s"]
out = phase["power_exits"](109)
m, q, g, c = 118, 3, 4, 1000
d = 100
budget = len(phase["rank_table"](d, q, g)) - 1
assert budget == 9
seen = [[], []]
predicted = [[], []]
for j, (_, e) in enumerate(out, 1):
    B = 1+9*j
    if not m+9*g <= B <= c-10:
        continue
    p = (B+1+e) % 9
    if p == m % 9:
        predicted[0].append((j, e, m-s(e)))
    if 2*p % 9 == m % 9:
        z = m+e+s(e)
        for v in range(max(0, z-9*(q+1)), z+1):
            if v+s(v) == z:
                predicted[1].append((j, e, m-s(v)))
    for D in range(m-9*g, m+1):
        if (D-1-B) % 9:
            continue
        y = e
        for i in (0, 1):
            assert y < 10**((B-D+1)//9)
            jump = D+s(y)
            if jump == m:
                seen[i].append((j, e, D))
            y += jump

assert [sorted(x) for x in seen] == [sorted(x) for x in predicted]
assert not set(seen[0]).intersection(seen[1])
basic, second = [[(j, e) for j, e, D in row if D == d+1] for row in seen]
assert len(basic) == 5 and len(second) == 9
assert max(len(basic), len(second)) <= budget < len(basic) + len(second)
print("Time zero", basic)
print("Time one", second)
print("PASS for joint count", len(basic)+len(second), "against conditional maximum", budget)
