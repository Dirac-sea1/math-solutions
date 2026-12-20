"""Reproduce and check the common-entrance residual summaries."""
from argparse import ArgumentParser
from pathlib import Path
import subprocess

parser = ArgumentParser()
parser.add_argument("executable", type=Path)
parser.add_argument("--output", type=Path)
args = parser.parse_args()
records = []
total = passed = latest = 0
for g, lo, hi in [(1, 13, 13)] + [(g, 21, 25) for g in range(1, 10)]:
    cmd = [args.executable.as_posix(), str(g), str(g), "9", str(lo), str(hi)]
    res = subprocess.run(cmd, capture_output=True, check=True, text=True)
    assert not res.stderr
    rows = res.stdout.splitlines()
    assert len(rows) >= 8
    records.append(f"test,{g},{lo},{hi}")
    records.extend(rows)
    need = {d for d in range(lo, hi+1) if (d+g)%3}
    size = 6*(g+1)*10000
    for i in range(4, 10):
        flag, dep, n, left = rows[i-4].split(",")
        assert flag == "depth" and int(dep) == i and int(n) == size
        size = 10*int(left)
    assert size == 0
    for row in rows[6:-1]:
        flag, base, h, t, level, final = row.split(",")
        assert flag == "passed" and int(base) == int(h) == g
        assert 4 <= int(level) <= 9 and 0 <= int(final) < 4600000
        need.remove(int(t))
        latest = max(latest, int(final))
        passed += 1
    assert not need
    flag, terms = rows[-1].split(",")
    assert flag == "terms"
    total += int(terms)
    print(g, lo, hi, terms, flush=True)
data = ("\n".join(records)+"\n").encode("ascii")
assert passed == 31 and latest < 800000
if args.output:
    with args.output.open("xb") as out:
        out.write(data)
else:
    assert data == Path(__file__).with_name("shared_clock.csv").read_bytes()
print("PASS", passed, "targets", total, "state visits, latest", latest)
