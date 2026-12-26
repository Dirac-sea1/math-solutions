"""Reconstruct each finite witness from the independent site-first traversal.

The Lean file contains compact lists. This program constructs their exact
rendering from the other traversal and compares all bytes in the data section.
It does not evaluate Lean text or replace the kernel proof.
"""
from hashlib import sha256
from json import dumps
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Checks require Python assertions. Remove -O and -OO.")

ROOT = Path(__file__).resolve().parent.parent
base = ROOT / "checks/check_base.py"
assert sha256(base.read_bytes()).hexdigest() == "855a7be17c87f483395b419af6c0071b5febe109c47992e85279ad6f7642672e"
rows = run_path(str(base))["by_site"]()
source = (ROOT / "proof/FiniteSeed.lean").read_bytes()
assert sha256(source).hexdigest() == "c946299433f5ed525533f24c7abf91775dffe6274daafc9c6eedd2056b519f39"
marker = b"noncomputable def rows : List (List (List Nat)) := [\n"
assert source.count(marker) == 1
section = source.split(marker)[1].split(b"]\n\nset_option maxHeartbeats", 1)[0]


def literal(xs):
    if all(x == xs[0] + k for k, x in enumerate(xs)):
        return f"List.range' {xs[0]} {len(xs)}"
    return "[" + ",".join(map(str, xs)) + "]"


def check():
    cap = 3_000_000
    endpoints = []
    encoded = []
    terms = blocks = 0
    assert len(rows) == 41
    for i, data in enumerate(rows):
        n = 2040 - i if i < 40 else 1
        row = data[:n]
        assert len(row) == n and all(x > 0 for x in row)
        assert 0 < sum(row) <= cap
        cap = sum(row)
        endpoints.append(cap)
        chunks = [row[k:k+32] for k in range(0, n, 32)]
        encoded.append("  [" + ", ".join(map(literal, chunks)) + "]")
        terms += n
        blocks += len(chunks)
    assert terms == 80_821 and endpoints[-1] == 1998
    assert ",\n".join(encoded).encode("ascii") == section
    print(dumps(dict(rows=len(rows), labels=terms, groups=blocks,
                     sha256=sha256(section).hexdigest(), ceilings=endpoints), indent=2))


if __name__ == "__main__":
    check()
