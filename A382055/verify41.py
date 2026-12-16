"""Verify the base-41 result for A382055. No third-party packages.

The default action checks the saved records, all three witnesses, the
prefix restriction and the arithmetic reduction. Use --test both to repeat
the two exhaustive searches. A slower interval check is available separately.
"""
from __future__ import annotations
import argparse
import math
import os
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parent
B = 41
K = B**20
F = (K - 1) // 80
C = 343955644822655
ROOTS = [
    4504194573910524879040209669995,
    4504194573910527451917122968364,
    4504194573910527610160351904620,
]
MIN = ROOTS[0]
COUNTS = [73, 1252, 18337, 225769, 2312806, 19289455, 127957551, 655403080, 1246776759]


def guard(test, why):
    if not test:
        raise ValueError(why)


def expand(x):
    stack = []
    while x:
        x, r = divmod(x, B)
        stack.append(r)
    return stack[::-1]


def base_value(ds):
    x = 0
    for a in ds:
        x = B*x + a
    return x


def offset_numerator(P, d):
    t = 20*P - F + d
    return 39*F + t*(20*t+19) + d*K


def check_algebra():
    guard(80*F + 1 == K and F % 40 == 10, "Constant or residue")
    guard(base_value(range(1, 11)) == C, "Common prefix")
    guard([q for q in range(40) if q*(q+1) % 40 == sum(range(1, 40)) % 40]
          == [4, 19, 20, 35], "Digit-sum restriction")
    low, high = C*41**9, (C+1)*41**9 - 1
    # Convexity gives an upper bound at one of the endpoints for each d.
    # For integral t the quadratic t*(20*t+19) is always nonnegative.
    guard(max(offset_numerator(p, -6) for p in [low, high]) < 0, "Lower restriction")
    guard(39*F > 0, "Upper restriction")
    possible = [d for d in range(-5, 20) if (F+d)*(F+d+1) % 20 == 0]
    guard(possible == [5, 9, 10, 14], "Offset list")
    for d in possible:
        guard(39*F + d*K > 0, "Negative residual")
        guard(max(offset_numerator(p, d) for p in [low, high]) < 20*K, "Overshoot")
    # Every low digit admissible here is simple for the quadratic lifting.
    for q in range(B):
        if (2*q+1) % B == 0:
            guard(q*(q+1) % B == 10, "Singular case")
    guard((20 * 39) % B == 1 and math.gcd(B, 20) == 1, "Inverse")
    print("Verified the four-offset bounds and invertibility conditions.")


def check_values():
    for m in ROOTS:
        y = m*(m+1)
        ds = expand(y)
        guard(sorted(ds) == list(range(1, 40)) and ds[:10] == list(range(1, 11)),
              "Invalid witness digits")
        guard(y == base_value(ds), "Recomposition")
        p, rest = divmod(y, K)
        d = m - F - 20*p
        guard(p == base_value(ds[:19]) and p // B**9 == C, "Wrong high block")
        guard(d in [5, 9, 10, 14] and 20*rest == offset_numerator(p, d), "Identity")
        print(f"m={m}    d={d}")
    print("Least candidate product =", MIN * (MIN + 1))
    print("Digits =", *expand(MIN*(MIN+1)), flush=True)


def check_log(name, text):
    found, nodes = [], []
    lines = text.splitlines()
    for line in lines:
        fields = line.split()
        if line.startswith("hit "):
            _, d, tail, hi, lo = fields
            m = (int(hi)<<64) + int(lo)
            p = m*(m+1) // K
            guard(int(d) == m - F - 20*p and int(tail) == p % B**9, "Inconsistent hit")
            found.append(m)
        if line.startswith("# depth "):
            guard(int(fields[2]) == len(nodes)+1, "Depth out of order")
            nodes.append(int(fields[4]))
    key, h, l = lines[-1].split()
    guard(key == "root" and (int(h)<<64) + int(l) == MIN, "Wrong returned root")
    if name == "search41":
        # The lexicographic rank is a count of 17-digit cells, including the final one.
        rank = 0
        unused = list(range(1, 40))
        for x in expand(MIN*(MIN+1))[:17]:
            rank = rank * len(unused) + unused.index(x)
            unused.remove(x)
        summary = re.fullmatch(r"# anchors (\d+) cells (\d+) residues (\d+)", lines[-2])
        guard(summary is not None and int(summary[2]) == rank+1, "Interval coverage")
    else:
        guard(sorted(found) == ROOTS and nodes == COUNTS, "Coverage or hit mismatch")
    return sorted(found), nodes


def build_and_run(program, opt):
    target = opt.build.resolve()
    target.mkdir(parents=True, exist_ok=True)
    exe = target/(program + (".exe" if os.name == "nt" else ".bin"))
    args = [opt.cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-ftrapv"]
    if opt.sysroot:
        args += ["--sysroot", str(opt.sysroot.resolve())]
    if program == "search41":
        args += ["-DSTOPAT=14250600ULL"]
    subprocess.run(args + [str(ROOT/(program+".c")), "-o", str(exe)], check=True)
    start = time.monotonic()
    log = target/(program+".log")
    print(f"Running {program}. Progress in {log.name}.", flush=True)
    with log.open("wb") as out:
        subprocess.run([str(exe)], stdout=out, check=True)
    text = log.read_text(encoding="ascii")
    check_log(program, text)
    old = ROOT/"results"/log.name
    if old.exists():
        guard(old.read_text(encoding="ascii") == text, "Transcript differs")
    print(f"{program} passed in {time.monotonic()-start:.2f} seconds.", flush=True)
    return text


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--test", choices=["saved", "both", "pair", "lift", "interval"],
                   default="saved")
    p.add_argument("--build", type=Path, default=Path("scratch"))
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--sysroot", type=Path)
    opt = p.parse_args()
    check_algebra()
    check_values()
    if opt.test == "interval":
        build_and_run("search41", opt)
        return
    records = {}
    for name in ["pair41", "lift41"]:
        if opt.test in ("both", name[:-2]):
            text = build_and_run(name, opt)
        else:
            text = (ROOT / "results" / (name+".log")).read_text(encoding="ascii")
        records[name] = check_log(name, text)
    guard(records["pair41"] == records["lift41"], "Enumeration results differ")
    print("Both transcripts agree at all nine comparable depths and on the three roots.")
    if opt.test != "both":
        print("Use --test both to replay both exhaustive enumerations.")


if __name__ == "__main__":
    main()
