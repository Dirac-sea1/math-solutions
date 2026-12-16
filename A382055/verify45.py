"""Verify A382055(45). With no options, check the arithmetic, prefix
bounds, cell list and stored transcripts. Use --test both to recompile
and repeat both finite enumerations. See Base45.md for details.
"""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
from math import isqrt
import os
import subprocess
import time

ROOT = Path(__file__).resolve().parent
M = 53360836190722814158642535518619762
Y = 2847378838973153651930796481458585799822575075799882917162333055556406
PAIR_NODES = [226, 3504, 49014, 581570, 5734093, 46050912, 294412362, 1453868448, 894520327]
LIFT_NODES = [3282, 43823, 529578, 5388584, 45238422, 306683293, 1637341722, 3333344383]


def require(b, why):
    if not b:
        raise ValueError(why)



B = 45
K = B**22
F = (K-1)//88
X8 = B**8
X9 = B**9
R = list(range(1, 44))


def prefix(ds):
    value = 0
    for x in ds:
        value = value*B+x
    return value


def root_low(t):
    return (isqrt(4*t-3)+1)//2


def gap(p, d):
    m = F+22*p+d
    return m*(m+1)-p*K


def envelope(low, high, d):
    # The successive differences equal 44*m+506-K and increase by 968.
    turn = -((44*(F+d)+506-K)//968)
    mid = max(low, min(high, turn))
    require(mid == low or gap(mid-1, d) >= gap(mid, d), "Left neighbor")
    require(mid == high or gap(mid+1, d) >= gap(mid, d), "Right neighbor")
    return gap(mid, d), max(gap(low, d), gap(high, d))


def cells(final):
    for x in range(12, final+1):
        for y in range(43, 11, -1):
            if x == y:
                continue
            start = prefix(R[:11]+[x,y])*X8
            end = start + X8 - 1
            lo = root_low(start*K) - F - 22*start
            hi = root_low((start+1)*K) - F - 22*start
            while envelope(start, end, lo)[1] >= 0:
                lo -= 1
            while envelope(start, end, hi)[0] < K:
                hi += 1
            if F+22*start+lo <= 0:
                raise ArithmeticError("Nonpositive lower bound")
            for d in range(hi-1, lo, -1):
                parity = [j for j in (0,1)
                          if (F+22*j+d)*(F+22*j+d+1) % 44 == sum(R) % 44]
                if not parity:
                    continue
                a, b = envelope(start, end, d)
                if b < 0 or a >= K:
                    continue
                a, b = max(0, a), min(b, K-1)
                # Find the entire forced leading part of the residual interval.
                reserved = []
                for j in range(21, 7, -1):
                    u, v = a//B**j, b//B**j
                    if u != v:
                        break
                    reserved.append(u%B)
                needed = reserved+[x,y]
                if any(t < 12 or t > 43 for t in reserved) or len(set(needed)) != len(needed):
                    continue
                for r in parity:
                    yield (x, y, d, r, sum(1<<z for z in reserved))


def cell_data(final):
    return ''.join(' '.join(map(str, row))+'\n' for row in cells(final))



def digits(n):
    ds = []
    while n:
        n, r = divmod(n, B)
        ds.append(r)
    return ds[::-1]


def verify():
    ds = digits(Y)
    require(M*(M+1) == Y and sorted(ds) == R and prefix(ds) == Y, "Product")
    require(ds[:11] == R[:11] and ds[11] == 16, "Leading digits")
    require(88*F+1 == K and F % 44 == 33, "Constants")
    require(prefix(R[:11]) == 35615972910605186 and X9 == 756680642578125,
            "Compiled prefix and power")
    require(root_low(prefix(R)) == 2*F, "Lower bound")
    p, rem = divmod(Y, K)
    require(M == F+22*p+11 and p % 2 == 1, "Offset")
    require(rem >= 2*B**21, "Residual")
    low = prefix(R[:11])*B**10
    high = (prefix(R[:11])*B+17)*X9 - 1
    require(low <= p <= high, "Block bounds")
    require(max(gap(q,0) for q in (low,high)) < 2*B**21, "Lower extremum")
    require(envelope(low,high,22)[0] >= K, "Upper extremum")
    residues = [r for r in range(44) if r*(r+1) % 44 == sum(R) % 44]
    require(residues == [10,21,22,33], "Digit sum")
    options = [(d,j) for d in range(1,22) for j in (0,1)
               if (F+22*j+d) % 44 in residues]
    require(options == [(10,1), (11,1), (21,0)], "Offset table")
    for d in [-1,0,10,11,21]:
        for q in (low,high,p):
            t = 22*q-F+d
            require(22*gap(q,d) == 43*F+t*(22*t+21)+d*K, "Residual identity")
    data = list(cells(16))
    require([sum(r[0] == x for r in data) for x in range(12,17)] == [45,43,15,58,58],
            "Cell totals")
    require(len(set(data)) == 219, "Duplicate cell")
    require(any((x,y,d,r) == (16,25,11,1) for x,y,d,r,w in data), "Winning cell")
    require((43*22) % 45 == 1 and K*26 < 2**127, "Implementation bounds")
    cell_bytes = cell_data(16).encode("ascii")
    require(sha256(cell_bytes).hexdigest() == "b1482b9eefb1140742cfe7cba61fe0cd56d34e02fc69c0d13c3c79bee8558322", "Cell transcript")
    print("m =", M)
    print("m(m+1) =", Y)
    print("Digits =", *ds)
    print("Verified the digit sum, three offsets, five prefix blocks and 219 lift cells.")
    print("Cell data SHA-256", sha256(cell_bytes).hexdigest(), flush=True)
    return data, cell_bytes


def check_log(program, text, data):
    hits, nodes, passed = [], [], []
    table = Counter((x,d) for x,y,d,r,w in data)
    for line in text.splitlines():
        fields = line.split()
        if line.startswith("hit "):
            _, x, d, tail, hi, lo = fields
            m = (int(hi)<<64)+int(lo)
            p = m*(m+1)//K
            require(m == F+22*p+int(d) and p%X9 == int(tail), "Hit decomposition")
            require(digits(m*(m+1))[11] == int(x), "Hit block")
            hits.append(m)
        elif line.startswith("# depth "):
            require(int(fields[2]) == len(nodes)+1, "Depth order")
            nodes.append(int(fields[4]))
        elif line.startswith("# digit "):
            x,d,n = (int(fields[i]) for i in [2,4,6])
            require(n == table[x,d], "Inconsistent number of eligible 13th digits")
            passed.append((x,d))
        elif line.startswith("# through "):
            x = int(fields[2])
            require(int(fields[4]) == sum(t[0] <= x for t in data), "Incomplete cell count")
            passed.append(x)
    key, h, l = text.splitlines()[-1].split()
    require(key == "root" and (int(h)<<64)+int(l) == M and hits == [M], "Hit list")
    if program == "pair45":
        require(passed == [(x,d) for x in range(12,17) for d in [-1,0,10,11,21]],
                "Block coverage")
        require(nodes == PAIR_NODES, "Paired traversal counts")
    else:
        require(passed == list(range(12,17)) and nodes == LIFT_NODES, "Lift coverage")
        require("# nonunit starts 1051" in text.splitlines(), "Nonunit branch count")
    return hits


def execute(name, opt, input_bytes):
    target = opt.build.resolve()
    target.mkdir(parents=True, exist_ok=True)
    exe = target/(name + (".exe" if os.name == "nt" else ".bin"))
    args = [opt.cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-ftrapv"]
    if opt.sysroot:
        args += ["--sysroot", str(opt.sysroot.resolve())]
    subprocess.run(args + [str(ROOT/(name+".c")), "-o", str(exe)], check=True)
    log = target/(name+".log")
    print(f"Running {name}. Progress in {log.name}.", flush=True)
    t0 = time.monotonic()
    with log.open("wb") as out:
        subprocess.run([str(exe)],input=input_bytes,stdout=out,check=True)
    print(f"{name} finished in {time.monotonic()-t0:.2f} seconds.", flush=True)
    return log.read_text(encoding="ascii")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--test", choices=["saved","pair","lift","both"], default="saved")
    p.add_argument("--build", type=Path, default=Path("scratch"))
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--sysroot", type=Path)
    opt = p.parse_args()
    data, payload = verify()
    results = []
    for name in ["pair45", "lift45"]:
        stored = ROOT/"results"/(name+".log")
        if opt.test in ("both",name[:-2]):
            text = execute(name,opt,payload if name=="lift45" else b"")
            if stored.exists():
                require(text == stored.read_text(encoding="ascii"), "Transcript differs")
        else:
            text = stored.read_text(encoding="ascii")
        results.append(check_log(name,text,data))
    require(results[0] == results[1], "Different hits")
    print("Both transcripts have one root and both give the same minimum.")
    if opt.test != "both":
        print("Use --test both to replay both enumerations.")


if __name__ == "__main__":
    main()
