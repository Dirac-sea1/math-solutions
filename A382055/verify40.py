"""Reproduce the minimum for OEIS A382055 at base 40.

Python 3.10+ for the exact witness and rank checks. The exhaustive searches
add a 64-bit C compiler supporting unsigned __int128. See README.md.
"""
import argparse
from hashlib import sha256
from itertools import islice, permutations
from math import isqrt
from pathlib import Path
import os
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parent
M = 445764238155309790654088642933
Y = 198705756018183744993839822076428264324605690744587659485422
DIGITS = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 38, 27, 37, 29, 33, 36, 24, 32,
          26, 30, 31, 14, 12, 28, 16, 21, 11, 25, 35, 23, 20, 13, 34, 19, 18, 15, 22]


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def value(ds):
    acc = 0
    for d in ds:
        acc = 40 * acc + d
    return acc


def prefix_rank(size):
    """One-based lexicographic rank among all length-size arrangements."""
    available = list(range(1, 39))
    rank = 0
    for x in DIGITS[:size]:
        rank = rank * len(available) + available.index(x)
        available.remove(x)
    return rank + 1


def verify_numbers():
    require(M * (M + 1) == Y and isqrt(4 * Y + 1) == 2 * M + 1, "Product")
    require(value(DIGITS) == Y and sorted(DIGITS) == list(range(1, 39)), "Permutation")
    require([Y // 40**i % 40 for i in range(37, -1, -1)] == DIGITS, "Expansion")
    require([m for m in range(39) if m * (m + 1) % 39 == sum(DIGITS) % 39]
            == [0, 12, 26, 38], "Residue classes")
    require(DIGITS[:10] == list(range(1, 11)), "Common prefix")
    require([prefix_rank(i) for i in [14, 15, 16]] == [122600, 2942393, 67675036],
            "Prefix coverage")
    require(40**24 < 2**128 and 40**12 < 2**64, "Integer sizes")
    require(40**5 * 39 < 2**32, "Period")
    print("Verified the exact product, digit permutation, residue classes and prefix ranks.")
    print("m =", M, "\nm(m+1) =", Y, "\nDigits =", *DIGITS, flush=True)


def halves(n):
    require(0 <= n < 1 << 128, "Unrepresentable input")
    hi, lo = divmod(n, 1 << 64)
    return f"{hi} {lo}"


def forward_row(t):
    # First root whose product reaches the lower limit of this block.
    low = value((*range(1, 10), *t)) * 40**24
    m = (isqrt(1 + 4 * low) - 1) // 2
    if m * (m + 1) < low:
        m += 1
    excess = m * (m + 1) - low
    require(0 <= excess < 2 * m and 2 * m + 1 > 40**24 // 2**32, "Forward anchor")
    mask = sum(1 << (d - 10) for d in t)
    return f"{halves(m)} {halves(excess)} {mask}\n".encode("ascii")


def forward(smoke):
    if smoke:
        yield forward_row(DIGITS[9:14])
        return
    # The input stops only once the entire candidate's 14-digit prefix is included.
    perm = permutations(range(10, 39), 5)
    for t in islice(perm, prefix_rank(14)):
        yield forward_row(t)


def backward(smoke):
    # Independently enumerate 15-place prefixes in decreasing order.
    yield (halves(M) + "\n").encode("ascii")
    max_prefix = M * (M + 1) // 40**23

    def descend(p, mask, left):
        if left == 0:
            last = (p + 1) * 40**23 - 1
            m = isqrt(last)
            if m * (m + 1) > last:
                m -= 1
            deficit = last - m * (m + 1)
            require(0 <= deficit < 2 * m + 2, "Reverse anchor")
            yield f"{halves(m)} {halves(deficit)} {mask}\n".encode("ascii")
            return
        cap = max_prefix // 40**(left - 1)
        for d in range(38, 10, -1):
            b = 1 << (d - 11)
            child = 40 * p + d
            if child <= cap and (mask & b) == 0:
                yield from descend(child, mask | b, left - 1)

    it = descend(value(range(1, 11)), 0, 5)
    yield from (islice(it, 1) if smoke else it)


def joined(line):
    label, hi, lo = line.split()
    require(label in ("root", "hit", "min"), "Unknown result line")
    return int(hi) * 2**64 + int(lo)


def validate(name, log, count, smoke):
    rows = log.splitlines()
    require(joined(rows[-1]) == M, "Reported root mismatch")
    if name == "search40":
        pat = r"# anchors (\d+) intervals (\d+) window (\d+) classes (\d+)"
        expected = 1 if smoke else prefix_rank(14)
        require(rows[0] == "# wheel 14818750", "Forward wheel")
    else:
        pat = r"# blocks (\d+) intervals (\d+) roots (\d+) full (\d+) hits (\d+)"
        expected = 1 if smoke else prefix_rank(15)
        require(rows[0] == "# tail_slots 11106700", "Reverse wheel")
        require([joined(s) for s in rows if s.startswith("hit ")] == [M], "Extra hit")
    match = re.fullmatch(pat, rows[-2])
    require(match is not None, "Missing counters")
    nums = [int(x) for x in match.groups()]
    require(count == nums[0] == expected, "Missing anchor")
    if not smoke:
        require(nums[1] == prefix_rank(16), "Incorrect number of intervals")
        if name == "search40":
            require(nums[2:] == [9681688193437, 992993659845], "Range totals")
        else:
            require(nums[-1] == 1, "Unexpected solution count")
    print(rows[-2], flush=True)


def run(name, opt):
    dest = opt.build.resolve()
    dest.mkdir(parents=True, exist_ok=True)
    exe = dest / (name + (".exe" if os.name == "nt" else ".bin"))
    cmd = [opt.cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-ftrapv"]
    if opt.sysroot is not None:
        cmd.extend(["--sysroot", str(opt.sysroot.resolve())])
    subprocess.run(cmd + [str(ROOT / (name + ".c")), "-o", str(exe)], check=True)
    smoke = opt.test == "smoke"
    lines = (forward if name == "search40" else backward)(smoke)
    logfile = dest / (name + ("-smoke" if smoke else "") + ".log")
    start = time.monotonic()
    hasher = sha256()
    n = 0
    print(f"Running {name}. Progress in {logfile.name}.", flush=True)
    with logfile.open("wb") as out:
        proc = subprocess.Popen([str(exe)], stdin=subprocess.PIPE, stdout=out)
        try:
            with proc.stdin as to_program:
                while True:
                    buf = b"".join(islice(lines, 2000))
                    if not buf:
                        break
                    n += buf.count(b"\n")
                    hasher.update(buf)
                    to_program.write(buf)
        finally:
            status = proc.wait()
    require(status == 0, f"{name} failed with status {status}")
    records = n - int(name == "replay40")
    text = logfile.read_text(encoding="ascii")
    validate(name, text, records, smoke)
    if not smoke and (ROOT / "results" / logfile.name).is_file():
        saved = (ROOT / "results" / logfile.name).read_text(encoding="ascii")
        require(text == saved, "Fresh and archived logs disagree")
    print(f"Input SHA-256 {hasher.hexdigest()}\n{name} passed in "
          f"{time.monotonic() - start:.2f} seconds.", flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--test", choices=["witness", "smoke", "forward", "backward", "all"],
                    default="witness")
    ap.add_argument("--build", type=Path, default=Path("scratch"),
                    help="Dedicated directory for executable files and logs")
    ap.add_argument("--cc", default=os.environ.get("CC", "cc"), help="Clang or GCC executable")
    ap.add_argument("--sysroot", type=Path, help="Optional sysroot for a portable compiler")
    opt = ap.parse_args()
    verify_numbers()
    if opt.test in ("smoke", "forward", "all"):
        run("search40", opt)
    if opt.test in ("smoke", "backward", "all"):
        run("replay40", opt)
    if opt.test == "witness" or opt.test == "smoke":
        print("The small checks certify attainment only. Use --test all to rerun minimality.")
    elif opt.test == "all":
        print("Both exhaustive searches give the same minimum.")


if __name__ == "__main__":
    main()
