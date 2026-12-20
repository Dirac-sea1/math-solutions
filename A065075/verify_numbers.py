"""Rebuild the finite exit and residual calculations for A065075.

Run from the extracted directory with Python 3.13 and NumPy installed.
Supply the directory containing lean/bin/leanc as the only argument.
All built files stay in a new folder inside build/. No downloads.
"""
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import argparse
import json
import os
import subprocess
import sys
from uuid import uuid4

BASE = Path(__file__).resolve().parent
SRC = BASE / "verification"


def stamp():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def run():
    require(__debug__, "Python assertions must be enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path)
    args = parser.parse_args()
    cc = args.library.resolve(strict=True) / "lean/bin" / ("leanc.exe" if os.name == "nt" else "leanc")
    require(cc.is_file(), "Supply the compiler root")
    folder = BASE / "build"
    require(folder.resolve() == folder and not folder.is_symlink(), "Expected a local build directory")
    dest = folder / ("numeric-" + uuid4().hex[:12])
    dest.mkdir(parents=True)
    require(dest == dest.resolve() and not any(dest.iterdir()), "Expected a fresh numeric directory")
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_", "MATHLIB_"))}
    for key in ("TMPDIR", "TMP", "TEMP"):
        env[key] = str(dest)
    record = dict(start=stamp(), platform=sys.platform, python=sys.version.split()[0], checks=[])

    def call(label, cmd):
        t0 = stamp()
        proc = subprocess.run(cmd, cwd=dest, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              text=True, encoding="utf8", errors="replace")
        require(proc.returncode == 0 and not proc.stderr,
                f"{label}: {proc.returncode}\n{proc.stderr[-800:]}\n{proc.stdout[-300:]}")
        record["checks"].append(dict(test=label, exit=0, start=t0, end=stamp(),
                                     result_sha256=sha256(proc.stdout.encode("utf8")).hexdigest()))
        print("PASS", label, flush=True)
        return proc.stdout.strip()

    def python(name, *args):
        return call(name, [sys.executable, "-I", "-B", "-X", "utf8", SRC / name, *args])

    def build(name):
        exe = dest / (name + (".exe" if os.name == "nt" else ""))
        flags = ["-O3", "-std=c17", "-Wall", "-Wextra", "-Werror"]
        if os.name == "nt" and name == "exit_maps":
            flags.append("-DLEAN_CLANG")
        call("compile " + name, [cc, *flags, SRC / (name+".c"), "-o", exe])
        return exe

    print("New build", dest.name, flush=True)
    rows = call("base table", [build("exit_maps"), "6", "22", "32"])
    require(rows == (SRC / "exits.csv").read_text(encoding="utf-8-sig").strip(), "Unexpected base CSV")
    reflected = python("check_exits.py")
    require("PASS 32 blocks 21337888 eligible starts" in reflected, reflected)
    extension = python("check_matched_paths.py")
    require("Verified eligible through 1000101 666734 next unused 1000102" in extension, extension)
    forward = python("check_shared_clock.py", build("shared_clock"))
    require(forward.endswith("PASS 31 targets 6188294346 state visits, latest 739198"), forward)
    reverse = build("reverse_clock")
    counters = []
    for g in range(1, 10):
        fields = call("complements " + str(g), [reverse, str(g)]).split(",")
        require(len(fields) == 5 and fields[:2] == ["checked", str(g)], str(fields))
        counters.append(list(map(int, fields[2:])))
    require(sum(c[0] for c in counters) == 4597200 and max(c[1] for c in counters) == 739198
            and sum(c[2] for c in counters) == 3922499117, "Unexpected complement totals")
    more = ("density", "switches", "first_child", "uniform_gaps", "quantitative", "nested_guards",
            "phase_budget", "forward_charges", "shifted_cut", "clock_lifts", "growing_clocks", "lifted_h2",
            "partition_digits", "partition_signs", "partition_lift", "partition_separation", "straight_copy")
    for name in more:
        python("check_" + name + ".py")
    record.update(end=stamp(), status="PASS", eligible=666734, through=1000101, next_uncovered=1000102,
                  base_entries=21337888, targets=31, latest_local_index=739198,
                  direct_visits=6188294346, complement_visits=3922499117)
    with (dest / "receipt.json").open("x", encoding="utf8", newline="\n") as f:
        json.dump(record, f, indent=2)
        f.write("\n")
    print("PASS 666734 eligible values through 1000101 and the finite checks for 31 target families")


if __name__ == "__main__":
    run()
