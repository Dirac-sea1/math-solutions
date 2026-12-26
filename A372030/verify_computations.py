"""Reproduce the finite part of Ranks and Inversions with CPython.

Run with python -I -B -X utf8 verify_computations.py. All input programs
are local, pinned below, and use the standard library. No network or Lean
is needed for the numerical checks.
"""
from array import array
from contextlib import redirect_stdout
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from io import StringIO
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parent / "verification"
PINS = {
    "check_transfer.py": "e2698f80f78bc4ae77941c421e5d800a780f59e8154f9591974c368d15823ff1",
    "check_single_hypothesis.py": "759f309df03e3ee21c903234b3ee7824fa2f252dfcd4c1c93875cfcda086ebca",
    "check_queue.py": "3ac13651564f583eb9abe72f33f9cee3338ac77bfa90373f7d6151f2276f4b01",
    "check_shift.py": "889727793c41a1c46b679ea27fbb6d6e0a7f61ad8ee352273bd1bc4173ad45cd",
}
LABELS = "727e5b88f93530a9bbce8b9cdc74d5c8d701278f752fb0321310c2856daedf71"


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def source(name):
    f = ROOT / name
    require(f.is_file() and f.resolve() == f, "Expected a regular file " + name)
    require(sha256(f.read_bytes()).hexdigest() == PINS[name], "Source mismatch in " + name)
    return f


def main():
    require(__debug__, "Enable assertions")
    require(sys.flags.isolated and sys.dont_write_bytecode, "Use python -I -B")
    require(sys.byteorder == "little" and array("I").itemsize == 4 and array("Q").itemsize == 8,
            "Use little-endian 32-bit and 64-bit unsigned arrays")
    for name in PINS:
        source(name)
    # The second checker imports the first. Bind it to the exact local
    # source without changing the module search path or loading a cache.
    require("check_transfer" not in sys.modules, "Unexpected module with the same name")
    spec = spec_from_file_location("check_transfer", source("check_transfer.py"))
    require(spec is not None, "Missing Python loader")
    module = module_from_spec(spec)
    module.__dict__.update(runpy.run_path(str(source("check_transfer.py")), run_name="transfer_library"))
    sys.modules["check_transfer"] = module
    reports = {}
    for name in PINS:
        stream = StringIO()
        with redirect_stdout(stream):
            runpy.run_path(str(source(name)), run_name="__main__")
        reports[name] = stream.getvalue()
        print(name, reports[name].rstrip(), sep="\n", flush=True)
    direct, single, queue, shift = reports.values()
    require(all(block.count(LABELS) == 1 for block in (direct, single, queue)), "Label digest")
    require("independent blocked-start certificate PASS n 4000000 h 586803" in direct, "Mask replay")
    require("67300224107 4253220660014 586803" in queue, "Final counts")
    require("positive rank displacement with horizon 4000000 is 580403" in queue, "Rank count")
    require("1463473, 1151" in queue, "First skip condition")
    require(all("365992208823700000, 300000" in t for t in (single, queue)), "Linear reserve")
    a, = [line.removeprefix("rational direct ") for line in single.splitlines()
          if line.startswith("rational direct ")]
    b, = [line.removeprefix("rational queue ") for line in queue.splitlines()
          if line.startswith("rational queue ")]
    require(a == b, "Rational prefix summaries disagree")
    require("4799 shift identities, 358801 matched cutoffs" in shift, "Loss calculation")
    print("PASS finite checks. The universal skip bound is still a hypothesis.")


if __name__ == "__main__":
    main()
