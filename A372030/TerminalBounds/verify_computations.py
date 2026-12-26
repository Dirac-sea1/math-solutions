"""Reproduce the finite checks for Direct Blockers with CPython.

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
    "check_prefixes.py": "e926e3219ea89ca20b0c6e23f60d512314486b4bdaf52c9f0a7807467865ed7f",
    "check_inverse.py": "6d88d5238d92e16d970c9dab2a175e1b8065151cb15ab3836b572d61fdb2e4ee",
    "check_feedback.py": "6b94becf88ec15e1dff945a1cac7e2af0e7450c1788c0b69a72eb086562e2aa7",
    "check_windows.py": "35a149b923446404192002d030c6127f8b2063397b229c3146c3f692726bec56",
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
    direct, single, queue, shift, prefixes, inverse, feedback, windows = reports.values()
    require(all(block.count(LABELS) == 1 for block in (direct, single, queue, prefixes)), "Label digest")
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
    require("K H W T distinct inverted targets 586803 586803 580403 565410 512273" in prefixes,
            "Skipped-start counts")
    require("K W T targets 586803 580403 565410 512273" in inverse, "Independent enumeration")
    require("first longest 9 (1096519, 682466, 682475)" in inverse, "Longest inversion lag")
    require("active 11 2579660 vacancies 7 487470" in inverse, "Unresolved events")
    require("through 4097 H K T 555 555 540 forced later losses 264" in feedback, "Feedback")
    require("trace 4000000 K 586803 H 586803 B 767 P 95938" in windows, "Window counts")
    require("largest M_b 3" in windows, "Permutation cut count")
    print("PASS finite checks. The all-length rank bound remains open.")


if __name__ == "__main__":
    main()
