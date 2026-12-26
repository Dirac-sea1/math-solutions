"""Compile the pinned Lean files in a new directory and check their axiom reports.

Usage: python -I -B verify_lean.py LIBRARY_ROOT
The library root contains lean/bin and m (the built Mathlib checkout).
This driver never invokes Lake or downloads packages.
"""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from uuid import uuid4

BASE = Path(__file__).resolve().parent
PLAN_SHA = "02447ba1088ca101241e876dc9552f99ba798e8eb5663397bbc49fe9133aad32"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MANIFEST = "1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
FLAGS = ["-j2", "-DwarningAsError=true", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false"]
PACKAGES = ["aesop", "batteries", "importGraph", "LeanSearchClient",
            "plausible", "proofwidgets", "Qq"]


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def stamp():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def digest(b):
    return sha256(b).hexdigest()


def audit(log, required, name):
    require(not re.search(r"(?i)\bsorryAx\b|warning:|error:", log), name + "\n" + log[:800])
    entries = {}
    pattern = r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for key, data in re.findall(pattern, log):
        values = {s.strip() for s in data.split(",") if s.strip()}
        require(values <= ALLOWED and key not in entries, "Unexpected axioms or duplicate: " + key)
        entries[key] = sorted(values)
    tags = [key if name == "Audit.lean" else key.split(".")[-1] for key in entries]
    require(sorted(tags) == sorted(required), f"{name}: expected {required}, received {tags}\n{log[:500]}")
    return entries


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("library", type=Path)
    args = arg.parse_args()
    lib = args.library.resolve(strict=True)
    # Lean splits LEAN_PATH literally. A separator inside one directory
    # could silently introduce a different directory into the search path.
    require(all(os.pathsep not in str(x) for x in (BASE, lib)),
            "Choose extraction and library paths without the search path separator " + repr(os.pathsep))
    lean = lib / "lean/bin" / ("lean.exe" if os.name == "nt" else "lean")
    math = lib / "m"
    require(lean.is_file(), "Missing compiler")
    require(digest((math / "lake-manifest.json").read_bytes()) == MANIFEST, "Dependency manifest drift")
    require((math / "lean-toolchain").read_text(encoding="utf8").strip() == "leanprover/lean4:v4.33.1",
            "Unexpected mathlib compiler")
    raw = (BASE / "lean-files.json").read_bytes()
    require(digest(raw) == PLAN_SHA, "Unexpected source plan")
    plan = json.loads(raw)
    out = BASE / "build"
    require(out.resolve() == out and not out.is_symlink(), "Use a local build folder")
    work = out / ("lean-" + uuid4().hex[:12])
    work.mkdir(parents=True)
    require(work.resolve() == work and not any(work.iterdir()), "Expected a fresh output directory")
    tmp = work / "tmp"
    tmp.mkdir()
    paths = [work, math / ".lake/build/lib/lean"]
    paths.extend(math / ".lake/packages" / k / ".lake/build/lib/lean" for k in PACKAGES)
    require(all(x.is_dir() for x in paths), "Missing prebuilt Mathlib libraries")
    paths = [x.resolve(strict=True) for x in paths]
    require(all(os.pathsep not in str(x) for x in paths),
            "A resolved search directory contains the search path separator " + repr(os.pathsep))
    env = {k: v for k, v in os.environ.items()
           if not k.upper().startswith(("LEAN_", "LAKE_", "MATHLIB_"))}
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    env["LEAN_SYSROOT"] = str(lib / "lean")
    for k in ["TMP", "TEMP", "TMPDIR", "XDG_CACHE_HOME", "LEAN_CACHE_DIR", "MATHLIB_CACHE_DIR"]:
        env[k] = str(tmp)

    def run(args):
        job = subprocess.run([lean, *args], cwd=work, env=env, text=True, encoding="utf8",
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, errors="replace")
        require(job.returncode == 0, job.stdout[-4000:])
        return job.stdout

    version = run(["--version"]).strip()
    require("4.33.1" in version and LEAN in version, "Unexpected Lean version")
    receipt = dict(start=stamp(), compiler=version, manifest=MANIFEST, plan=PLAN_SHA, flags=FLAGS, modules=[])
    print("New build", work.name, flush=True)
    for name, spec in plan.items():
        src = BASE / "proof" / name
        require(src.resolve() == src and src.is_file(), "Expected a regular source " + name)
        b = src.read_bytes()
        require(digest(b) == spec["sha256"], "Source mismatch: " + name)
        require(not re.search(rb"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|sorryAx|run_tac)\b", b),
                "Forbidden proof feature in " + name)
        f = work / name
        f.parent.mkdir(exist_ok=True, parents=True)
        with f.open("xb") as w:
            w.write(b)
        obj = Path(name).with_suffix(".olean")
        log = run([*FLAGS, "-o", obj, name])
        checks = audit(log, spec["reports"], name)
        require((work / obj).is_file() and f.read_bytes() == b, "Build product missing or source changed")
        receipt["modules"].append(dict(name=name, sha256=spec["sha256"], axioms=checks, exit=0))
        print("PASS", name, len(checks), flush=True)
    total = sum(len(v["axioms"]) for v in receipt["modules"])
    receipt.update(end=stamp(), status="PASS", reports=total)
    with (work / "receipt.json").open("x", encoding="utf8", newline="\n") as f:
        json.dump(receipt, f, ensure_ascii=False, indent=2)
        f.write("\n")
    print("PASS", len(plan), "modules,", total, "axiom reports")


if __name__ == "__main__":
    main()
