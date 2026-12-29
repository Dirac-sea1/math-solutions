"""Strict verification of the geometric subcase only. Requires a fresh output directory."""
from pathlib import Path
from hashlib import sha256, sha1
from datetime import datetime, timezone
import argparse
import json
import os
import re
import subprocess

PIN = "a3dd926d60804c1b3d2a1ff02c5c17ff121277ac"
BLOB = "b23e6c152b78ddab5796bcba8b6c52dd0d525036"
SOURCE = "e1cf6e065fd0dc2a31d271c18e37b4e2947a670d684e326b49e19f886c38e75f"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
PACKAGES = {
    "plausible": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
    "LeanSearchClient": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
    "importGraph": "16f02aa7642864af59f1ff0e384a015994db9118",
    "proofwidgets": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
    "aesop": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
    "Qq": "92c15be17b7caf78c2ad767ec40f89052d908d81",
    "batteries": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
    "Cli": "6130a47896ce867c6a4a55373441e59e565bad0f"
}
FINGERPRINTS = {
    "Mathlib.lean": "e5c0e22680d50c6bd8826b0b6bbb57e300473551",
    "lake-manifest.json": "1a4cd1dbe61cb8ca3779d972a6ffcd415ce50c52",
    "lakefile.lean": "2afc2a7a30308ade4ea00e21966faa37232dd4dc"
}
FILES = ("Periods.lean", "Refinement.lean")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
STRICT = ["-j2", "-DwarningAsError=true", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]


def require(value, label):
    if not value:
        raise ValueError(label)


def timestamp():
    return datetime.now(timezone.utc).isoformat()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--statement", required=True, type=Path)
    ap.add_argument("--toolchain", required=True, type=Path, help="read-only lean-4.33.1 with lean/ and m/")
    ap.add_argument("--out", required=True, type=Path, help="new isolated run directory")
    args = ap.parse_args()
    src = Path(__file__).resolve().parents[1] / "proof"
    w = args.toolchain.resolve(strict=True)
    math = w / "m"
    lean = w / "lean" / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    out = args.out.resolve()
    require(not out.exists() and not out.is_relative_to(w), "use a fresh output directory outside toolchain")
    original_bytes = args.statement.read_bytes()
    require(sha256(original_bytes).hexdigest() == SOURCE, "incorrect upstream statement bytes")
    original = original_bytes.decode("utf-8")
    prefix, rest = original.split("theorem main : ")
    target, tail = rest.split(" := by\n  sorry\n")
    require(tail.strip() == "end OMA.S_mse_100293_c2", "unexpected statement suffix")
    marker = "namespace OMA.S_mse_100293_c2"
    defs = prefix[prefix.index(marker):]
    raw = {file: (src / file).read_bytes() for file in FILES}
    sources = [data.decode("utf-8") for data in raw.values()]
    require(defs + "end OMA.S_mse_100293_c2" in sources[0], "definitions differ from pin")
    require([re.findall(r"^import (.*)$", t, re.M) for t in sources] == [["Mathlib"], ["Periods"]],
            "unexpected imports")
    require(target.strip() == sources[1].split("def Corrected : Prop :=")[1].split("\ndef Aperiodic")[0].strip(),
            "changed source proposition")
    for txt in sources:
        require(not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|extern|opaque)\b", txt),
                "unexpected declaration or proof escape")
    names = []
    for txt in sources:
        ns = None
        for line in txt.splitlines():
            if line.startswith("namespace "):
                ns = line.split()[1]
            match = re.match(r"^(?:noncomputable )?(?:theorem|def|abbrev) (\w+)", line)
            if match:
                names.append(ns + "." + match.group(1))
    require(len(set(names)) == len(names), "duplicate declaration")
    require({"PolyominoPeriods." + s for s in (
        "one_period_case", "all_multiples", "arbitrarily_large", "period_descends",
        "period_iff_larger_periodic", "corrected_iff")} <= set(names), "missing result")
    audit = f"""import Refinement
open OMA.S_mse_100293_c2
open PolyominoPeriods

example : Corrected = ({target}) := rfl

example : ({target}) ↔ ∀ P : Tile, Aperiodic P →
    ∃ Q : Tile, Aperiodic Q ∧ P.card < Q.card ∧ TilesBy P ↑Q := corrected_iff

example : ∀ P : Finset (ℤ × ℤ), IsPolyomino P → HasPeriod P →
    ∃ Q : Finset (ℤ × ℤ), IsPolyomino Q ∧ P.card < Q.card ∧ TilesBy P ↑Q ∧
      TilesBy Q Set.univ := one_period_case

"""
    audit += "".join(f"#print axioms {name}\n" for name in names)
    for file, expected in FINGERPRINTS.items():
        data = (math / file).read_bytes()
        blob = sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        require(blob == expected, f"Mathlib pin mismatch at {file}")
    packages = json.loads((math / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    require({p["name"]: p["rev"] for p in packages} == PACKAGES, "wrong dependency pins")
    libs = [math / ".lake" / "build" / "lib" / "lean"]
    for name in sorted(PACKAGES):
        lib = math / ".lake" / "packages" / name / ".lake" / "build" / "lib" / "lean"
        if lib.is_dir():
            libs.append(lib)
    require(all(os.pathsep not in str(p) and (p == out or p.is_dir()) for p in [out, *libs]),
            "bad LEAN_PATH")
    out.mkdir(parents=True, exist_ok=False)
    env = {k:v for k,v in os.environ.items() if not k.upper().startswith(("LEAN_", "LAKE_"))}
    for k in ("TEMP", "TMP", "TMPDIR", "XDG_CACHE_HOME"):
        env[k] = str(out)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [out, *libs]))
    record = dict(started=timestamp(), pin=PIN, statement=BLOB, source=SOURCE,
                  formal_conjectures=FC, mathlib=MATHLIB, dependencies=PACKAGES, runs=[])

    def execute(label, argv):
        stamp = timestamp()
        result = subprocess.run([str(lean), *argv], cwd=out, env=env, timeout=240,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = result.stdout.decode("utf-8", errors="replace")
        (out / (label + ".log")).write_bytes(result.stdout)
        record["runs"].append(dict(label=label, start=stamp, end=timestamp(), args=argv,
                                   exit=result.returncode, log_sha256=sha256(result.stdout).hexdigest()))
        if result.returncode:
            print(output)
            raise SystemExit(result.returncode)
        return output

    record["version"] = execute("version", ["--version"]).strip()
    require("version 4.33.1," in record["version"], "incorrect Lean version")
    record["files"] = {}
    for file, data in raw.items():
        dest = out / file
        dest.write_bytes(data)
        record["files"][file] = sha256(data).hexdigest()
        execute(dest.stem, [*STRICT, "-o", dest.stem + ".olean", file])
    (out / "Audit.lean").write_bytes(audit.encode())
    output = execute("Audit", [*STRICT, "Audit.lean"])
    found = {}
    for line in output.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", line.strip())
        if not match:
            raise ValueError("unparsed axiom output: " + repr(line))
        name = match.group(1)
        require(name not in found, f"duplicate audit for {name}")
        axioms = {x.strip() for x in (match.group(2) or "").split(",") if x.strip()}
        require(axioms <= ALLOWED, f"unexpected axioms for {name}")
        found[name] = sorted(axioms)
    require(set(names) == set(found), "incomplete axiom report")
    record.update(axioms=found, declaration_count=len(found), completed=timestamp(),
                  scope="One-period subcase and equivalence to the aperiodic residual. Root open.")
    (out / "report.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    print("PASS", record["scope"], len(found), "declarations checked.", record["completed"])


if __name__ == "__main__":
    main()
