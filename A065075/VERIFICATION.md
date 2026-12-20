# Reproduction guide · A065075

Run commands from the A065075 directory in a fresh extraction. Preserve the checked bytes and line endings. Python assertions must be enabled. The published evidence uses Windows x64, Python 3.13.17 and Lean 4.33.1. No GitHub login, live problem service or network request is used by the checks.

## Lean

Use a trusted, installed Lean release at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and a prebuilt [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Replace `LIBRARY_ROOT` in the commands with the path to the parent of the two directories below. Both can be read-only.

```text
LIBRARY_ROOT/
  lean/bin/lean.exe
  m/lake-manifest.json
  m/lean-toolchain
  m/.lake/build/lib/lean/
  m/.lake/packages/<dependency>/.lake/build/lib/lean/
```

The dependency paths used by [the driver](verify_lean.py) are `aesop`, `batteries`, `importGraph`, `LeanSearchClient`, `plausible`, `proofwidgets` and `Qq`. The pinned Mathlib manifest has SHA-256 `1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03`. External tools and libraries are omitted.

```text
python -I -B -X utf8 verify_lean.py LIBRARY_ROOT
```

Each invocation checks [source hashes and expected declarations](lean-files.json), creates a new directory under `build`, compiles in dependency order and writes `receipt.json` there. Warnings are errors. Both automatic implicit options are disabled. The [published receipt](evidence/lean.json) records two builds in separate empty directories and their common axiom reports. Only subsets of `propext`, `Classical.choice` and `Quot.sound` are allowed. Report counts can include repeated checks on the same statement.

## What the formal checks cover

[ExitCriterion](proof/ExitCriterion.lean) links a common exit score to an interval in a residue class. [ReachableRanks](proof/ReachableRanks.lean) supplies actual common trajectories. [UniformGaps](proof/UniformGaps.lean) gives the strict two-sided bound. [PhaseCounts](proof/PhaseCounts.lean), [PairCriterion](proof/PairCriterion.lean) and [ProjectedPair](proof/ProjectedPair.lean) prove sufficient conditions. The four files ending in `Type.lean` independently check selected types and dependencies.

The 13 modules include one definition module, eight proof modules and four type checks. Both passes gave 47 matching axiom reports. The asymptotic density theorem and the universal quantifiers in the infinite-family transfer have written proofs. The Lean files do not establish those results in full.

## Numerical certificates

The complete replay uses Python 3.13.17, NumPy 2.5.4 and the `leanc` driver supplied with the indicated Lean release. Reserve several GB of free RAM for the exit-map arrays and the compiler. The two exhaustive suffix scans can take considerable time. Use a trusted compiler and an unmodified copy of the inputs.

```text
python -I -B -X utf8 verification/check_exits.py --small
python -I -B -X utf8 verification/check_matched_paths.py
python -I -B -X utf8 verify_numbers.py LIBRARY_ROOT
```

The first command tests small maps. The second assumes the supplied table. Only the third runs the full rebuild and independent reflected-coordinate calculation. See the [driver](verify_numbers.py) and the [published numerical receipt](evidence/numerical.json).

| Calculation | Required observation |
|---|---|
| C17 forward composition and reflected NumPy exit maps | 32 rows of [exits.csv](verification/exits.csv) covering 21,337,888 eligible starts |
| Progressions plus the short initial orbit | 666,708 eligible values through 1,000,062 |
| Additional local paths from genuine boundaries | 666,734 through 1,000,101 |
| [Forward suffix scan](verification/shared_clock.c) | 31 targets, 6,188,294,346 state visits and exact agreement with [shared_clock.csv](verification/shared_clock.csv) |
| [Complement scan](verification/reverse_clock.c) | 4,597,200 nodes, 3,922,499,117 visits, maximum local witness index 739,198 |

The C exit-map invocation is fixed to `6 22 32`. Each cached exit is below 1,000,230, within the 20 bits reserved for it. The suffix tests use at most nine decimal places. A solved class at depth $r$ represents $10^{9-r}$ nine-place words. Each specified target at coefficient $g$ must cover $6(g+1)10^9$ weighted inputs in the complement scan. The two programs choose different trial orders and horizons. Their latest reported witness index is a local bound only.

The remaining Python tests inspect arithmetic identities, constants, sample trajectories and limiting obstructions. They do not establish the analytic estimates by extrapolation. In particular the transfer script distinguishes literal local trajectories from artificial monotone paths used to test simultaneous congruences. The separation script checks finite examples of a statement proved in Section 7 of [PartitionLift](proof/PartitionLift.md).

## Typeset article

The included PDF is readable without a TeX installation. With TeX Live 2026 and the packages specified in [the source](paper/A065075.tex), run the following twice from this directory. The command writes the article into a separate output directory. Create that directory first.

```text
pdflatex -no-shell-escape -halt-on-error -output-directory=typeset paper/A065075.tex
```

The [file inventory](MANIFEST.json) binds the distributed inputs and receipts. The checks are local. No official checker result or solution credit is implied.
