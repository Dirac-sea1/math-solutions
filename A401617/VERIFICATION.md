# Reproduction guide · A401617

Run commands from the A401617 directory in a fresh extraction. Preserve the checked bytes and line endings. Python assertions must be enabled. The published evidence uses Windows x64, Python 3.13.17 and Lean 4.33.1. No GitHub login, live problem service or network request is used by the checks.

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

The 11 modules give 24 matching axiom reports per build. The results [`avoid_five`](proof/FiveFree.lean), [`exact_count` and `from_four`](proof/ExactLevels.lean) establish the count and infinitude for $k\ge4$. The carried digit in [SourceRun](proof/SourceRun.lean) uses the earlier credited proof. [FourAccounting](proof/FourAccounting.lean) handles auxiliary real inequalities, and [FourLengths](proof/FourLengths.lean) handles a simultaneous approximation lemma. No complete Lean theorem for exact threes is claimed.

## Independent finite controls for Part I

```text
python -I -B -X utf8 verification/check_five.py
python -I -B -X utf8 verification/full_tiles.py
```

The [example results](evidence/examples.json) compare a direct digit scan with a layered sieve and separately count every occupied positive-index parent, even those without a hit. Both counts yield 146,237 survivors below $2^{18}$. At this cutoff the second test charges 5,948 parents, of which 3,053 have no hit. At $2^{16}$ the direct enumeration gives 23,162 exact fours.

## Recomputing the certificates for Part II

Use Python 3.13.17 and the C driver bundled with the same Windows Lean distribution. The replay spent about 17 minutes on the publication run. It creates about 146 MB of binary tables, plus compiler outputs. Choose a writable, fresh extraction and a trusted compiler.

```text
python -I -B -X utf8 verification/four/replay.py --compiler LIBRARY_ROOT/lean/bin/leanc.exe
```

[The driver](verification/four/replay.py) creates a new directory under `build` for each run. It regenerates the schedules with two integer constructions, builds [the table search](verification/four/boxes.c) and [the separate checker](verification/four/check_table.c), and compares both return paths for each of the seven bases. The independent checker verifies inequalities directly against the exported table. The fixed-point search need not be trusted as a proof by itself.

| Base | Root cost in units of $10^{-5}$ | Inequalities per path |
|---|---:|---:|
| 3 | 0 | 648,000 |
| 5 | 0 | 2,280,000 |
| 6 | 464 | 2,916,000 |
| 7 | 857 | 4,778,592 |
| 9 | 0 | 7,128,000 |
| 10 | 484 | 8,760,000 |
| 11 | 274 | 10,560,000 |

The two paths per row give 74,141,184 inequality checks. Every root bound is at most 2,000. Compare the generated `receipt.json` against [four.json](evidence/four.json), in particular its cases, two schedule hashes per base, table hashes and checker results. Timestamps will differ. The large generated tables are excluded. They were reproduced from source and matched an earlier independent run byte for byte.

The same driver checks [powers of two](verification/four/powers.py) and [the remaining ranges](verification/four/tail.py) by exact integer and rational arithmetic. The digit geometry, assignment of charges and passage from infinitely many lengths to exact threes are written arguments in [Part II](FOUR.md).

## Typeset article

The included PDF is readable without a TeX installation. With TeX Live 2026 and the packages specified in [the source](paper/A401617.tex), run the following twice from this directory. The command writes the article into a separate output directory. Create that directory first.

```text
pdflatex -no-shell-escape -halt-on-error -output-directory=typeset paper/A401617.tex
```

The [file inventory](MANIFEST.json) binds the distributed inputs and receipts. The checks are local. No official checker result or solution credit is implied.
