# Reproduction guide · A335898

Run commands from the A335898 directory in a fresh extraction. Preserve the checked bytes and line endings. Python assertions must be enabled. The published evidence uses Windows x64, Python 3.13.17 and Lean 4.33.1. No GitHub login, live problem service or network request is used by the checks.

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

The import chain starts with [definitions](proof/OMAStatements/S_oeis_a335898.lean) and the [reduction](proof/OMAReductions/R_oeis_a335898_R1.lean). The open conjecture is defined as a proposition. Neither the conjecture nor either of its hypotheses is inserted as a proved fact. [Audit.lean](proof/Audit.lean) queries the dependencies of 48 declarations. Both builds contain 11 modules and give the same audited results.

- [`plus_two_rise`](proof/PlusTwo.lean) gives consecutive values $2^k+1,2^k+2$ for every $k\ge0$.
- [`internal_drop`](proof/Internal.lean) gives consecutive values $3\cdot2^k,3\cdot2^k-1$ for every $k\ge0$.
- [`h1_of_offsets`](proof/OffsetCore.lean) takes the existence of fixed offsets above arbitrarily high powers as a hypothesis. The proof of that hypothesis is in [the paper](A335898.pdf) and [the written argument](proof/DyadicOffsets.md). There is no unconditional Lean proof of H1 in this package.

## Direct checks

Both commands use the Python standard library with assertions enabled.

```text
python -I -B -X utf8 verification/witnesses.py
python -I -B -X utf8 verification/check_offsets.py
```

[The examples](evidence/examples.json) record ten first adjacent pairs and the inversion in the order of the first appearances of 39 and 40. The other check evaluates 8,000,000 terms, verifies transition identities and tests the arithmetic of finite schedules, including a small-scale collision. For the proposed early test at 10 it finds 18 rises and no successful odd lift of the specified form. This is a diagnostic of the proposed method. It does not imply that 21 is absent. In fact the first occurrence of 21 is at index 6,261.

The checks operate on finite intervals. They cannot certify an assertion for arbitrarily large exponents or the uniform first-visit bound.

## Typeset article

The included PDF is readable without a TeX installation. With TeX Live 2026 and the packages specified in [the source](paper/A335898.tex), run the following twice from this directory. The command writes the article into a separate output directory. Create that directory first.

```text
pdflatex -no-shell-escape -halt-on-error -output-directory=typeset paper/A335898.tex
```

The [file inventory](MANIFEST.json) binds the distributed inputs and receipts. The checks are local. No official checker result or solution credit is implied.
