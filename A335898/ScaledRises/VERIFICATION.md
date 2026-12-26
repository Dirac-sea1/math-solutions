# Reproduction guide

Run these commands in a fresh copy of **ScaledRises** with the original bytes and line endings. Tested on Windows x64 with Python 3.13.17. Both drivers work offline with the specified libraries. The archive contains no compiler or Mathlib binaries. Use trusted inputs and a writable local working directory.

## Arithmetic and finite certificates

```text
python -I -B -X utf8 verify_computations.py
```

This [runner](verify_computations.py) checks the digests of eight Python files and the [99 witnesses](verification/late-witnesses.txt). It runs each file in a separate interpreter with assertions enabled. It also compares the regenerated witness list against the distributed file after normalizing CRLF to LF. The Python standard library suffices. The [recorded output](evidence/computations.txt) ends with `PASS all eight finite checks`.

| Calculation | Cross-check or result |
|---|---|
| [Early lifts](verification/serial_lifts.py) and [independent term evaluation](verification/independent_terms.py) | Direct initial eight million terms. Later indices through 128,379,815,331,264 evaluated sparsely. All 312 early rises fail at 32. One late rise works. |
| [Cycle transitions](verification/late_cycle.py) and [a second implementation](verification/check_independent.py) | All 12 lower cases, 36 map identities, 131 paired replays, and 28 further parameter checks. |
| [Candidate search](verification/late_inputs.py) | One integer z for every k = 9, 13, …, 401. The certificate is stored in hexadecimal, one pair per line. |
| [Exact witness checks](verification/late_check.py) and [an independent longer window](verification/check_witnesses.py) | A period search over 3,762 quotient intervals and transition-map powers over 4,059 intervals. Both give the required pair for all 99 inputs. |
| [Integer widths](verification/late_widths.py) | A triangular inverse constructs the widths and a forward sweep checks every inequality over 1,099 inputs and 2,780,971 levels. The maximum of the 19 threshold estimates is 4712. |

The independent evaluations use the mathematical bounds in the article. They verify finite calculations without assuming the proposed witness is correct. The finite computations do not prove the uniform estimates for large exponents.

## Lean equivalences

Use Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and a prebuilt [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Supply the path containing these two installations in place of `LIBRARY_ROOT`.

```text
LIBRARY_ROOT/
  lean/bin/lean.exe
  m/lean-toolchain
  m/lake-manifest.json
  m/.lake/build/lib/lean/
  m/.lake/packages/<dependency>/.lake/build/lib/lean/
```

Required dependencies in the last line are `aesop`, `batteries`, `importGraph`, `LeanSearchClient`, `plausible`, `proofwidgets` and `Qq`. The [driver](verify_lean.py) checks the compiler version, toolchain line, dependency manifest digest, [compilation plan](lean-files.json) and each Lean input. It expects trusted prebuilt libraries and does not authenticate the installed binaries. The manifest SHA-256 is `1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03`.

```text
python -I -B -X utf8 verify_lean.py LIBRARY_ROOT
```

Each execution creates a new build directory. Warnings fail the build and both automatic implicit modes are off. See [first clean build](evidence/lean-1.json) and [second clean build](evidence/lean-2.json). Each compiled five modules and reported the axioms of five declarations. The only dependencies in those reports are `propext`, `Classical.choice` and `Quot.sound`. The [audit](proof/Audit.lean) checks an expanded statement of the joint equivalence, so the right-hand side is visible without local abbreviations.

The formal results concern Section 1. No theorem here proves existence of the required witnesses for arbitrary inputs. The written result for every power of two has finite computational components and has not been formalized. There is no official verification claim for this supplement.

## Typesetting

The [PDF](ScaledRises.pdf) is included. To typeset the article using TeX Live 2026 with the packages listed in [its source](paper/ScaledRises.tex), create an empty `typeset` subdirectory first and run twice.

```text
pdflatex -no-shell-escape -halt-on-error -output-directory=typeset paper/ScaledRises.tex
```

[The inventory](MANIFEST.json) lists the distributed files except the inventory itself. Generated builds and typesetting intermediates are outside the distribution.
