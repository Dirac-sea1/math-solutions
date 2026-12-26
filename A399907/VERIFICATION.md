# Reproducing the moving-window result

Use a fresh writable extraction without symlinks or pre-existing build files. All checks use existing local libraries. No installation or network call is required. Preserve line endings. [MANIFEST.json](MANIFEST.json) lists the size and SHA-256 of every distributed file except the manifest itself.

## Finite comparisons

Run from the directory containing this file. The tested configuration is 64-bit Windows and CPython 3.13.17 with standard-library modules and a 32-bit unsigned array type. Allow several hundred megabytes for the common-height checks. The driver requires isolated mode, bytecode generation disabled and assertions enabled.

```text
python -I -B -X utf8 verify_computations.py
```

The [driver](verify_computations.py) checks the input hashes, runs the six programs as separate processes and compares each output with the recorded data. [Expected report](evidence/computations.txt). Any unexpected exit, changed input, different result or missing PASS invalidates the run.

| Program | Checked range and scope |
|---|---|
| [Seed](checks/check_base.py) | Row-wise least unused labels and site-wise first eligible rows agree through total 2,206,050 for rows 0–40. [Results](results/check_base.json) include 25,194 packing inequalities, 4,681 profile entries and the 11 endpoint entries. |
| [Certificate](checks/check_certificate.py) | Reconstruct the compact list expressions using the independent site traversal. Match the data bytes of all 80,821 labels in 2,545 blocks, including the single leading label in row 40. [Ceilings](results/check_certificate.json) decrease, so all earlier tails lie above subsequent queries. |
| [Two selectors](checks/check_linear.py) | Both traversal orders, candidate enumeration and jumping over forbidden intervals through row 60. [21 entrance tests](results/check_linear.json) with full integer parameters. |
| [Linked list](checks/check_moving.py) | A third traversal and a selector using bit masks through row 151, at a common height of 205,000,000. [112 tests](results/check_moving.txt) cover the chosen count and all the following recovery steps. |
| [Synthetic states](checks/stress_moving.py) | At those 112 counts, [46,545 admissible endpoint sets](results/stress_moving.txt) include 46,433 with positive excess. They test the recovery argument under earlier-row constraints. Reachability from a genuine prefix is not established. |
| [One altered choice](checks/check_deviation.py) | Keep rows 0–52 unchanged. Replace one legal minimum in row 53 by a larger available label. Two traversals check [the resulting history](results/check_deviation.json) through total 5,781,700. The altered row is excluded by the actual rule. |

## Lean replay

Use a trusted, prebuilt library root containing the compiler in `lean/bin`, the matching Mathlib in `m` and the built dependencies in `m/.lake/packages`. The [replay driver](verify_lean.py) uses this layout directly. A run creates its own empty output directory under `build`. Run twice for independent clean compilations.

```text
python -I -B -X utf8 verify_lean.py LIBRARY_ROOT
```

Choose paths without the operating system search-path separator. On Windows this means no semicolon anywhere in the full directory path. The driver checks both roots and the resolved library paths. Spaces are supported.

- Lean 4.33.1, revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The script checks the compiler version, toolchain file and dependency manifest. These checks assume a trusted copy of the compiled libraries.
- The [source plan](lean-files.json) pins all six modules. Warnings fail the build and both automatic implicit modes are disabled. The seed uses `decide +kernel` and proves correctness of the scan. The computation theorem `BarrySeed.checked` depends only on `propext`.
- [Run 1](evidence/lean-1.json) and [run 2](evidence/lean-2.json) have 69 matching transitive reports, differing only in timestamps. Every dependency list is contained in `propext`, `Classical.choice` and `Quot.sound`. The [result](proof/Result.lean) derives the two original conjuncts with one open premise. The [audit](proof/Audit.lean) also tests the exact avoidance statement.
- The [parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/372278/files) and the finite proof are distinct files. The local original checker accepted the parent. The child was tested with that parent staged in a separate checkout. This package replays the mathematics directly with Lean and does not issue a server verdict.

## Typesetting

The [source](paper/MovingWindows.tex) uses pdfLaTeX, the New TX fonts, Inconsolata and standard LaTeX packages. To preserve the distributed PDF, work in a separate copy of this directory. Run twice there with a TeX installation providing those packages.

```text
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper/MovingWindows.tex
```

The supplied [PDF](MovingWindows.pdf) has nine pages. Font and TeX package revisions may change local PDF bytes.
