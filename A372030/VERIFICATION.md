# Reproducing the A372030 checks

Work from this directory, or from the extracted root of the archive. The checks are offline. They do not install packages. The [manifest](MANIFEST.json) gives the size and SHA-256 of every distributed file except itself. Keep the file bytes intact, including line endings.

## Finite calculations

Use standard-library CPython 3.13 with little-endian 32-bit and 64-bit unsigned array words. The calculation was tested on a 64-bit Windows build. Enable assertions. The isolated switch and bytecode switch are required by the driver.

```text
python -I -B -X utf8 verify_computations.py
```

The driver checks the four input programs against a list of source hashes in the script, runs them locally and checks the numerical summaries. Compare its output with [the recorded calculation](evidence/computations.txt). An exception, a changed file hash or a missing final PASS invalidates the run.

1. [Direct scan](verification/check_transfer.py) advances the lowest unused value and tests partners from there. For each row it computes the two integer positive sums and the accumulated skips. A separate 64-bit block check verifies the entire trace. For each free start below the chosen label, a shift by the addend must land on an occupied bit. The unused index-zero word of the vector is zero. Every label is positive. The root is at index one.
2. [Scale and reserve checks](verification/check_single_hypothesis.py) compute the exact rational margins in Sections 13–15 and both finite induction estimates, including the integer input of Section 17. The first bound with the factor 160669 belongs to the proof using the infinite slope. The second with the factor 321339 belongs to the rational formalization.
3. [Priority queue](verification/check_queue.py) independently generates the greedy trace. It revisits free skipped starts in ascending order and discards stale ones. For the rational check it selects each row by an integer comparison and accumulates label and index totals separately. All prefix caps use integer division. Ranks computed after deleting odd labels only through the last simulated row give upper bounds on the corresponding infinite-complement ranks.
4. [Shift check](verification/check_shift.py) restarts the search from one at every row through 1,200. It checks 4,799 shift identities and 358,801 matching cutoffs. The last prefix has 158 inversions. These small checks test the reasoning in Sections 11–12. They do not replace the proofs.

Both large generators cover all 4,000,000 rows, including both endpoints of the reserve interval starting at 300,000. The empty prefix is immediate. They return the same SHA-256 digest of the label vector with padding, `727e5b88f93530a9bbce8b9cdc74d5c8d701278f752fb0321310c2856daedf71`. Labels are checked against the array bounds. Python integers carry sums, products, slack and the selected-label totals, including values exceeding 64 bits. No floating-point rounding is used in the acceptance comparisons.

| Quantity | Exact value |
|---|---:|
| Cumulative skipped starts | 586,803 |
| Positive rank displacement using the finite horizon | 580,403 |
| Largest even-index label | 6,426,779 |
| Positive sum with coefficients 61 and 98 | 67,300,224,107 |
| Positive sum with coefficients 100000 and 160669 | 4,253,220,660,014 |
| Positive sum with coefficients 200000 and 321339 | 1,247,642,799,441 |
| Minimum nonempty cleared slack in the first IntegerBase inequality, at 6 | 11,176,464,036 |
| Minimum cleared slack in the second IntegerBase inequality, at 300,000 | 734,867,430,616,900,000 |

The cleared slack is right side minus left side using the coefficients in [IntegerInputs](proof/IntegerInputs.lean). The two finite checks of this input are computational. The all-length rank bound is unproved.

## Lean

The following command uses an existing matching library without invoking Lake. Supply a root with the compiler in `lean/bin` and a built Mathlib checkout in `m`. The dependency libraries under `m/.lake/packages` must already be built. Use the exact [source plan](lean-files.json) and run twice.

```text
python -I -B -X utf8 verify_lean.py LIBRARY_ROOT
```

- Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The driver checks the toolchain file and the SHA-256 of the dependency manifest. Use a trusted prebuilt library for that commit.
- Each pass creates a fresh output tree and uses that tree and the prebuilt libraries as its search path. Warnings fail the build and both automatic implicit modes are off. The driver checks the hashes of the plan and sources before compiling them.
- [Pass one](evidence/lean-1.json) and [pass two](evidence/lean-2.json) each cover 12 modules and 79 axiom reports. All reported dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`. The [audit](proof/Audit.lean) checks the signed arithmetic of the final target and the exact three-input theorem. It also checks the unconditional inequalities separately.

No axiom represents an unproved input. Each required hypothesis appears in the conditional theorem. The [statement adaptations](SOURCES.md) allow local checking of the dependency modules without importing the original open theorem as a fact. These checks do not establish external acceptance.

## Paper

The [English article](RanksAndInversions.pdf) accompanies its [TeX source](paper/RanksAndInversions.tex). With the indicated packages in TeX Live 2026, create an empty `typeset` directory and run this command twice.

```text
pdflatex -no-shell-escape -halt-on-error -output-directory=typeset paper/RanksAndInversions.tex
```

The written proof of the third premise uses a common finite depth for both sums. The computation covers only the second premise. The first premise still requires a uniform estimate over the true infinite sequence.
