# Reproduce the marker results

This distribution is a self-contained source supplement to the original A332603 edition. The two drivers are independent. Start in the folder containing this file. No API account, network connection, additional project checkout or generated cache is required once the prerequisites are present.

## Finite certificates

Use a trusted standard Python installation. The reference run used Windows x64, CPython 3.13.17, no third-party packages, isolated mode, bytecode disabled, assertions enabled. Do not use optimization.

```powershell
python -I -B -X utf8 verify_computations.py
```

[The driver](verify_computations.py) checks 25 input digests, then invokes [regeneration](checks/regenerate.py) in memory and compares its 1,000 words with the OEIS source digest `6de30f2439a64b8941321e938a2fddbd4867e50c850ee8d6ad0c6cb0905469b5`. The output is supplied through standard input. There is no download and no expansion of the real sequence beyond the published table. Each of twelve checks must match its reference text exactly after newline normalization. [Reproduction record](evidence/computations.txt).

| Question | Checks | Expected result |
|---|---|---|
| Trial at 179 | [anchor](checks/anchor.py), [equalities](checks/equalities.py) | 84 internal trials, one success. Of 11,700 short cases, 20 compatible pairs force an old square. The second method uses equality classes of forced letters. |
| Restricted positions | [deep](checks/deep.py), [planes](checks/planes.py) | Two window closures, 31 and 30 states. Of 13,140 cases, 120 are compatible and split into 107, 6 and 7 exclusions. The bit-plane method also tests the absence of a return after a strict move in the length-11 graph. |
| Original gaps | [origins](checks/origins.py), [origins_blocks](checks/origins_blocks.py), [origins_tail](checks/origins_tail.py), [physical](checks/physical.py) | The middle two use the same gap languages as the first. The fourth reconstructs them by a work list and uses a separate letter-labelled graph. See [the seven alignment bounds](results/physical.txt). The whole-block check deliberately allows a weaker bound of five in place of zero in the last backward comparison. |
| Descent after Q | [renewal](checks/renewal.py), [separation](checks/separation.py) | 11 states, 16 arcs, eight simultaneous lower bounds and a necessary old length of at least 9,269 under the no-intervening-cut assumption of Section 08. |
| Static obstruction | [blocks](checks/blocks.py), [witnesses](checks/witnesses.py) | 19 blocks, 274 allowed adjacent pairs and 9,316 boundary comparisons. The second check constructs a 14,483,456-letter prefix of the **example**, verifying all 16 long repetitions. [Witness periods](results/witnesses.txt) need not be minimal. |

The long-copy, separation and static results use the written arguments in Sections 05–11 of the [article](Marker179.pdf). The programs verify finite ingredients. The construction is unrelated to the length reached by any simulation of the genuine run.

## Formal replay

Use a trusted matching prebuilt library with this layout.

```text
LIBRARY_ROOT/
  lean/bin/lean.exe
  m/lean-toolchain
  m/lake-manifest.json
  m/.lake/build/lib/lean/
  m/.lake/packages/
```

The reference profile uses Lean 4.33.1, Windows x64, release commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` as pinned by formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The Mathlib manifest SHA-256 is `1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03`. The manifest identifies a configuration. It cannot authenticate external binaries. Set `LIBRARY_ROOT` in your session to the directory above. Use a writable extraction and avoid symlinks or the operating system's path-list separator inside the library and output paths.

```powershell
python -I -B -X utf8 verify_lean.py "$env:LIBRARY_ROOT"
```

The [driver](verify_lean.py) checks the [ordered source plan](lean-files.json), version, manifest and SHA-256 of every module. Each invocation builds in a new local directory under `build/`. It disables implicit parameters and relaxed implicit parameters and treats warnings as errors. It rejects placeholder proofs and any reported axiom outside `propext`, `Quot.sound` and `Classical.choice`. The two reference runs produced 18 modules and 109 distinct axiom reports each, with the same module outputs. [First receipt](evidence/lean-1.json) · [second receipt](evidence/lean-2.json).

[MarkerAudit](proof/MarkerAudit.lean) compares the two original runs and H1. [Audit](proof/Audit.lean) checks the exact conjunction, positive-cut equivalence and the hypothesis with the specified positions. A conditional implication does not prove its input. This local research package is separate from any official PR and its checker status.

## Article and integrity

The PDF is included. To rebuild with TeX Live 2026 and the packages listed in [the source](paper/Marker179.tex), run twice from the extracted folder with an empty output directory.

```powershell
New-Item -ItemType Directory -Path typeset
pdflatex -no-shell-escape -halt-on-error -output-directory=typeset paper/Marker179.tex
pdflatex -no-shell-escape -halt-on-error -output-directory=typeset paper/Marker179.tex
```

[MANIFEST.json](MANIFEST.json) records the byte length and SHA-256 of every distributed member except itself. It does not cover newly generated outputs. Hash checks detect mismatches relative to the chosen distribution. Obtain the drivers, article and declarations from a trusted copy of the same edition.
