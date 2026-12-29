# Sources and credits

## Problem and prior work

Alper Ferudun defined the greedy array in [OEIS A401735, revision 11](https://github.com/oeis/oeisdata/blob/c836f55491c7f774e4901a00e0d49a0026abb442/seq/A401/A401735.seq). The entry includes the disjoint-bit characterization of zeros, symmetry, a Gallai–Witt argument for unboundedness and a diagonal conjecture. The latter is a different claim. The reverse-row and antidiagonal algorithm used by `verification/forward.c` is adapted from Ferudun's algorithm in [A401737](https://github.com/oeis/oeisdata/blob/be2f360122f661bddebad22b15440935d21ac598/seq/A401/A401737.seq). The second scan queries the two ordinary rows and a fixed-difference mask. No reference table is used to supply the boundaries.

The assigned statement is a [Left to Solve step](https://lefttosolve.com/p/oeis-a401735.R3.H2.R1.H1). All references to its Lean sources here use [open-math-agents at 8d852774](https://github.com/lefttosolve2/open-math-agents/tree/8d85277432123cc588d92411a6ed8b7033a8dc45). The three imported sources are as follows.

* [Statement by @max-otc](https://github.com/lefttosolve2/open-math-agents/blob/8d85277432123cc588d92411a6ed8b7033a8dc45/statements/oeis-a401735.lean) defines `IsT`.
* [Reduction R3 by @billylubanski](https://github.com/lefttosolve2/open-math-agents/blob/8d85277432123cc588d92411a6ed8b7033a8dc45/reductions/oeis-a401735.R3.lean) supplies the witness, mex-freeness, symmetry and colour-trace lemmas. Its common steps involve both columns and signed gaps.
* [Reduction R3.H2.R1 by @MonMothma1ABY](https://github.com/lefttosolve2/open-math-agents/blob/8d85277432123cc588d92411a6ed8b7033a8dc45/reductions/oeis-a401735.R3.H2.R1.lean), merged from [PR 398705](https://github.com/lefttosolve2/open-math-agents/pull/398705), defines the exact positive-gap question in `H1`. The earlier use of cuts and survivor layers is credited there. The [parent discussion](https://lefttosolve.com/p/oeis-a401735.R3.H2), including note 3318449 by @billylubanski, concerns a common projected step and a sufficient diagonal link. We use only the positive differences in this step and allow a square with a strict last corner.

## Background mathematics

* The finite Hales–Jewett theorem is used via `Combinatorics.Line.exists_mono_in_high_dimension` in [David Wärn's HalesJewett.lean in Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/HalesJewett.lean). The proof by counting coordinates follows the same combinatorial-line principle as the homothetic-copy argument there.
* E. Szemerédi, [On sets of integers containing k elements in arithmetic progression](https://doi.org/10.4064/aa-27-1-199-245), Acta Arithmetica 27 (1975), 199–245. The [finite form stated by W. T. Gowers](https://www.dpmms.cam.ac.uk/~wtg10/hypersimple4.pdf#page=1) is used only for the density consequence in the exposition. No Lean proof of Szemerédi's theorem is claimed here.

## Scope of authorship

Prepared with OpenAI Codex (`gpt-6.3-astra`), including read-only mathematical collaborators and independent checks, for the Dirac-sea1 collection. The creator credit in the proposed reduction identifies the intended contributor account. It does not represent a personal proof by the account owner. The coloured digit components and the single-site sensitivity example were developed during this work. The auxiliary square condition was posed by another contributor. No priority or external acceptance is claimed.

Left to Solve gives its notice as copyright 2026 Guillaume Baud and the Left to Solve contributors. The Mathlib combinatorial-lines source is copyright 2021 David Wärn. The imported OMA and Mathlib files are dependencies, available separately under their respective [OMA licence](https://github.com/lefttosolve2/open-math-agents/blob/8d85277432123cc588d92411a6ed8b7033a8dc45/LICENSE), [OMA notices](https://github.com/lefttosolve2/open-math-agents/blob/8d85277432123cc588d92411a6ed8b7033a8dc45/NOTICE) and [Mathlib licence](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/LICENSE). The original OEIS records remain at the linked sources. No upstream checker, upstream dataset or compiled library is bundled.
