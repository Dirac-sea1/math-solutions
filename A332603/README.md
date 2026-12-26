# Square-free insertions on three letters

[Research note, 15 pages](TernaryInsertions.pdf) · [TeX source](paper/TernaryInsertions.tex) · [Reproduction](VERIFICATION.md) · [Sources and credits](SOURCES.md)

**Partial results on [OEIS A332603](https://oeis.org/A332603).** Begin with 1 on the alphabet 1, 2, 3. Insert one letter as far right as possible while keeping the word free of adjacent copies of a nonempty block. Break ties by choosing the smallest legal letter. Does this run survive forever and converge at every fixed position?

## The remaining question

At every word actually reached, does at least one legal insertion exist **after a nonempty prefix**? This includes appending at the right endpoint. It also tests the final word if the process terminates.

The [Lean equivalence](proof/Audit.lean) proves that this condition is necessary and sufficient for the original conjunction. The condition remains unproved. Even survival on its own is open in this work. The companion [A332604](https://oeis.org/A332604) describes the conjectural limit.

| Result | Evidence | Boundary |
|---|---|---|
| With two stable initial letters, an infinite ternary square-free insertion chain converges. From the exact twentieth word, avoiding prepends suffices. | [General Lean theorem](proof/TwoLetters.lean) and [application](proof/Registered.lean) | The seed result allows arbitrary legal choices after length 20. |
| Under survival, a prepend precludes convergence. | [Lean proof](proof/Necessity.lean), [finite rule](proof/Excursion.lean) and [soundness](proof/ExcursionSound.lean) | The shorter visible window used in Lean suffices for the equivalence. |
| An internal gap with at least two letters on each side, in a word of length at least 22, receives at most 21 insertions across its full family. | [Rank verification](checks/gaps.py), paper §§04–05 | The bound falls to four for gaps with eleven letters on each side. |
| For each reached length $N\ge2$, let $K$ be the largest shortest period among trials rejected before successful moves through $N$, with a floor of one. Then $N<2^{4615K}$. | Paper §§06–10, using the checked gaps and insertion bounds | A necessary condition, independent of insertion depth. |
| The first 1,000 true words and any fixed number of exact final choices can coexist with a loss of all positive cuts if intermediate append ties are relaxed. | Paper §§11–13 and [boundary checks](checks/barrier.py) | A limitation on arguments using truncated history. These examples leave the actual trajectory. |

## Quick replay

In an ordinary writable local extraction on Windows x64, from this directory, run

```powershell
python -I -B -X utf8 verify_computations.py
python -I -B -X utf8 verify_lean.py "LIBRARY_ROOT"
```

Replace `LIBRARY_ROOT` with the local Lean and prebuilt Mathlib root described in [VERIFICATION.md](VERIFICATION.md). The first command needs only Python. It regenerates the 1,000 words and checks ten finite tests. The second creates a new build directory for the seven modules. The archive includes the original [computational receipt](evidence/computations.txt) and both [Lean runs](evidence/lean-1.json) [for comparison](evidence/lean-2.json).

The separate [official proposal](https://github.com/lefttosolve2/open-math-agents/pull/373136) contains the two-input reduction. The mathematical scope of this edition is independent of the server review. No official acceptance, priority or peer review is asserted.

OpenAI Codex using GPT-6.3 Astra produced the mathematics, code and verification with independent Codex checks. The repository owner authorized publication and did not supply the mathematical arguments.
