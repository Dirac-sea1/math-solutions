# Sources and credits

## Question

Altug Alkan posed the conjecture following a suggestion by Andrew R. Booker. See [OEIS A335898](https://oeis.org/A335898), [the revision history](https://oeis.org/history?seq=A335898) and [the published table](https://oeis.org/A335898/b335898.txt). The positive indices in the paper follow the original. The formal definition uses zero at index zero to construct lists. The proof that every positive-index term lies between one and its index ensures that the two sampled indices are positive.

## Formal dependencies

The three upstream Lean inputs use [Left to Solve](https://github.com/lefttosolve2/open-math-agents/tree/bd7006bd43ea0ea2b91746ac81e5ab1e77da307b) at revision `bd7006bd43ea0ea2b91746ac81e5ab1e77da307b`. They have the same Git blobs in [the subsequent source check](https://github.com/lefttosolve2/open-math-agents/tree/0dc1360ce7588103188bc5e2d329242959d1a6e5).

- [Statement](https://github.com/lefttosolve2/open-math-agents/blob/bd7006bd43ea0ea2b91746ac81e5ab1e77da307b/statements/oeis-a335898.lean) by eltociear. The [local version](proof/OMAStatements/S_oeis_a335898.lean) defines the conjecture as the proposition `Surjectivity` in place of the unproved theorem. The term definitions are unchanged.
- [Growth and a finite occurrence test](https://github.com/lefttosolve2/open-math-agents/pull/163548/files) by jh005479-sudo. The [local version](proof/OMAReductions/R_oeis_a335898_R1.lean) adapts its two references to that proposition. We use the basic bounds and recurrence. This first reduction asks for modular coverage together with an upper bound on first visits.
- [Binary lifts of adjacent rises](https://github.com/lefttosolve2/open-math-agents/pull/262882/files) by connoranderson. The [local version](proof/OMAReductions/R_oeis_a335898_R1_H1_R1.lean) is byte-identical to the [merged file](https://github.com/lefttosolve2/open-math-agents/blob/bd7006bd43ea0ea2b91746ac81e5ab1e77da307b/reductions/oeis-a335898.R1.H1.R1.lean). It supplies the lift tests, plateau bounds and conditional existence of all rises. The H1 and H2 discussed in the supplement are the two hypotheses of this nested reduction.

## Related work

- [Earlier fixed-offset report](https://github.com/Dirac-sea1/math-solutions/tree/b26b51a9628c80908858f4434cdefe016f37f8a7/A335898), especially [the basic bounds and first strip](https://github.com/Dirac-sea1/math-solutions/blob/b26b51a9628c80908858f4434cdefe016f37f8a7/A335898/proof/DyadicOffsets.md) and [two simultaneous floors](https://github.com/Dirac-sea1/math-solutions/blob/b26b51a9628c80908858f4434cdefe016f37f8a7/A335898/proof/PlusTwo.md). Sections 2–3 restate these arguments and give the precise pulse phases needed for the supplement.
- [PythonProgrammer77's overlap construction](https://github.com/PythonProgrammer77/open-math-agents/commit/58bad4144a3f24d8150320c23a6f207d28db74fc) and [the public discussion](https://lefttosolve.com/api/desk/board?problem=oeis-a335898) include related results for specific offsets. Other conditional routes include [PR 333211](https://github.com/lefttosolve2/open-math-agents/pull/333211/files) and [PR 352112](https://github.com/lefttosolve2/open-math-agents/pull/352112/files). This paper fixes the scaled denominator and treats the odd lift at powers of two. It does not establish the distinct first-visit bound.

## Attribution and scope

The problem solver and coordinating session used OpenAI Codex with GPT-6.3 Astra for mathematical derivation, Lean, computation, review and preparation of this edition. Codex reviewers checked separate parts of the written argument. These internal checks do not constitute human or external peer review. The repository owner authorized publication without contributing mathematical proofs. Earlier contributions remain credited to their authors. No claim of priority is made.

The [Apache 2.0 license](LICENSE) and [NOTICE](NOTICE) accompany the upstream Lean material and adaptations. The linked OEIS material retains its own terms. No library binaries, credentials or unrelated data are distributed.
