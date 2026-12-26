# Sources, adaptations and credits

## Original problem and the formal target

- Rémy Sigrist, [OEIS A372030](https://oeis.org/A372030), [entry history](https://oeis.org/history?seq=A372030), [term table](https://oeis.org/A372030/b372030.txt). The sequence has offset one. Even and odd always refer to indices.
- Sudharsan Rajendiran, [original Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/69fbf5f7bcbfa3234d072db41f925f2c2b8444b6/statements/oeis-a372030.lean) in [Left to Solve](https://lefttosolve.com/p/oeis-a372030).
- a458312, [first reduction on the R2 route](https://github.com/lefttosolve2/open-math-agents/pull/351455/files) and [positive-error reduction](https://github.com/lefttosolve2/open-math-agents/pull/351664/files). The target is [H3 of R2.H2.R1](https://lefttosolve.com/p/oeis-a372030.R2.H2.R1.H3). Earlier proofs on this route cover [R2.H1](https://github.com/lefttosolve2/open-math-agents/blob/69fbf5f7bcbfa3234d072db41f925f2c2b8444b6/proofs/oeis-a372030.R2.H1.lean), [R2.H2.R1.H1](https://github.com/lefttosolve2/open-math-agents/blob/69fbf5f7bcbfa3234d072db41f925f2c2b8444b6/proofs/oeis-a372030.R2.H2.R1.H1.lean) and [R2.H2.R1.H2](https://github.com/lefttosolve2/open-math-agents/blob/69fbf5f7bcbfa3234d072db41f925f2c2b8444b6/proofs/oeis-a372030.R2.H2.R1.H2.lean). These earlier proofs are not evidence that H3 is proved.

## Comparison with earlier arguments

- [Root discussion](https://lefttosolve.com/api/desk/board?problem=oeis-a372030). See sn31122, note 989328, for testing a rejected shifted candidate under a permanent omission. The unconditional argument applies this idea with the actual addend. See vavo, notes 2622008, 2622472, 2622609 and 2622875, for the strict-record condition, slope and first-crossing method. Cameron-Lyons, notes 2923958–2923960 and 2924007, uses a bound on individual record skips. The present quantitative condition uses a cumulative cost.
- [Discussion of R2.H2](https://lefttosolve.com/api/desk/board?problem=oeis-a372030.R2.H2). Notes 3075143 and 3075307 by a458312 motivate comparing ranks and clipped errors. The paper deletes all odd labels, keeps both descendant paths with their own scales, and bounds the large ranks using the budget of the smaller ones.
- GTXFerrari, [proposed rank and discrepancy reduction](https://github.com/lefttosolve2/open-math-agents/pull/371063/files), [version e4443250](https://github.com/lefttosolve2/open-math-agents/blob/e4443250bf0aeff31f48390fb5c3989ee84d389f/reductions/oeis-a372030.R2.H2.R1.H3.R1.lean), 26 December 2026, crediting a458312. Its first condition is $6272H(n)\le n(n+976)$ for every $n>1150$. The other controls a finite odd-label discrepancy. The paper derives H3 from the first condition and separately computed initial cases. The modular formalization has its own three premises. It imports no part of that PR.

## Local Lean distribution

The [pinned upstream tree](https://github.com/lefttosolve2/open-math-agents/tree/69fbf5f7bcbfa3234d072db41f925f2c2b8444b6) provides the three dependency files below. The sequence definitions and the target on positive indices are preserved. File digests in the [build plan](lean-files.json) refer to the packaged bytes.

| Local file | Upstream Git blob | Treatment |
|---|---|---|
| [Statement](proof/OMAStatements/S_oeis_a372030.lean) | 8c22ed6ae072206493faa66d6524a4ea659c166f | Replace the open theorem by the explicit proposition PositivePermutation. Correct the comment on the unused zero index. |
| [R2](proof/OMAReductions/R_oeis_a372030_R2.lean) | 9ea32367b57ad4e98ff0b0b6be1ce3f5a2e8a458 | Refer to PositivePermutation in place of the original theorem type. |
| [R2.H2.R1](proof/OMAReductions/R_oeis_a372030_R2_H2_R1.lean) | 9deeebe368524a35a53ca6b5550206686804e9e1 | Unchanged. |

The [type checks](proof/Audit.lean) expand H3 with signed subtraction, check the exact result of the three-input implication and confirm that the original function evaluates to 1 at index zero. The computation uses an unused padding word of zero at that index. No positive-index term depends on this padding.

The [Apache 2.0 license](LICENSE) and [NOTICE](NOTICE) accompany the upstream sources and adaptations. Earlier sources retain their own credits and terms. New mathematical arguments, implementation, internal review and editing by OpenAI Codex with GPT-6.3 Astra. The repository owner authorized publication and did not supply mathematics. No priority claim.
