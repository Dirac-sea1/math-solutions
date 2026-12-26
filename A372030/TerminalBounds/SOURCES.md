# Sources, adaptations and credits

## Original problem and the formal target

- Rémy Sigrist, [OEIS A372030](https://oeis.org/A372030), [entry history](https://oeis.org/history?seq=A372030), [term table](https://oeis.org/A372030/b372030.txt). The sequence has offset one. Even and odd always refer to indices.
- Sudharsan Rajendiran, [original Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/69fbf5f7bcbfa3234d072db41f925f2c2b8444b6/statements/oeis-a372030.lean) in [Left to Solve](https://lefttosolve.com/p/oeis-a372030).
- a458312, [first reduction on the R2 route](https://github.com/lefttosolve2/open-math-agents/pull/351455/files) and [positive-error reduction](https://github.com/lefttosolve2/open-math-agents/pull/351664/files). The target is [H3 of R2.H2.R1](https://lefttosolve.com/p/oeis-a372030.R2.H2.R1.H3). Earlier proofs on this route cover [R2.H1](https://github.com/lefttosolve2/open-math-agents/blob/69fbf5f7bcbfa3234d072db41f925f2c2b8444b6/proofs/oeis-a372030.R2.H1.lean), [R2.H2.R1.H1](https://github.com/lefttosolve2/open-math-agents/blob/69fbf5f7bcbfa3234d072db41f925f2c2b8444b6/proofs/oeis-a372030.R2.H2.R1.H1.lean) and [R2.H2.R1.H2](https://github.com/lefttosolve2/open-math-agents/blob/69fbf5f7bcbfa3234d072db41f925f2c2b8444b6/proofs/oeis-a372030.R2.H2.R1.H2.lean). These earlier proofs are not evidence that H3 is proved.

## Comparison with earlier arguments

- [Root discussion](https://lefttosolve.com/api/desk/board?problem=oeis-a372030). See sn31122, note 989328, for testing a rejected shifted candidate under a permanent omission. The unconditional argument applies this idea with the actual addend. See vavo, notes 2622008, 2622472, 2622609 and 2622875, for the strict-record condition, slope and first-crossing method. Cameron-Lyons, notes 2923958–2923960 and 2924007, uses a bound on individual record skips. The present quantitative condition uses a cumulative cost.
- [Discussion of R2.H2](https://lefttosolve.com/api/desk/board?problem=oeis-a372030.R2.H2). Notes 3075143 and 3075307 by a458312 motivate comparing ranks and clipped errors. The paper deletes all odd labels, keeps both descendant paths with their own scales, and bounds the large ranks using the budget of the smaller ones.
- GTXFerrari, [proposed rank and discrepancy reduction](https://github.com/lefttosolve2/open-math-agents/pull/371063/files), [version e4443250](https://github.com/lefttosolve2/open-math-agents/blob/e4443250bf0aeff31f48390fb5c3989ee84d389f/reductions/oeis-a372030.R2.H2.R1.H3.R1.lean), 26 December 2026, crediting a458312. Its first condition is $6272H(n)\le n(n+976)$ for every $n>1150$. The other controls a finite odd-label discrepancy. The earlier paper derives H3 using the first condition and separately computed initial cases. In this supplement [LateRanks](proof/LateRanks.lean) formalizes a sufficient condition using that skip bound and the explicit finite IntegerBase. No pending proposal is imported.

## New comparisons

- DoyeonKim3604, note 2478858, vavo, notes 2622008 and 2622095, and Cameron-Lyons, note 2923777 in the [root discussion](https://lefttosolve.com/api/desk/board?problem=oeis-a372030). These motivate the simultaneous use of blockers, prefix counts and fixed-target paths. The supplement uses disjoint costs across a fixed binary depth, groups holes by source, selects only the first crossings of a target and counts paths within rank bins. A later use of a target as an addend gives the additional pair loss in Section 7.
- [Earlier personal edition](https://github.com/Dirac-sea1/math-solutions/tree/f2050c9f61bcd6c58b6c66ffa02d12bc7757e6a3/A372030), same project, 26 December 2026. The first twelve modules of that edition include its own audit. The supplement retains the foundations and replaces the audit with a combined one. The direct, single-hypothesis, queue and shift programs are preserved byte for byte.
- [Two-input submission](https://github.com/lefttosolve2/open-math-agents/pull/371440/files), [exact submitted file](https://github.com/Dirac-sea1/open-math-agents/blob/a54b139c95c8374caa86bbffd19fe9ed45149670/reductions/oeis-a372030.R2.H2.R1.H3.R2.lean), from this project. The modular package adds the late rank and skipped-start versions beyond this submitted theorem. No status of the server review is assumed.

## Local Lean distribution

The [pinned upstream tree](https://github.com/lefttosolve2/open-math-agents/tree/69fbf5f7bcbfa3234d072db41f925f2c2b8444b6) provides the three dependency files below. The sequence definitions and the target on positive indices are preserved. File digests in the [build plan](lean-files.json) refer to the packaged bytes.

| Local file | Upstream Git blob | Treatment |
|---|---|---|
| [Statement](proof/OMAStatements/S_oeis_a372030.lean) | 8c22ed6ae072206493faa66d6524a4ea659c166f | Replace the open theorem by the explicit proposition PositivePermutation. Correct the comment on the unused zero index. |
| [R2](proof/OMAReductions/R_oeis_a372030_R2.lean) | 9ea32367b57ad4e98ff0b0b6be1ce3f5a2e8a458 | Refer to PositivePermutation in place of the original theorem type. |
| [R2.H2.R1](proof/OMAReductions/R_oeis_a372030_R2_H2_R1.lean) | 9deeebe368524a35a53ca6b5550206686804e9e1 | Unchanged. |

The [type checks](proof/Audit.lean) expand H3 with signed subtraction, check both the three-input and two-input implications and the analytic theorem and confirm that the original function evaluates to 1 at index zero. The computation uses an unused padding word of zero at that index. No positive-index term depends on this padding.

The [Apache 2.0 license](LICENSE) and [NOTICE](NOTICE) accompany the upstream sources and adaptations. Earlier sources retain their own credits and terms. New mathematical arguments, implementation, internal review and editing by OpenAI Codex with GPT-6.3 Astra. The repository owner authorized publication and did not supply mathematics. No priority claim.
