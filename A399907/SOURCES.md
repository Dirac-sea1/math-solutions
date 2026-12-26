# Sources and adaptations

## Mathematical sources

- M. Dębski, J. Grytczuk, P. Naroski, B. Pawlik, J. Przybyło and M. Śleszyńska-Nowak, [Finite and infinite barrycades](https://arxiv.org/abs/2609.18476v2), Section 3.1, Conjecture 2. The printed third-row endpoint of part (ii) fails, as explained by the [public refutation](https://www.trureturing.org/research/debski-barrycade-omitted-element-refutation/). This edition treats the [A399907](https://oeis.org/A399907) relation starting at row four. [A399908](https://oeis.org/A399908) lists the starts.
- The [original statement](https://github.com/lefttosolve2/open-math-agents/blob/08651ab6f90f4636acc71f7b620aef6f1732fb7f/statements/oeis-a399907.lean) credits Sudharsan Rajendiran. The companion conventions are credited to retiredrats.
- HilbertsProgram42, [R3](https://github.com/lefttosolve2/open-math-agents/pull/329921/files), including the transfer from avoidance to the registered question. The [positivity proof](https://github.com/lefttosolve2/open-math-agents/pull/341250/files) by cenyejinxi credits jh005479-sudo for the stronger earlier result and gap observation.
- The [tail proof](https://github.com/lefttosolve2/open-math-agents/pull/214797/files) by rongou and [A399908.R2](https://github.com/lefttosolve2/open-math-agents/pull/273173/files) by brennanmceachran supply the triangular argument, spacing, profiles, short blocks and midpoint comparison. The new file adapts their lemmas. It proves the facts needed for its own staggered induction.
- The earlier-label floor follows A399908 notes 2527215, 2527234 and 2527221 as preserved in [lania980's 25 December materials](https://gist.github.com/lania980/ac5bf5582a45259f99c51254eb9d1674/601c931f1975d8e19831422a4200dfa9889d7e4c), including SourceFacts.lean and Quadratic.md.
- Compare vika527's note 3164705, GTXFerrari's notes 3166308 and 3166722, and the [short-word reduction](https://github.com/lefttosolve2/open-math-agents/pull/371835/files) for the original midpoint. The moving test selects a later count and allows positive excess. No solution of those other hypotheses is claimed.

## File lineage

The [source revision](https://github.com/lefttosolve2/open-math-agents/tree/08651ab6f90f4636acc71f7b620aef6f1732fb7f) fixes the definitions, mathematics and notices used for replay. The Lean files retain attribution. Reused Lean material and the new contributions in this edition are distributed under [Apache 2.0](LICENSE). The original [NOTICE](NOTICE) describes the wider upstream collection. This archive contains no upstream site assets, user records or catalog dumps.

| Local file | Source and modification |
|---|---|
| [Statement definitions](proof/OMAStatements/S_oeis_a399907.lean) | Upstream Git blob `fa2b2e19b646766de86e6b6e6add7e817a408b98`. Retain the declarations before the open theorem, close the namespace and add a change notice. |
| [R3](proof/OMAReductions/R_oeis_a399907_R3.lean) | Git blob `95fdcf3116c563343a5ffc5b2ba8c1239a73e760`. Expand the original theorem's type directly in R3.main and add a change notice. No unproved target is imported. |
| [Moving-window reduction](proof/OMAReductions/R_oeis_a399907_R3_H2_R1.lean) | [Filed version](https://github.com/lefttosolve2/open-math-agents/pull/372278/files), Git blob `e535146d36f9365e580e9d81ca98447fa52b8fdd`. Includes the adapted arguments credited above. It imports R3 only. |
| [Finite certificate](proof/FiniteSeed.lean) | Separate contribution using the first 40 rows and the next initial label. A Boolean scan, its soundness proof and all certificate data are included. |
| [Result](proof/Result.lean), [audit](proof/Audit.lean) | Composition and axiom reports for this edition. |
