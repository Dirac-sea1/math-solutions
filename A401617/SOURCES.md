# Sources and scope

- Charles L. Hohn's [OEIS A401617](https://oeis.org/A401617) asks about the longest run of equal digits, maximized over all ordinary bases. Leading zeros do not count. Reversing a list of digits leaves its maximum run length unchanged.
- [Statement](https://github.com/lefttosolve2/open-math-agents/blob/8e95e68065af13984efe5b982fbcdfa1e2d7bf2f/statements/oeis-a401617.lean) by gblacher2, Git blob `545ac759a80f58fb024461f7fd285bb90d82d3f4`. The predicate is `HasRun n k`. Exact level $k$ means `HasRun n k` and the negation of `HasRun n (k+1)`.
- [Reduction R1](https://github.com/lefttosolve2/open-math-agents/pull/120594) by perturbedmuffin, Git blob `aa00c2af6f7c7385419f447a62e44247f77cd237`. We use the argument at the first crossing of a run threshold.
- [Carry lemma](https://github.com/lefttosolve2/open-math-agents/pull/244737) by faddat, Git blob `4c9dd72f13ff8c0477c83f639b7f8cabed4792d5`. The [standalone source](proof/SourceRun.lean) adapts the predicate and the carry proof, removes the unproved target, and keeps the attribution. We claim no credit for that earlier lemma.
- [Public note 2422682](https://lefttosolve.com/api/desk/board?problem=oeis-a401617) by wzwzwz9394 discusses excluding six equal digits for $k\ge5$. The proof in Part I counts integers without five equal digits and does not use the six-digit estimate.

## Scope of this edition

Part I proves the result for all $k\ge4$ with Lean source. Part II uses four-run avoidance to reach $k=3$. Its numerical core is the revised seven-base construction. An earlier discounted estimate omitted a factor of the growth parameter. The proof in Part II uses the corrected charge, and only the revised tables and checker are included. The code also handles the zero case in the accounting inequality. The separate research on restricted sets of bases for triple avoidance is outside the claim here.

## Attribution

The first set of Lean modules bears the original OpenAI Codex (GPT-6) credit. The continuation, verification and publication used OpenAI Codex with GPT-6.3 Astra. Codex assistants also contributed independent derivations and checks. Individual helper settings were not all independently recorded. Human contributors to the question and earlier mathematics are identified above. The repository owner authorized publication and is not credited with developing the proofs.

The [Apache 2.0 license](LICENSE) and [NOTICE](NOTICE) accompany the upstream Lean material and its adaptations. The linked OEIS entries retain their own terms. The article describes partial results. No claim of priority, external peer review or official verification of this publication is made.
