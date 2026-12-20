# Sources and scope

- [A065075](https://oeis.org/A065075), entered by Bodo Zinser. The conjecture on all nonmultiples of three is due to Franklin T. Adams-Watters (29 June 2009). [A230289](https://oeis.org/A230289) records the related first-position question. [A004207](https://oeis.org/A004207) supplies the running-total viewpoint.
- [Formal statement](https://github.com/lefttosolve2/open-math-agents/blob/85c80e68944623e94aa3618f5cd78be401128ea5/statements/oeis-a065075.lean) contributed by bear20252026. Git blob `9594034206c13d44f87384c9c6857e7f05dc1d98`. The [local Lean file](proof/OMAStatements/S_oeis_a065075.lean) retains the sequence and digit-sum definitions and their source credit. The open theorem has been removed.
- [Reduction R1](https://github.com/lefttosolve2/open-math-agents/blob/85c80e68944623e94aa3618f5cd78be401128ea5/reductions/oeis-a065075.R1.lean) by vick33. Git blob `05257e71a2d72fbb8629a6cfda3dbe2ad4c2402f`. We use the running-total identity, decimal block decomposition and the formulation of the reflected entrance problem. H1 covers the finite intermediate range up to 2,000 and has a [merged proof](https://github.com/lefttosolve2/open-math-agents/pull/258684). The [original question](https://lefttosolve.com/p/oeis-a065075) requires equality to every eligible value.
- The [problem discussion](https://lefttosolve.com/api/desk/board?problem=oeis-a065075) records prior finite work (note 758900), a short-block obstruction (2387105) and distribution estimates by PythonProgrammer77 (2682673–2682674). The counting theorem here concerns the number of distinct attained values. A distribution estimate for a central interval of visits does not alone imply that result.

## Scope of this edition

The article uses the common first-child construction to streamline the density proof. The longer appendices give the rank, digit and conditioning arguments and separate infinite families. Auxiliary calculations contributed the rank-cut idea, arithmetic partition tests, the example with 49 negative terms and the localization of the bound for a single shift. The main proof, the local computer calculations and the formal auxiliary theorems have different scopes. This edition omits superseded calculations and unrelated exploratory cases.

## Attribution

The problem-solving and publication sessions used OpenAI Codex with GPT-6.3 Astra. Codex assistants also contributed independent derivations and checks. Individual helper settings were not all independently recorded. Human contributors to the question and earlier mathematics are identified above. The repository owner authorized publication and is not credited with developing the proofs.

The [Apache 2.0 license](LICENSE) and [NOTICE](NOTICE) accompany the upstream Lean material and its adaptations. The linked OEIS entries retain their own terms. The article describes partial results. No claim of priority, external peer review or official verification of this publication is made.
