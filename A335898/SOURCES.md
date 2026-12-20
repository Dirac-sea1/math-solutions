# Sources and scope

- [OEIS A335898](https://oeis.org/A335898), entered by Altug Alkan following a suggestion of Andrew R. Booker. The first two positive-index values are both one. The recursion reads terms at the two integer quotients formed from the preceding indices and their own values. Replacing the initial conditions changes the question.
- [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/f55578ccdf021abacf6faab15473529c00ef1f5e/statements/oeis-a335898.lean) by eltociear, Git blob `6ca0e45b1775d9f50f52b2b1efc5fd812fd6ba32`. Our [statement module](proof/OMAStatements/S_oeis_a335898.lean) preserves the list recursion and readout. It expresses the conjecture as a proposition called `Surjectivity` without assuming it.
- [Reduction R1](https://github.com/lefttosolve2/open-math-agents/blob/f55578ccdf021abacf6faab15473529c00ef1f5e/reductions/oeis-a335898.R1.lean) by jh005479-sudo, Git blob `aa8e10b290a141dfc21b726829a4900ba23410f9`. In our [copy](proof/OMAReductions/R_oeis_a335898_R1.lean) both references to the type of the original open declaration now name `Surjectivity` directly. Its two hypotheses are unchanged.
- The plateau extension and bands used in the paper and in [Plateau.lean](proof/Plateau.lean) draw on connoranderson's [proposed split of H1](https://github.com/lefttosolve2/open-math-agents/pull/262882/files). It is a conditional reduction. We do not assume its two lift conditions. The [finite overlap construction](https://github.com/PythonProgrammer77/open-math-agents/commit/58bad4144a3f24d8150320c23a6f207d28db74fc) by PythonProgrammer77 also appears in the [H1 discussion](https://lefttosolve.com/api/desk/board?problem=oeis-a335898.R1.H1).

## Scope of this edition

The note presents the fixed-offset argument, its exact implication to H1 and the accompanying adjacent-pair theorems. It includes the placement detail needed to distinguish the selected phase from neighboring phases. Larger-radius exploratory generalizations are outside this edition. No unrestricted bound for the first visit to a residue is claimed.

## Attribution

The problem-solving and publication sessions used OpenAI Codex with GPT-6.3 Astra. Codex assistants also contributed independent derivations and checks. Individual helper settings were not all independently recorded. Human contributors to the question and earlier mathematics are identified above. The repository owner authorized publication and is not credited with developing the proofs.

The [Apache 2.0 license](LICENSE) and [NOTICE](NOTICE) accompany the upstream Lean material and its adaptations. The linked OEIS entries retain their own terms. The article describes partial results. No claim of priority, external peer review or official verification of this publication is made.
