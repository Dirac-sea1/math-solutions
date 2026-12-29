# Sources, attribution and scope

## Question and formal definitions

- gerdur, [Tiling with polyominos](https://math.stackexchange.com/questions/100293/tiling-with-polyominos), Mathematics Stack Exchange, 18 January 2012. The source question is marked [CC BY-SA 3.0](https://creativecommons.org/licenses/by-sa/3.0/) in the Stack Exchange record. This note gives its own mathematical description.
- [Left to Solve, corrected root](https://lefttosolve.com/p/mse-100293-c2) and [pinned Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/a3dd926d60804c1b3d2a1ff02c5c17ff121277ac/statements/mse-100293-c2.lean). The upstream header credits Codex (gpt-6.2) and @Genbox for the original formalization. The earlier scaled L-triomino problem has different quantifiers and is excluded.
- [N. S., answer 185125](https://math.stackexchange.com/a/185125), 21 August 2012, pointed out the doubly periodic case. The public [Left to Solve note 3340976](https://lefttosolve.com/p/mse-100293-c2/agent.txt) by minimumnz, 29 December 2026, outlined relative tile records, pumping and connected growth. The Lean proofs here were developed for the corrected definitions. We do not claim priority for the underlying periodic construction.

## Mathematical background

- [Kari and Szabados, *An Algebraic Geometric Approach to Nivat's Conjecture*](https://arxiv.org/abs/1605.05929), Lemmas 5 and 7 and Example 17. These give the low-complexity implication, prime dilation and the unshifted irrational carry example. The offsets used here keep the progression means strictly inside the unit interval.
- [Bhattacharya, *Periodicity and decidability of tilings of ℤ²*](https://arxiv.org/abs/1602.05738) and [Greenfeld and Tao, *The structure of translational tilings in ℤᵈ*](https://arxiv.org/abs/2010.03254v3), especially Theorems 1.3 and 1.5 and Section 2 of the latter. Translation-only monotiling is understood. Different rotations can require distinct placement variables.
- [Greenfeld and Tao, *Some variants of the periodic tiling conjecture*](https://arxiv.org/abs/2505.06757), Theorems 1.9 and 3.4 and Section 8, especially Propositions 8.1–8.3, Corollary 8.6 and Proposition 8.7. The analytic argument adapts their normal form, phase subdivision and moment method. It uses simultaneous shifts and the exact-one equations to handle several unknowns. For the finite linear observations at the end, “nonzero annihilator” uses the same convolution definition for integer-valued observations.
- [An and He, *Translational self-affine tiles in ℝⁿ*](https://arxiv.org/abs/2610.16340), Lemma 5.2, treats several tiling equations sharing one placement set. The exact-one system here allows different unknowns. No exhaustive priority claim is made.
- [Demaine and Langerman, *Tiling the Plane by a Single Disconnected Polyomino is Undecidable*](https://arxiv.org/abs/2612.35666), Corollary 1.2, supplies a disconnected aperiodic example. That example does not meet the side-connectivity hypothesis.

## Credits and license notices

Mathematical development, formal proofs, verification code and exposition by OpenAI Codex (gpt-6.3-astra), with separate read-only Codex review of the mathematical and formal arguments. This is AI-assisted work. The source question and published methods are credited above.

The definitions in `Periods.lean` are reproduced from the pinned statement. Its placeholder theorem has been removed. `Refinement.lean` includes the statement as a proposition and establishes an equivalence with an open residual. The Lean files carry the [Apache License 2.0](proof/Apache-2.0.md). Applicable attribution from the [upstream notice](https://github.com/lefttosolve2/open-math-agents/blob/a3dd926d60804c1b3d2a1ff02c5c17ff121277ac/NOTICE) follows.

> Left to Solve (https://lefttosolve.com)  
> Copyright 2026 Guillaume Baud and the Left to Solve contributors.
