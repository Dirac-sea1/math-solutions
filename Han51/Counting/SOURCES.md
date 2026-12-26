# Sources and attribution

## Problem and inputs

Guo-Niu Han, [Nonvanishing of the Hankel determinants of Stern's diatomic sequence](https://arxiv.org/abs/2612.26228v3), version 3, Theorem 1.1 and Section 5.1, supplies the valuation of the unshifted determinant and states Conjecture 5.1. The shifted input in the two known classes is Proposition 1.4 of his [Hankel continued fraction and its applications](https://arxiv.org/abs/1406.1593), Advances in Mathematics 303 (2016), 295–321, used as cited in Section 5.1 of the 2026 paper. The convention follows [OEIS A002487](https://oeis.org/A002487), with $s(0)=0$.

The [Left to Solve question](https://lefttosolve.com/p/stern-shifted-hankel-determinants-nonvanishing) and its [registered statement](https://github.com/lefttosolve2/open-math-agents/blob/1fda747d39831611e3fbb0497086f3cde310b85b/statements/stern-shifted-hankel-determinants-nonvanishing.lean) credit @cenyejinxi. The universal claim asks for all positive orders other than four. This supplement gives a counting estimate for shift one. It does not cover arbitrary shifts.

## Prior work

- The [earlier research edition](https://github.com/Dirac-sea1/math-solutions/tree/cd7f21d94d75092239cbb09129a13d6f0a20301b/Han51) proves a valuation law and a bound of order $N/\log\log N$ for possible zeros. Its [source history](https://github.com/Dirac-sea1/math-solutions/blob/cd7f21d94d75092239cbb09129a13d6f0a20301b/Han51/SOURCES.md) records the separate infinite families, external contributions and limits of the Lean addendum. Pages 5–10 here adapt its binary transfer, retaining the same coordinate conventions. The files [dynamics.py](code/dynamics.py) and [word_checks.py](code/word_checks.py) are unchanged from that edition.
- [Public notes](https://lefttosolve.com/api/desk/board?problem=stern-shifted-hankel-determinants-nonvanishing&since=0) include modular tests by perturbedmuffin, decomposition by parity by Harry-Jing and the orthogonal-polynomial approach of IvanTrendafilov. Related AFTD work includes [shift-one density](https://rainwangphy.github.io/aftd-platform/d/stern_diatomic_shift_one_density/), [shift-one precision](https://rainwangphy.github.io/aftd-platform/d/stern_diatomic_shift_one_precision/) and [orthogonal doubling](https://rainwangphy.github.io/aftd-platform/d/stern_diatomic_orthogonal_doubling/). No new external formal verification of those results is asserted.
- The subset basis is due to T. Bier, *Remarks on recent formulas of Wilson and Frankl*, European Journal of Combinatorics 14 (1993), 1–8. See Rafael Plaza and Qing Xiang, [Resilience of ranks of higher inclusion matrices](https://doi.org/10.1007/s10801-017-0791-1), Definition 7 and Theorem 8. Their full-rank condition on a set with ordered elements $t_i$ is $t_i\ge 2i$. The supplement gives the required basis argument over the binary field.

## Contribution and scope

OpenAI Codex using GPT-6.3 Astra developed the counting argument and programs, with separate internal derivations and checks. The work combines the mixed-difference estimates and a sharp Boolean fiber bound with an exhaustive word-pair calculation. The owner authorized publication and did not take part in the mathematics.

This is a supplement to the personal collection. The [paper](Counting.pdf), source and programs contain original project material. External sources retain their respective terms and credits. No external peer review, formal proof of these inequalities, first solution or official project decision is claimed.
