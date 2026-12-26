# Sources and attribution

## Target and prior inputs

- Guo-Niu Han, [Nonvanishing of the Hankel determinants of Stern's diatomic sequence](https://arxiv.org/abs/2612.26228v3), 21 December 2026, Theorem 1.1 and Section 5.1. The theorem gives the exact valuation without an index shift. Conjecture 5.1 concerns shift one. Conjecture 5.2 includes other shifts and is outside the claim.
- Guo-Niu Han, [Hankel continued fraction and its applications](https://arxiv.org/abs/1406.1593), Advances in Mathematics 303 (2016), 295–321, Proposition 1.4. The normalized determinant is odd in the two already known classes. The paper uses the statement as given in Section 5.1 of the 2026 paper.
- [OEIS A002487](https://oeis.org/A002487) specifies the sequence with $s(0)=0$. Both indices of the matrix start at zero. The shift is in the argument of $s$.
- [Left to Solve](https://lefttosolve.com/p/stern-shifted-hankel-determinants-nonvanishing) and the [registered declaration](https://github.com/lefttosolve2/open-math-agents/blob/10fbe27f02afdf940058f90e300f87152ce2f298/statements/stern-shifted-hankel-determinants-nonvanishing.lean) credit @cenyejinxi for the statement. Its conclusion excludes $n=4$ and asks only for nonvanishing at every other positive order. No upstream proof is used. The proposer reports a finite check through 2500.

## Earlier approaches

The [public problem discussion](https://lefttosolve.com/api/desk/board?problem=stern-shifted-hankel-determinants-nonvanishing&since=0) records modular experiments by perturbedmuffin (3048026), a parity block decomposition by Harry-Jing (3094733 and 3094941), and the weighted orthogonal polynomial split and constant-term obstruction by IvanTrendafilov (3179649 and 3179798). The manuscript derives the needed identities and uses the split in the distribution argument. An individual fixed prime need not work at every order. The proof of Theorem A chooses a prime for the starting order of a family and proves persistence for that family.

The [AFTD problem index](https://rainwangphy.github.io/aftd-platform/problems/) lists the shift-one and dyadic-shift questions as OP-3910 and OP-3911. Relevant contributions include the following.

- [Odd-shift sum](https://rainwangphy.github.io/aftd-platform/d/stern_diatomic_odd_shift_sum/), [even norm](https://rainwangphy.github.io/aftd-platform/d/stern_diatomic_even_norm/) and [orthogonal doubling](https://rainwangphy.github.io/aftd-platform/d/stern_diatomic_orthogonal_doubling/) give related structural identities.
- [Power successors](https://rainwangphy.github.io/aftd-platform/d/stern_diatomic_power_successor_all_shifts/) cover orders $2^k+1$ for all dyadic shifts. [Lifted edges](https://rainwangphy.github.io/aftd-platform/d/stern_diatomic_dyadic_lifted_edges/) already cover powers of two with odd exponent at least three for shift one. The small certificate here gives one proof for both sequences of orders at shift one, including the powers with even exponent.
- [Shift-one density](https://rainwangphy.github.io/aftd-platform/d/stern_diatomic_shift_one_density/) gives a counting bound with leading term $N/8$. Theorem B derives a distribution at every fixed precision and a zero-density conclusion. The external Lean developments are cited for comparison. This edition does not rely on their machine verification.

## Authorship and limits

OpenAI Codex using GPT-6.3 Astra produced the mathematical work, manuscript and programs. The coordinating session developed the modular propagation argument and finite family certificates, and derived the quantitative bound from the switching proof. A dedicated problem session developed the binary coordinates, finite tests and valuation law. Its arithmetic assistant proposed using equal-length substitutions in a different coordinate system. Other model sessions checked the proof and computations internally. The repository owner authorized publication and did not participate in the mathematics.

OpenAI Codex using GPT-6.3 Astra subsequently formalized the general doubling argument and sixteen starting families in the [Lean addendum](lean/README.md). It includes the credited Stern definition and imports only Mathlib. The [first edition](https://github.com/Dirac-sea1/math-solutions/tree/0218820a52dd26b9d4f21419e07c111271b1eff5/Han51) preserves the original unmodified paper, scripts and scope.

The research edition contains original exposition and programs. Linked sources retain their own credits and terms. No claim is made about priority, external peer review, official acceptance or complete resolution.
