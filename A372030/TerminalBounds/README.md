# A372030 · Direct blockers and inversion counts

[Research supplement · 12 pages](DirectBlockers.pdf) · [TeX](paper/DirectBlockers.tex) · [Verification](VERIFICATION.md) · [Sources](SOURCES.md) · [Inventory](MANIFEST.json)

**Partial results.** Start at 1. At row $i$ take the least unused positive $e_i$ such that $e_i+a(i)$ is also unused. Append both in this order. [Rémy Sigrist's question](https://oeis.org/A372030) asks whether every positive integer occurs. We do not resolve it.

## What changed

The [first edition](https://github.com/Dirac-sea1/math-solutions/tree/f2050c9f61bcd6c58b6c66ffa02d12bc7757e6a3/A372030) gave a three-premise Lean implication. This self-contained supplement proves its analytic premise, gives a variant using only late rank estimates, and adds two quantitative connections between skipped starts and inversions. The earlier files remain usable on their own.

| Quantity | Meaning through row $N$ |
|---|---|
| $H$ | Total unused starts skipped by the greedy choices |
| $K$ | Number of pairs $i<j$ with $e_i>e_j$ |
| $T$ | Such pairs where $e_j+a(i)=e_l+a(l)$ with $l<i$ and $e_l<e_j$ |
| $W$ | Sum of positive rank displacements after deleting every odd-index output, including the initial 1 |

The written results in Sections 1–7 give $H=o(N^2)$ exactly when $T=o(N^2)$. More explicitly,
$$
\left(\frac{K}{N^2}\right)^5 \le 2^{24}\frac{T}{N^2},\qquad
\frac{H}{N^2}=O\left((K/N^2)^{1/4}+N^{-1/3}\right).
$$
The second bound improves the earlier window estimate. We also obtain $H\le 4N^2/11+5N$ and $K\le 4N^2/19+3N+3$. These bounds alone give no subquadratic growth. The proof of the fifth-power comparison includes earlier even blockers even though they did not appear in the finite test.

## What Lean proves

The [signed positive-deviation target](https://lefttosolve.com/p/oeis-a372030.R2.H2.R1.H3) is $16\sum_{i=1}^n(61e_i-98i)_+\le n(n+976)$ for every $n\ge0$.

- [RemoveDescent](proof/RemoveDescent.lean) proves `analytic_input` by finite dyadic level counts and proves `two_input_transfer` from `IntegerRanks` and `IntegerBase`.
- [LateRanks](proof/LateRanks.lean) proves `late_transfer` with the rank condition only for $n>1150$, and `skipped_transfer` from the proposed skipped-start bound for the same late range. Both retain the finite input.
- [IntegerInputs](proof/IntegerInputs.lean) contains the exact two conditions. The universal inequality $6272W(n)\le n(n+6272)$ remains open here. Two independent computations check the finite base through 4,000,000 rows. This is still a premise in Lean.

[PR 371440](https://github.com/lefttosolve2/open-math-agents/pull/371440/files) contains the single-file version of the two-input reduction. The late variants and the written results in Sections 2–7 are separate. See [evidence](evidence/computations.txt) for exact finite results.

OpenAI Codex with GPT-6.3 Astra prepared the mathematical arguments, implementation, checks and text. The owner authorized publication and supplied no mathematical proof. No official acceptance, external peer review or priority is claimed.
