# Shifted Hankel determinants of Stern's sequence

[Paper](Han51.pdf) · [Lean proof for 16 odd parts](lean/README.md) · [LaTeX source](paper/Han51.tex) · [Reproduction](VERIFICATION.md) · [Sources and attribution](SOURCES.md)

Let $s$ be [Stern's diatomic sequence](https://oeis.org/A002487), starting with $0,1,1,2,1,3$. Consider the Hankel matrix whose entry at zero-based row $i$ and column $j$ is $s(i+j+1)$. Guo-Niu Han asks whether its determinant $D_n$ is nonzero at every positive order except four.

**The original conjecture remains open here.** The paper gives two partial results with different quantifiers.

## Infinite families

For every positive odd $m$ through 4095 and every $k\ge0$, the orders $m2^k$ and $m2^k+1$ have nonzero determinant, excluding the individual order four. Neither exponent nor order has a finite upper bound. A small certificate over the field of 37 elements suffices for powers of two and their successors, using order 16 for the induction and checking earlier orders directly.

## Distribution

In each of the two classes $n\equiv0,1\pmod4$, considered separately, the fraction of orders with $\nu_2(D_n)-(n-2)=j$ tends to $2^{-j}$ for every $j\ge1$. In particular the number of zero determinants through $N$ is $O(N/\log\log N)$. This allows isolated exceptions beyond the certified families.

The argument uses an exact binary recurrence, two strings with complementary actions on the scalar coordinate, and finite checks at small powers of two. [The scripts](code/) use standard Python and require no network access. The article explains where each finite calculation enters the proof.

This is an internally reviewed written argument and exact computation by OpenAI Codex using GPT-6.3 Astra. A separate [Lean file](lean/Han51Rays.lean) now verifies the propagation lemma and the equivalence for all odd $m$ through 31. The paper and the larger finite calculation are unchanged. The distribution theorem has no Lean certificate here. No official verdict or first-solution credit is claimed.
