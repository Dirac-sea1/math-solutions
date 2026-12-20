# A401617 · Long runs of identical digits across bases

[Read the paper](A401617.pdf) · [LaTeX source](paper/A401617.tex) · [Reproduce the checks](VERIFICATION.md) · [Sources and credits](SOURCES.md)

For a positive integer $n$, let $R(n)$ be the longest run of equal consecutive digits in any ordinary integer-base expansion of $n$. Do not insert leading zeros. For example, $7$ is $111$ in binary and has at most two digits in every larger base, so $R(7)=3$.

**For each fixed $k\ge3$, there are infinitely many $n$ with $R(n)=k$.** The proof has two parts with different verification methods. The [original question](https://oeis.org/A401617) also includes $k=2$, which remains open in this work.

## From four onward

For every $k\ge4$ and $4r\ge k+1$,

$$
\#\{n<16^r:R(n)=k\}\ \ge\ 2^{-(k+1)}(32/3)^r .
$$

The first part counts integers with no run of five. For each occupied dyadic tile a carry argument then supplies an exact maximum. Read the [layer proof](PROOF.md) or the Lean theorems [`exact_count` and `from_four`](proof/ExactLevels.lean).

## Exact threes

For infinitely many positive multiples $M$ of 60 there are at least $(33/20)^M/64$ integers $n$ in $[2^M,2^{M+1})$ with $R(n)=3$.

The [computer-assisted argument](FOUR.md) bounds the weight lost from a tree of binary intervals. For seven small nonbinary bases one program constructs upper bounds and a second verifies the inequalities. The scripts also handle the powers of two and the estimates for the other bases. [FourAccounting](proof/FourAccounting.lean) and [FourLengths](proof/FourLengths.lean) formalize parts of the argument. The full $k=3$ result uses both written mathematics and computation.

## What remains

A proof for $k=2$ would need infinitely many integers without a run of three in any base, or another way to conclude the same assertion. Excluding four digits or five digits does not suffice. No claim about triple avoidance in all bases is made.

This article and the accompanying files were prepared with OpenAI Codex. The [source record](SOURCES.md) distinguishes the earlier reduction and carry lemma from the results presented here.
