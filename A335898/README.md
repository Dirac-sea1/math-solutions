# A335898 · Residues in the Booker–Alkan recurrence

[Read the paper](A335898.pdf) · [LaTeX source](paper/A335898.tex) · [Reproduce the checks](VERIFICATION.md) · [Sources and credits](SOURCES.md)

Set $a(1)=a(2)=1$ and $b(n)=a(\lfloor n/a(n)\rfloor)$. The rule is $a(n+2)=b(n)+b(n+1)$. [OEIS A335898](https://oeis.org/A335898) asks whether the sequence attains every positive integer.

**Fixed offsets.** The [written proof](proof/DyadicOffsets.md) gives arbitrarily large $k$ with $2^k+r$ in the sequence for each fixed integer $r\ge1$. Consequently every residue class modulo every power of two is visited infinitely often. For a class $r\bmod 2^e$, take $k\ge e$ and use $r=2^e$ when the desired class is zero.

This establishes the first hypothesis, H1, of [the registered reduction](https://github.com/lefttosolve2/open-math-agents/pull/163548) on paper. In Lean, [`h1_of_offsets`](proof/OffsetCore.lean) verifies the implication from the fixed-offset theorem to H1. The fixed-offset theorem itself has not been fully formalized.

## Two formal results

For each $k\ge0$, both ordered pairs occur at consecutive indices, which may differ between the two pairs.

| Pair | Example at $k=3$ | Lean source |
|---|---|---|
| $2^k+1,\ 2^k+2$ | 9, 10 at positions 262 and 263 | [`plus_two_rise`](proof/PlusTwo.lean) |
| $3\cdot 2^k,\ 3\cdot 2^k-1$ | 24, 23 at positions 8759 and 8760 | [`internal_drop`](proof/Internal.lean) |

Read the [rise argument](proof/PlusTwo.md) and [drop argument](proof/Internal.md) for their constructions. The [example script](verification/witnesses.py) gives the first indices for ten small pairs. The universal pair statements do not depend on the search cutoff.

## Why exact coverage is still open here

For a nonzero residue $r<2^e$, let $n$ be its first positive visit. H2 of the reduction asks for $5n\le2\cdot5^r$, uniformly in $e$. A very large representative establishes H1 and gives no such bound. The distinction already matters in a short prefix. The first 40 comes at index 172516, before the first 39 at 174488.

The article and code were prepared with OpenAI Codex. They make no claim of a complete solution or an official decision.
