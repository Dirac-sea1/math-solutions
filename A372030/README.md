# A372030 · Ranks and inversions in a greedy sequence

[Paper · 19 pages](RanksAndInversions.pdf) · [TeX](paper/RanksAndInversions.tex) · [Reproduce the checks](VERIFICATION.md) · [Sources and credits](SOURCES.md)

**Partial result.** The [permutation conjecture](https://oeis.org/A372030) remains open in this work. The unresolved estimate is a uniform bound on positive rank displacement. All quantitative implications below retain that assumption or a sufficient bound on skipped choices.

## The question

Start with $a(1)=1$. In row $i$, take the smallest unused positive integer $e_i$ such that $e_i+a(i)$ is also unused. Append these two values in that order. Does every positive integer appear? The first seven even-index labels $e_i=a(2i)$ are $2,4,5,7,9,12,10$. In row 6 the free start 10 would give the already used partner 15. The start 10 becomes admissible in row 7.

Let $h_i$ count the unused starts below the chosen value, $H(n)=\sum_{i=1}^n h_i$, and $K(n)$ count inversions among the first $n$ even-index labels. Delete all odd-index labels from the positive integers. The retained set includes every $e_i$, even if some integers never appear. Let $r_i$ be the positive rank of $e_i$ in that set and $W(n)=\sum_{i=1}^n (r_i-i)_+$, where $(x)_+=\max(0,x)$.

## Results

- [Unconditional Lean bounds](proof/EndpointBound.lean) for every positive $i$ include $e_i<3i$, $2a(i)\le5i$ and $10e_i+2a(i)\le30i+3$. The paper also gives $e_i\le599i/200+2$ and $K(n)\le2n^2/9+O(n)$ by a matching argument.
- The paper proves that $K(n)=o(n^2)$, $H(n)=o(n^2)$ and convergence of $e_n/n$ to $\sum_{s\ge0}1/(2^{s+1}-1)$ are equivalent. Each implies that all sufficiently large integers occur. This leaves possible finite omissions.
- A single sufficient bound is $W(n)\le n+n^2/6272$ for all positive $n$. With the finite calculation in the paper, it implies [the positive-deviation target](https://lefttosolve.com/p/oeis-a372030.R2.H2.R1.H3) at **every** $n\ge0$,

$$
16\sum_{i=1}^n(61e_i-98i)_+\le n(n+976).
$$

In particular the first condition of [GTXFerrari's proposed reduction](https://github.com/lefttosolve2/open-math-agents/pull/371063/files) suffices for that implication, since $W\le H$ and the small cases are checked. We neither use nor prove the second condition of that proposal. We have no proof of the first condition.

## Scope of the Lean result

The [three-input theorem](proof/IntegerInputs.lean) reaches the precise target displayed above. Its inputs are deliberately separate from the conclusion.

| Input | Evidence outside the implication |
|---|---|
| `IntegerRanks` | Open bound on $W(n)$ for all lengths |
| `IntegerBase` | Two exact computations through 4,000,000 rows at the rational scale $321339/200000$ |
| `TwoPathInput` | Written argument in Sections 16–17 using two generations of odd descendants |

The kernel proves the implication from the three inputs. It does not supply those inputs. The separate proof in Sections 13–15 uses the exact infinite slope and a finite computation. See the [audit](proof/Audit.lean), [numerical output](evidence/computations.txt) and [inventory](MANIFEST.json).

OpenAI Codex with GPT-6.3 Astra prepared the mathematics, code, checks and text. The repository owner authorized publication and supplied no mathematical proof. No priority, external peer review or official acceptance is claimed.
