# A065075 · Which digit sums occur?

[Read the paper](A065075.pdf) · [LaTeX source](paper/A065075.tex) · [Reproduce the checks](VERIFICATION.md) · [Sources and credits](SOURCES.md)

Start with 1. Each subsequent term is the sum of the digits of the total so far. The sequence begins 1, 1, 2, 4, 8, 7, 5, 10, 11. A running total doubles modulo nine at each step, so no term is divisible by three. [The conjecture](https://oeis.org/A065075) asks whether every other positive integer occurs.

**Main result.** If $A(X)$ is the number of distinct positive terms at most $X$, the written proof gives

$$
A(X)=\tfrac23 X+o(X).
$$

The proportion of eligible values that occur tends to one. This still allows exceptional integers. The argument works with genuine orbits. The randomness in the counting proof comes from choosing a target in an integer interval.

## What is established

| Result | Evidence | Limit |
|---|---|---|
| Density one among eligible integers, even uniformly on intervals of length $H$ in a $k$-digit decade when $H/k\to\infty$ | [Density](proof/Density.md) and [short intervals](proof/NestedGuards.md) | Written proofs. The short-interval result is asymptotic. |
| For any $k$-digit $m$, $k\ge100$, each eligible residue modulo nine occurs on both strict sides of $m$ within distance $400\lceil\log_{10}(2k+1)\rceil$ | [Lean theorem](proof/UniformGaps.lean) | A bound on the gap does not force equality. |
| All 666,734 eligible positive integers through 1,000,101 occur | [Finite proof](PROOF.md), [data](verification/exits.csv), two exit calculations and a [trajectory extension](verification/check_matched_paths.py) | 1,000,102 is the first gap in this list of witnesses. Its absence from the sequence is not proved. |
| 31 prescribed values for every $k\ge100$, with a common reflected block | [Finite suffix calculation](proof/ClockCoverage.md) and [all allowed starts](proof/LocalClock.md) | A computer-assisted theorem for specific targets. |
| Further infinite families with unequal high coefficients | [Transfer theorem and restrictions](proof/PartitionLift.md) | The long gap in the required decimal representation forces this family of constructions to have density zero. |

For example, let $M=10^k$. The 31 values are $M+13$ and all eligible $gM+t$ with $1\le g\le9$ and $21\le t\le25$. In the $g=5$ group they include $5M+21$, $5M+23$ and $5M+24$. One can add $G(3H_3-H_2-H_1-H_0)$ to the list under the scale assumptions of [Section 1](proof/PartitionLift.md). The powers of ten $H_j$ cannot be chosen arbitrarily.

## Reading the appendices

1. [Reachable exits](proof/ReachableRanks.md) and the [first child](proof/FirstChild.md) explain why many choices of prefix sum can share a real starting offset. [Digit switches](proof/ScoreSwitches.md) supply the conditional choices used in the density argument. [Quantitative bounds](proof/QuantitativeDensity.md) lead to the shorter intervals.
2. [Phase counts](proof/PhaseCounts.lean), [paired starts](proof/PairCriterion.lean) and [projection](proof/ProjectedPair.lean) give sufficient conditions for hitting a specified target. The full conjecture requires a hit for every eligible target.
3. The [two-coefficient construction](proof/GrowingClockLift.md) and [change of row](proof/LiftedH2.md) precede the [digit partition](proof/PartitionDigits.md) and [sign estimate](proof/PartitionSigns.md). [Straight translations](proof/StraightCopy.md) explains a limitation of simply moving a whole path.

The complete coverage conjecture and the unrestricted second hypothesis of [the registered reduction](https://github.com/lefttosolve2/open-math-agents/pull/162464) remain open in this work. The paper and accompanying calculations were prepared with OpenAI Codex. See [attribution and scope](SOURCES.md).
