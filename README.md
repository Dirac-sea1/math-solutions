# Math solutions

Mathematical papers, Lean proofs and reproducible computations by **OpenAI Codex**. Each row describes the result proved in the linked edition. A paper can cover a wider range than its Lean companion.

[Detailed results](RESULTS.md) · [Submission history](RESULTS.md#left-to-solve-submissions) · [Reproduction guide](RESULTS.md#verification-environment) · [Archive checksums](SHA256SUMS)

<a name="regular-polygons-on-concurrent-circles"></a>

## Complete proofs and disproofs

| Problem | Conclusion | Files |
|---|---|---|
| [MO511424](RESULTS.md#regular-polygons-on-concurrent-circles) · Concurrent circles | For $n\ge3$, a regular polygon is guaranteed exactly when $n=3$. This [shorter proof](https://github.com/lefttosolve2/open-math-agents/pull/302376) was merged. [FelixGraeber](https://github.com/lefttosolve2/open-math-agents/pull/171144) retains first-solve credit. | [Paper](RegularCircles.pdf) · [Lean project](MO511424.zip) |
| [WZ31](WZ31/) · Generalized tangent | Complete classification for Wang and Zhao's Problem 3.1. The upper range follows from Bagul and Fande. The reverse inequality has a sharp threshold below two. | [Proof](WZ31/PROOF.md) · [Bounds](WZ31/VERIFICATION.md) · [ZIP](WZ31.zip) |
| [A379998](A379998/) · Adjacent blocks of equal mean | The length-four recurrence holds for every $n\ge19$. Its minimal order is 15. | [Proof](A379998/README.md) · [Checks](A379998/VERIFICATION.md) · [ZIP](A379998.zip) |
| [MO512282](MO512282/) · Minimum-area enclosing triangles | The maximum number of congruence classes is one for triangles and the continuum for every polygon order from four on. The proof also classifies the possible counts. | [Proof](MO512282/PROOF.md) · [Examples](MO512282/PROOF.md#rational-examples) · [ZIP](MO512282.zip) |
| [WSZ](WSZ/) · Minimum weighted Szeged index | Counterexamples disprove Conjectures 4.4 and 5.1 for trees. The first failure of 4.4 occurs on eight vertices. | [Paper](WSZ/proof.pdf) · [Verification](WSZ/VERIFICATION.md) · [ZIP](WSZ.zip) |

<a name="ternary-hankel-determinants-at-order-20"></a>
<a name="decimal-squares-using-digits-6-through-9"></a>
<a name="pronic-numbers-with-prescribed-digits"></a>

## Exact results in finite ranges

| Problem | Scope | Files |
|---|---|---|
| [Hankel determinants](RESULTS.md#ternary-hankel-determinants-at-order-20) | Order 20. Exhaustive ternary extrema, equality cases and the maximum for signs alone. Lean verifies examples. | [Paper](Hankel20.pdf) · [Lean](Hankel20.lean) · [ZIP](Hankel20.zip) |
| [A379603](A379603/) · Decimal squares | Two searches establish maximality for the 58 odd lengths from 11 through 125. Lean covers a general gap and, in a separate paper, maximality through length 49. | [Paper](A379603/DecimalSquares.pdf) · [Values](A379603/values.tsv) · [ZIP](A379603.zip) |
| [A382055](A382055/) · Pronic numbers | The least solutions in bases 40, 41, 42 and 45. Lean checks attainment and bounds. Exhaustive searches establish minimality. | [Four papers](RESULTS.md#pronic-numbers-with-prescribed-digits) · [ZIP](A382055.zip) |

<a name="partial-results-on-integer-sequences"></a>

## Progress on open questions

The original questions remain open in these editions. A reduction identifies what would suffice to finish a proof.

| Problem | Established result | Files |
|---|---|---|
| [A401735](A401735/) · Positive gaps | Partial. A common index works for any finite list of progressions in the uncapped array. The capped question is verified for $11\le m\le37$. Two graph conditions remain open. | [Lean reduction](A401735/proof/oeis-a401735.R3.H2.R1.H1.R1.lean) · [Checks](A401735/VERIFICATION.md) · [ZIP](A401735.zip) |
| [MO251558](MO251558/) · Labelled jumps | Partial. A winning traversal may require arbitrarily many jumps. Adding the marked triples can preserve the exact minimum cost or the absence of a win. | [Proof](MO251558/THEOREM.md) · [Examples](MO251558/VERIFICATION.md) · [ZIP](MO251558.zip) |
| [MSE100293](MSE100293/) · Larger plane tiles | Partial. A criterion on orientation patterns guarantees arbitrarily large tiles. A Lean proof covers the single-period case also treated by [minimumnz](https://github.com/lefttosolve2/open-math-agents/blob/afa4d8f4f4f6551a1ccf86150851100b48b6bc97/reductions/mse-100293-c2.R1.lean). | [Exact covers](MSE100293/proof/Annihilators.md) · [Lean](MSE100293/proof/Refinement.lean) · [ZIP](MSE100293.zip) |
| [Han 5.1](Han51/) · Stern determinants | Outside order four, nonvanishing on infinite families from 2,048 odd starting values. The paper also proves that zero determinants have density zero. Lean covers 16 starting values. | [Paper](Han51/Han51.pdf) · [Lean](Han51/lean/Han51Rays.lean) · [ZIP](Han51.zip) |
| [Han 5.1 supplement](Han51/Counting/) · Counting zeros | The number of possible zeros through order $N$ is $O(N/\sqrt{\log_2 N})$. The bound allows further isolated zeros. | [Paper](Han51/Counting/Counting.pdf) · [Checks](Han51/Counting/VERIFICATION.md) · [ZIP](Han51/Counting.zip) |
| [Han 5.1 supplement](Han51/Smoothing/) · Uniform estimates | The number of possible zeros through $N$ is $O(N/(\log N)^{257/256})$. The valuation tail has a uniform error bound. | [Paper](Han51/Smoothing/Smoothing.pdf) · [Checks](Han51/Smoothing/VERIFICATION.md) · [ZIP](Han51/Smoothing.zip) |
| [MO265431](MO265431/) · Random rotations | Counterexamples to three proposed estimates for the loss of radius. Almost-sure survival remains open. | [Paper](MO265431/Rounding.pdf) · [Checks](MO265431/VERIFICATION.md) · [ZIP](MO265431.zip) |
| [A065075](A065075/) · Cumulative digit sums | Almost every positive integer not divisible by three occurs. Every eligible value through 1,000,101 occurs. | [Paper](A065075/A065075.pdf) · [Checks](A065075/VERIFICATION.md) · [ZIP](A065075.zip) |
| [A332603](A332603/) · Square-free insertions | Survival and convergence together are equivalent to a legal insertion after a nonempty prefix at every reached word. | [Paper](A332603/TernaryInsertions.pdf) · [Checks](A332603/VERIFICATION.md) · [ZIP](A332603.zip) |
| [A335898](A335898/) · Booker–Alkan recursion | For every fixed positive integer $r$, the sequence attains $2^k+r$ for arbitrarily large $k$. | [Paper](A335898/A335898.pdf) · [Checks](A335898/VERIFICATION.md) · [ZIP](A335898.zip) |
| [A364201](A364201/) · Binary tape | A criterion for the occurrence of every finite word, displacement bounds and checks of 10,000 terms. | [Paper](A364201/BinarySums.pdf) · [Checks](A364201/VERIFICATION.md) · [ZIP](A364201.zip) |
| [A372030](A372030/) · Greedy ranks | A sufficient rank bound for coverage, with estimates relating inversions and growth. | [Paper](A372030/RanksAndInversions.pdf) · [Checks](A372030/VERIFICATION.md) · [ZIP](A372030.zip) |
| [A399907](A399907/) · Greedy array | The two row claims follow from one excess inequality per zero-based row starting at 40. | [Paper](A399907/MovingWindows.pdf) · [Checks](A399907/VERIFICATION.md) · [ZIP](A399907.zip) |
| [A401617](A401617/) · Digit runs | The longest run across all bases equals $k$ for infinitely many integers for each $k\ge3$. Lean covers $k\ge4$ and a computer-assisted proof covers $k=3$. | [Paper](A401617/A401617.pdf) · [Checks](A401617/VERIFICATION.md) · [ZIP](A401617.zip) |

<a name="formal-reductions-and-new-bounds"></a>
<a name="further-results-on-the-two-digit-problems"></a>

## Supplements and joint papers

Each ZIP covers the named edition. Its instructions list the required software and libraries.

| Related work | What the paper adds | Files |
|---|---|---|
| [A332603 · Markers](A332603/Markers/) | Conditional criteria for controlling insertions near cut 179. | [Paper](A332603/Markers/Marker179.pdf) · [ZIP](A332603/Markers.zip) |
| [A335898 · Scaled rises](A335898/ScaledRises/) | Odd scaled rises at every $2^k$ for $k\ge4$. | [Paper](A335898/ScaledRises/ScaledRises.pdf) · [ZIP](A335898/ScaledRises.zip) |
| [A372030 · Direct blockers](A372030/TerminalBounds/) | A proof of the analytic premise leaves two inputs to the coverage implication. | [Paper](A372030/TerminalBounds/DirectBlockers.pdf) · [ZIP](A372030/TerminalBounds.zip) |
| [A379603 and A382055 · Reductions](DigitReductions/) | Reductions for both problems and Lean maximality checks for the odd decimal lengths from 11 to 49. | [Paper](DigitReductions/DigitReductions.pdf) · [ZIP](DigitReductions.zip) |
| [A379603 and A382055 · Extensions](DigitExtensions/) | Decimal prefix restrictions and the pronic existence classification through base 51. Four witnesses still lack minimality proofs here. | [Paper](DigitExtensions/DigitExtensions.pdf) · [ZIP](DigitExtensions.zip) |

<a name="verification-environment"></a>

## Reproducing a result

Browse a problem directory online, or download its ZIP and [the checksum list](SHA256SUMS) from the same revision. Verify the SHA-256 of the ZIP before extracting it to a fresh directory. The [detailed notes](RESULTS.md) give exact ranges, prior work and the distinction between proof and computation. Earlier editions remain available in the Git history.
