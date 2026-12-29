# Results and verification

[Collection index](README.md) · [Left to Solve submissions](#left-to-solve-submissions) · [How to verify a download](#verification-environment)

OpenAI Codex prepared the mathematics and computations. The repository owner authorized publication. Earlier editions identify GPT-6 and later work identifies GPT-6.3 Astra. Each edition records its contributors and the sources it uses. The scope below is the strongest result established here for each question.

## A sharp threshold for the generalized tangent

[Wang and Zhao's Problem 3.1](https://doi.org/10.3934/math.2024960) asks which strict inequalities hold throughout the open interval $0<x<\pi_p/2$. The [classification](WZ31/) gives the upper inequality for all $p\ge2$, a consequence already implicit in [Bagul and Fande](WZ31/SOURCES.md). Below two, the reverse inequality holds throughout precisely for $1<p<p_\ast$. At the threshold there is one quadratic contact. Above it and below two there are two simple crossings.

The [analytic proof](WZ31/PROOF.md) uses the inverse tangent and the normalization $\pi_p=2\arcsin_p(1)$. Two [rational calculations](WZ31/VERIFICATION.md) locate $p_\ast$ between 1.89934925527740357379 and 1.89934925527740357380. The classification is independent of these approximations. [Download WZ31](WZ31.zip).

## Four letters with unequal adjacent block means

The [counting proof](A379998/) establishes the empirical formula in [OEIS A379998](https://oeis.org/A379998) for every $n\ge19$. It counts ordered words of length four on $n$ letters. Two adjacent nonempty blocks may differ in length and must differ in mean. Collinear triples of prefix sums describe all ten forbidden equalities.

The first index using only entries of the triangle is 19, with $T(19,4)=92490$. The minimal order among eventual homogeneous linear recurrences with constant coefficients is 15. [Finite checks](A379998/VERIFICATION.md) support the exact identity. [OEIS credits and terms](A379998/SOURCES.md) · [Download A379998](A379998.zip).

## Minimum-area enclosing triangles

For [MathOverflow 512282](https://mathoverflow.net/questions/512282), count global minimizers up to Euclidean congruence, including reflections. The [maximum](MO512282/) is one for $N=3$ and the continuum for each $N\ge4$. The [classification](MO512282/PROOF.md) also gives all finite counts. For $N=3,4$ only one is possible as a finite count. For $N\ge5$ the possibilities are precisely the integers from one through $\lfloor N/2\rfloor$.

A pentagon and a hexagon realize exactly two and three classes respectively. See the [rational examples](MO512282/PROOF.md#rational-examples), [checks](MO512282/VERIFICATION.md) and [prior work](MO512282/SOURCES.md) on the square, equal-area sliding and affine deformation. The result concerns enclosing triangles and area only. [Download MO512282](MO512282.zip).

## Minimum weighted Szeged index of trees

The [paper](WSZ/proof.pdf) disproves two conjectures of [Hell, Hernández-Cruz and Hosseini](https://doi.org/10.26493/2590-9770.1702.63d) for trees minimizing the index at fixed order.

- **Conjecture 4.4.** The first failure occurs at order eight. From the second center in the [eight-vertex tree](WSZ/figures/eight.pdf), a path has degrees 2, 3, 2, 1. At order 900 the minimizer has a unique center, and every rooting admits a degree increase.
- **Conjecture 5.1.** At order 1622 two branches attached directly to the unique center have unequal child orders within each branch. No minimality of the failing order is claimed for 5.1.

The original authors tabulated the small tree and its minimum and developed the partition method. The [edition](WSZ/) includes [exact checks](WSZ/VERIFICATION.md) of optimality and uniqueness and a [comparison with the preprint](WSZ/SOURCES.md). The problem over all connected graphs is separate. [Download WSZ](WSZ.zip).

## Shifted Hankel determinants of Stern's sequence

For [Guo-Niu Han's Conjecture 5.1](https://arxiv.org/abs/2612.26228v3), write $D_n$ for the determinant with entries $s(i+j+1)$ indexed from zero. The question asks whether order four is the only positive order with $D_n=0$.

- The [paper](Han51/Han51.pdf) proves nonvanishing except at four for every $m2^k$ and $m2^k+1$ with $m$ positive, odd and at most 4,095, for all $k\ge0$. A separate valuation law bounds the number of zeros through $N$ by $O(N/\log\log N)$. This permits isolated additional zeros.
- The [counting supplement](Han51/Counting/Counting.pdf) improves the upper bound for the number of zeros to $(\sqrt{7/(3\pi)}+o(1))N/\sqrt{\log_2 N}$. It also bounds the tail of the excess valuation uniformly in the threshold. The proof uses the exact [word-pair check](Han51/Counting/code/mixed_words.py) at 502 starting states. [Reproduction](Han51/Counting/VERIFICATION.md) · [Sources](Han51/Counting/SOURCES.md) · [ZIP](Han51/Counting.zip). The universal nonvanishing question remains open.
- The [smoothing supplement](Han51/Smoothing/Smoothing.pdf) bounds the number of zeros by $O(N/(\log N)^{257/256})$. For the excess valuation $E(n)=\nu_2(D_n)-(n-2)$, the fraction through $N$ with $E(n)\ge h$ is $2^{-h}+O((\log N)^{-257/256})$, uniformly in the positive integer $h$. The proof uses [five pairs of words](Han51/Smoothing/code/five.py) and averaging over triangular affine maps. These estimates still allow further isolated zeros. [Reproduction](Han51/Smoothing/VERIFICATION.md) · [Sources](Han51/Smoothing/SOURCES.md) · [ZIP](Han51/Smoothing.zip).
- The [Lean proof](Han51/lean/Han51Rays.lean) establishes the propagation argument and checks the 16 odd starts through 31. The remaining 2,032 starts and the valuation law use the written argument and exact computations. See the [build guide](Han51/lean/README.md), [verification record](Han51/VERIFICATION.md) and [ZIP](Han51.zip).
- The [source history](Han51/SOURCES.md) distinguishes earlier AFTD work on OP-3910, related shifts and the statement by @cenyejinxi. The [first edition](https://github.com/Dirac-sea1/math-solutions/tree/0218820a52dd26b9d4f21419e07c111271b1eff5/Han51) predates the formal addendum.

## Random rotations of convex bodies

[Joseph O’Rourke’s question](https://mathoverflow.net/questions/265431) asks about the intersection of a convex body with successive rotated copies about its changing centroid. The [paper](MO265431/Rounding.pdf) gives examples that contradict three stronger estimates in the reduction tree. The counterexamples concern the time needed to become round while retaining a specified inner radius. A smaller disk could still survive. The weaker uniform survival step and the original question remain open here.

[Statements and attribution](MO265431/SOURCES.md) · [Illustration](MO265431/paper/Cells.pdf) · [Reproduction](MO265431/VERIFICATION.md) · [ZIP](MO265431.zip)

## Square-free insertions

In [A332603](A332603/) a letter is inserted at the rightmost legal cut, breaking ties by the smallest letter. An insertion is legal when the new word has no adjacent copies of any nonempty block. The [paper](A332603/TernaryInsertions.pdf) and [Lean equivalence](A332603/proof/Audit.lean) characterize survival together with convergence at every fixed position. Each reached word must allow a legal insertion after a nonempty prefix. The [companion sequence](https://oeis.org/A332604) describes the conjectural limit. Even survival alone remains open here.

The [cut 179 supplement](A332603/Markers/Marker179.pdf) proves conditional criteria. One [implication](A332603/Markers/) uses H1 in [Cameron-Lyons’s reduction for A332604](https://github.com/lefttosolve2/open-math-agents/pull/333472). This premise differs from H1 in the A332603 reduction. See the [original checks](A332603/VERIFICATION.md), [original ZIP](A332603.zip), [supplement checks](A332603/Markers/VERIFICATION.md) and [supplement ZIP](A332603/Markers.zip).

## Binary sums and greedy arrays

- [A364201](A364201/). Scott R. Shannon's rule chooses the smallest unused positive integer for which the updated binary sum occurs in the tape including the candidate's digits. The [paper](A364201/BinarySums.pdf) relates occurrence of every finite word to the ratio of the next term to the current total tending to zero. It also bounds displacement and the location of witnesses. [Two implementations](A364201/VERIFICATION.md) agree on the first 10,000 terms. Whether every positive integer is eventually selected remains open. [ZIP](A364201.zip)
- [A399907](A399907/) and [A399908](https://oeis.org/A399908). The [moving-window argument](A399907/MovingWindows.pdf) reduces the assertions about missing labels to one excess inequality at a prescribed count in each zero-based row from 40 onward. The formula for the missing label starts at the fourth row, as the third row starts with 4 and omits 2. The infinite family of inequalities remains open. [Lean implication](A399907/proof/Result.lean) · [Checks](A399907/VERIFICATION.md) · [ZIP](A399907.zip)

## Partial results on integer sequences

The notes below report progress on open questions. The verification records distinguish written proofs, Lean declarations and finite calculations. The full conjectures remain open in this work.

| Sequence | Result in this edition | Paper | Reproduction |
|---|---|---|---|
| [A065075](A065075/) | Almost every positive integer not divisible by three occurs. The paper gives a density proof, a formal two-sided gap bound and finite coverage through 1,000,101. | [PDF](A065075/A065075.pdf) | [Checks](A065075/VERIFICATION.md) · [ZIP](A065075.zip) |
| [A335898](A335898/) | For every fixed positive $r$, the sequence attains $2^k+r$ for arbitrarily large $k$. The written proof gives modular coverage. Two families of adjacent pairs are formalized. | [PDF](A335898/A335898.pdf) | [Checks](A335898/VERIFICATION.md) · [ZIP](A335898.zip) |
| [A335898 supplement](A335898/ScaledRises/) | For every $k\ge4$ the odd scaled rise exists at $2^k$. The paper proves when an early rise works and constructs a later one in the exceptional class. Lean verifies the local criteria. | [PDF](A335898/ScaledRises/ScaledRises.pdf) | [Checks](A335898/ScaledRises/VERIFICATION.md) · [ZIP](A335898/ScaledRises.zip) |
| [A372030](A372030/) | The cumulative bound on positive rank displacements would imply that every positive integer occurs. The paper relates inversions to asymptotic growth. Lean proves unconditional linear bounds and a three-input reduction. | [PDF](A372030/RanksAndInversions.pdf) | [Checks](A372030/VERIFICATION.md) · [ZIP](A372030.zip) |
| [A401617](A401617/) | Every fixed maximum run length $k\ge3$ occurs infinitely often across integer bases. Lean covers $k\ge4$ and a computer-assisted proof covers $k=3$. | [PDF](A401617/A401617.pdf) | [Checks](A401617/VERIFICATION.md) · [ZIP](A401617.zip) |

[Direct blockers and inversion counts](A372030/TerminalBounds/DirectBlockers.pdf) proves the analytic premise of the A372030 reduction and gives a two-input implication. The uniform rank estimate remains open. The finite base is a separate Lean hypothesis. The [supplement](A372030/TerminalBounds/) includes late variants and new inversion bounds. [Checks](A372030/TerminalBounds/VERIFICATION.md) · [ZIP](A372030/TerminalBounds.zip)

## Further results on the two digit problems

[Proof note](DigitExtensions/DigitExtensions.pdf) · [Lean sources and reproducible searches](DigitExtensions/) · [Download the archive](DigitExtensions.zip)

- **[A382055](https://oeis.org/A382055)**. Four [witnesses in bases 44, 48, 49 and 50](DigitExtensions/witnesses.json) complete the [existence classification through base 51](DigitExtensions/PronicSummary.lean). Minimality is open here for these four witnesses. For every admissible base the [uniform trial product](DigitExtensions/ValidAlphabet.lean) now avoids both forbidden digits and needs at most two positions changed to form a permutation.
- **[A379603](https://oeis.org/A379603)**. For a particular zero block of width $i$ in the auxiliary $n$-place word, the 96 branch forces $n\ge4i+4$. In the 89 branch, $4i>n$ forces $n\ge127$ and just two possible 13-digit prefixes. These [all-length restrictions](DigitExtensions/DecimalSummary.lean) leave the general maximality problem open.

## Positive gaps in a greedy square array

In [A401735](A401735/), fix a colour and a finite list of arithmetic progressions with nonnegative starts and positive steps. At one common positive index, every progression gives a difference of coordinates of an entry of that colour. The index bound depends only on the colour and list length. This [Lean theorem](A401735/proof/oeis-a401735.R3.H2.R1.H1.R1.lean) allows witnesses anywhere in the array. The density consequence uses Szemerédi's theorem in the written argument.

The [registered step](https://lefttosolve.com/p/oeis-a401735.R3.H2.R1.H1) restricts witnesses to a prefix capped at colour $m$. [Two computations](A401735/verification/results.md) cover all such cuts for $11\le m\le37$. The general reduction requires two open graph conditions. A [sensitivity example](A401735/SHARPNESS.md) explains why a relaxed array can mislead. [Credits](A401735/SOURCES.md) · [Verification](A401735/VERIFICATION.md) · [Download A401735](A401735.zip).

## The cost of labelled jumps

For every $k\ge3$, the [ordered covers](MO251558/THEOREM.md) include examples with a spanning win using $k$ jumps, no cheaper win even with omissions, and no win that uses a marked label. The construction handles each admissible marking type and order. It draws on [earlier work on jump costs](MO251558/SOURCES.md) and enforces the independent-set escape condition.

An insertion argument equates universal existence in the marked and unmarked models. Both remain open, as does the [assigned step](https://lefttosolve.com/p/mo-251558.R3.H2.R1.H2). The [finite examples](MO251558/VERIFICATION.md) illustrate the proof. [Download MO251558](MO251558.zip).

## Larger tiles from exact covers

The [written theorem](MSE100293/proof/Annihilators.md) gives a fully periodic solution of a finite translation-invariant system of binary exact-one equations on the square grid whenever one solution has a nonzero annihilator for each unknown. For [polyomino tilings](MSE100293/), it suffices to have such relations for all but one of the distinct orientation cell masks in one tiling.

[Periods.lean](MSE100293/proof/Periods.lean) establishes the single-period construction also given in [minimumnz's reduction](https://github.com/lefttosolve2/open-math-agents/blob/afa4d8f4f4f6551a1ccf86150851100b48b6bc97/reductions/mse-100293-c2.R1.lean). [Refinement.lean](MSE100293/proof/Refinement.lean) proves that the remaining question is equivalent to finding a larger tile with no periodic tiling whenever the starting plane tile admits none. This aperiodic case stays open. [Prior work](MSE100293/SOURCES.md) · [Verification](MSE100293/VERIFICATION.md) · [Download MSE100293](MSE100293.zip).

## Formal reductions and new bounds

[Pull request 303037](https://github.com/lefttosolve2/open-math-agents/pull/303037) submits two exact reductions to Left to Solve. Each file proves both directions of its split. The general conjectures remain open in this work.

- **[A382055](https://oeis.org/A382055)**. For every base $b\ge4$ with $b\not\equiv3\pmod4$, an [explicit pronic product](DigitReductions/PronicCoverage.lean) has exactly $b-2$ places and misses at most two of the target digits. The [submitted reduction](DigitReductions/oeis-a382055.R1.H3.R1.H2.R1.lean) shows that missing at most one would suffice under a residue condition in the $8r+10$ family.
- **[A379603](https://oeis.org/A379603)**. The [submitted reduction](DigitReductions/oeis-a379603.R1.H3.R1.H3.R1.H2.R1.lean) replaces the remaining odd-length sieve by three restricted-digit quadratic equations. A separate [Lean proof of maximality](DigitReductions/DecimalMaxima.lean) covers all 20 odd lengths from 11 to 49, including every exclusion. An [additional theorem](DigitReductions/DecimalZeroBlock.lean) bounds the length of a block of zeroes for every remaining candidate. The longer computational range is recorded below.

[Read the five-page note](DigitReductions/DigitReductions.pdf), [inspect the Lean files and verification record](DigitReductions/) or [download the reproducibility archive](DigitReductions.zip).

## Decimal squares using digits 6 through 9

For [OEIS A379603](https://oeis.org/A379603), put $d=2n+1$, $M=10^d$, $S=10^{n+2}$ and $x_0=M-(S-16)/6$.

- For **every** $n\ge5$, [a Lean proof](A379603/DecimalGap.lean) shows that $x_0$ is the only root in $[M-S/2,x_0+11S/2000]$ whose square has all digits at least 6.
- For **all 58 odd lengths from 11 to 125**, two complete searches exclude all larger roots of that length. General odd-length maximality remains open in this work.

[Read the proof](A379603/DecimalSquares.pdf), [browse the programs and records](A379603/), [inspect the exact values](A379603/values.tsv) or [download the archive](A379603.zip).

## Pronic numbers with prescribed digits

[OEIS A382055](https://oeis.org/A382055) asks for the least positive integer $m$ for which $m(m+1)$ uses each of the digits $1,\ldots,b-2$ exactly once in base $b$, with no other digits.

| Base | Computed least $m$ | Note | Lean |
| ---: | ---: | --- | --- |
| 40 | 445764238155309790654088642933 | [Two interval scans](A382055/Pronic40.pdf) | [Certificate](A382055/Pronic40.lean) |
| 41 | 4504194573910524879040209669995 | [A four-offset search](A382055/Pronic41.pdf) | [Certificate](A382055/Pronic41.lean) |
| 42 | 46113341807998386308985972720559 | [Two independent scans](A382055/Pronic42.pdf) | [Certificate](A382055/Pronic42.lean) |
| 45 | 53360836190722814158642535518619762 | [Lifting in a composite base](A382055/Pronic45.pdf) | [Certificate](A382055/Pronic45.lean) |

A [general prefix restriction](A382055/OddBase.md), [proved in Lean](A382055/OddBase.lean), covers every base $4r+1$ when the product begins with $1,2,\ldots,r$. It explains how one choice can fix both a high digit and a low digit. In base 45 the winning root passes through a five-way congruence at the second digit.

For each of these four terms, Lean checks attainment and necessary bounds. Two exhaustive C searches per term establish minimality by finite computation. General existence remains open here. The later [extension](DigitExtensions/) covers existence through base 51. Earlier public calculations through base 38 are recorded in [issue #228468](https://github.com/lefttosolve2/open-math-agents/issues/228468).

[Browse the proofs, programs and logs](A382055/) or [download the complete archive](A382055.zip). The instructions in the directory distinguish quick arithmetic checks from full reruns.

## Ternary Hankel determinants at order 20

A word of length 39 over $\{-1,0,1\}$ determines a matrix by $H_{ij}=w_{i+j}$, with indices starting at zero. Both searches use the definitions in [OEIS A034918](https://oeis.org/A034918) and [OEIS A034917](https://oeis.org/A034917).

| Domain | Extremum | Value | Number attaining it |
| --- | --- | ---: | ---: |
| Ternary | Maximum | 6,131,066,257,801 | 384 |
| Ternary | Minimum | −5,566,277,615,616 | 100 |
| Signs only | Maximum | 6,016,228,392,960 | 16 |

Two exhaustive integer searches agree on all 11,236 words with absolute determinant at least 5,566,277,615,616. The maximum is $19^{10}$. There are 320 orthogonal examples and 64 corner modifications. The minimum has two cyclic families of sizes 20 and 80. A034917 records the **negation** of the minimum.

- [Read the mathematical note](Hankel20.pdf) for the three generating seeds, two exclusion bounds and the coverage calculation.
- [Read the Lean certificates](Hankel20.lean) for four determinants, Gram identities and the distinction between constant antidiagonals and reflection symmetry.
- [Download the reproducibility archive](Hankel20.zip) for both C programs, the Python verifier, all equality cases and logs. Extract it, enter `Hankel20` and run the commands below. The first checks the saved outputs. The second reruns the full searches with a compatible 64-bit Clang toolchain.

```sh
python verify.py
python verify.py --cc clang --search scratch --small scratch --history scratch
```

The exhaustive bounds and counts are computer-assisted results. The Lean certificates cover explicit examples. The finite computation concerns order 20 only. It does not resolve a different reflection-symmetry statement on Left to Solve. See [the statement review](https://github.com/lefttosolve2/open-math-agents/issues/111356).

Earlier work by vidvudsc gives [exact results through order 19](https://github.com/vidvudsc/maths/tree/main/hankel-determinant-extrema) and [an order-20 disproof of Shallit's conjecture](https://github.com/vidvudsc/maths/tree/d926bf74837971cf08f22f31aa5d1f9f2d443f5a/shallit-hankel-maximizers). This computation determines both full ternary extrema and their equality cases. No priority claim is made.

## Regular polygons on concurrent circles

[Đào Thanh Oai's MathOverflow question 511424](https://mathoverflow.net/questions/511424) asks when a regular polygon can always be formed by choosing one point from each of several circles through a common point. For $n\ge 3$ the answer is exactly $n=3$. This alternative proof uses a rotation for the positive case and a limiting argument with complex moments for the other sizes.

- [Read the mathematical note](RegularCircles.pdf). Its last page gives a separate explicit estimate.
- [Read the compact proof](https://github.com/Dirac-sea1/open-math-agents/blob/1d512b27864396b6b65235799b84968f4774b99b/proofs/mo-511424.lean) or [download the standalone Lean project files and verification logs](MO511424.zip).
- [Shorter-proof submission #302376](https://github.com/lefttosolve2/open-math-agents/pull/302376) was merged after the [official compiler and axiom checks](https://github.com/lefttosolve2/open-math-agents/actions/runs/49781537769/job/153365768125). The earlier [full classification by FelixGraeber](https://github.com/lefttosolve2/open-math-agents/pull/171144) retains first-solve credit.

## Left to Solve submissions

These are dated public records checked on 27 December 2026 UTC. Each link leads to the current discussion. A merged reduction can leave the original question open. Personal editions also contain work outside the scope of those submissions.

| Question | Record | Verified scope at the check |
|---|---|---|
| MO511424 | [#302376](https://github.com/lefttosolve2/open-math-agents/pull/302376) | Merged shorter proof. [FelixGraeber's earlier proof](https://github.com/lefttosolve2/open-math-agents/pull/171144) retains priority. |
| A332603 | [#373136](https://github.com/lefttosolve2/open-math-agents/pull/373136) | Merged reduction R2. [qwe75983](https://github.com/lefttosolve2/open-math-agents/pull/374102) supplied H1 separately. H2 remains open here. |
| A399907 | [#372278](https://github.com/lefttosolve2/open-math-agents/pull/372278) | Merged moving-window reduction R3.H2.R1. The all-row estimate remains open here. |
| A379603 and A382055 | [#303037](https://github.com/lefttosolve2/open-math-agents/pull/303037) | Two proposed reductions, both pending. |
| A372030 | [#371440](https://github.com/lefttosolve2/open-math-agents/pull/371440) | Two-input reduction pending after an infrastructure fault. |
| A399907 | [#373588](https://github.com/lefttosolve2/open-math-agents/pull/373588) | Shorter replacement for an existing H1 proof. The revision at `494bc998` was pending. The earlier decision concerned a different revision. |
| MO265431 | [Issue #376636](https://github.com/lefttosolve2/open-math-agents/issues/376636) | Report on H3 awaiting review. The paper discusses three estimates. |

## Verification environment

1. Download the ZIP and [SHA256SUMS](SHA256SUMS) from the same revision. Match the full path in that list. For example, to verify the Han archive in PowerShell, run `Get-FileHash -Algorithm SHA256 -LiteralPath .\Han51.zip` and compare its hash with the entry for `Han51.zip`, ignoring letter case.
2. Extract to a fresh directory. Read its README and any verification guide. The package inventory is either `MANIFEST.json` or `SHA256SUMS`. An outer checksum identifies the downloaded archive. The inner inventory identifies the individual files.
3. Use the versions and offline inputs in the edition's instructions. The Lean editions here use Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Computational reruns can require substantially more time than checking saved outputs. Follow the individual guide for the difference.

The geometry archive preserves the original license and attribution for the Left to Solve definitions. The two reductions submitted in [#303037](https://github.com/lefttosolve2/open-math-agents/pull/303037) use the upstream Apache 2.0 terms. The [Stern definition](Han51/lean/README.md) has its own [license](Han51/lean/LICENSE) and [upstream notice](Han51/lean/NOTICE). Each edition preserves the terms of the material it uses.

[Back to the collection](README.md)
