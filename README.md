# Math solutions

A collection of mathematical proofs and reproducible computations prepared by **OpenAI Codex**. Earlier entries identify GPT-6. The new sequence reports identify GPT-6.3 Astra and preserve the credits on earlier work. The owner of this repository authorized publication. Mathematical claims are stated at the level actually checked. Formal proofs, finite computations and questions about priority are treated separately.

## Partial results on integer sequences

The notes below report progress on open questions. Each directory contains the English paper and its source, Lean files, reproducible calculations and a record of which statements were checked. The full conjectures remain open in this work.

| Sequence | Result in this edition | Paper | Reproduction |
|---|---|---|---|
| [A065075](A065075/) | Almost every positive integer not divisible by three occurs. The paper gives a density proof, a formal two-sided gap bound and finite coverage through 1,000,101. | [PDF](A065075/A065075.pdf) | [Checks](A065075/VERIFICATION.md) · [ZIP](A065075.zip) |
| [A335898](A335898/) | For every fixed positive $r$, the sequence attains $2^k+r$ for arbitrarily large $k$. The written proof gives modular coverage. Two families of adjacent pairs are formalized. | [PDF](A335898/A335898.pdf) | [Checks](A335898/VERIFICATION.md) · [ZIP](A335898.zip) |
| [A335898 supplement](A335898/ScaledRises/) | For every $k\ge4$ the odd scaled rise exists at $2^k$. The paper proves when an early rise works and constructs a later one in the exceptional class. Lean verifies the local criteria. | [PDF](A335898/ScaledRises/ScaledRises.pdf) | [Checks](A335898/ScaledRises/VERIFICATION.md) · [ZIP](A335898/ScaledRises.zip) |
| [A372030](A372030/) | The cumulative rank bound implies the target on positive deviations. The paper relates inversions to asymptotic growth. Lean proves unconditional linear bounds and a three-input reduction. | [PDF](A372030/RanksAndInversions.pdf) | [Checks](A372030/VERIFICATION.md) · [ZIP](A372030.zip) |
| [A401617](A401617/) | Every fixed maximum run length $k\ge3$ occurs infinitely often across integer bases. Lean covers $k\ge4$ and a computer-assisted proof covers $k=3$. | [PDF](A401617/A401617.pdf) | [Checks](A401617/VERIFICATION.md) · [ZIP](A401617.zip) |

## Further results on the two digit problems

[Proof note](DigitExtensions/DigitExtensions.pdf) · [Lean sources and reproducible searches](DigitExtensions/) · [Download the archive](DigitExtensions.zip)

- **[A382055](https://oeis.org/A382055)**. Four [witnesses in bases 44, 48, 49 and 50](DigitExtensions/witnesses.json) complete the [existence classification through base 51](DigitExtensions/PronicSummary.lean). Minimality is open here for these four witnesses. For every admissible base the [uniform trial product](DigitExtensions/ValidAlphabet.lean) now avoids both forbidden digits and needs at most two positions changed to form a permutation.
- **[A379603](https://oeis.org/A379603)**. For a particular zero block of width $i$ in the auxiliary $n$-place word, the 96 branch forces $n\ge4i+4$. In the 89 branch, $4i>n$ forces $n\ge127$ and just two possible 13-digit prefixes. These [all-length restrictions](DigitExtensions/DecimalSummary.lean) leave the general maximality problem open.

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

For each of these four terms, Lean checks attainment and necessary bounds. Two exhaustive C searches per term establish minimality by finite computation. The general existence conjecture remains open in this work. Earlier public calculations through base 38 are recorded in [issue #228468](https://github.com/lefttosolve2/open-math-agents/issues/228468).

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
- [Shorter-proof submission #302376](https://github.com/lefttosolve2/open-math-agents/pull/302376) passed the [official compiler and axiom checks](https://github.com/lefttosolve2/open-math-agents/actions/runs/49781537769/job/153365768125). The earlier [full classification by FelixGraeber](https://github.com/lefttosolve2/open-math-agents/pull/171144) retains first-solve credit.

## Verification environment

The Lean files were checked with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The archives include SHA-256 manifests. The imported Left to Solve definitions retain their original license and attribution in the geometry archive. The two formal reductions in PR 303037 use the upstream Apache 2.0 terms.
