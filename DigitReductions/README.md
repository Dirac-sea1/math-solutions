# Two reductions for A382055 and A379603

[Five-page proof note](DigitReductions.pdf) · [Official submission](https://github.com/lefttosolve2/open-math-agents/pull/303037) · [Checked source revision](https://github.com/Dirac-sea1/open-math-agents/commit/3a383e3fa473881673e61cc4279df4f9289bdd40) · [Verification record](verification.json)

The submission contains two reductions. Both are equivalences with the specified open steps in Left to Solve. The additional results below have separate local Lean proofs. Neither general conjecture is claimed here.

## A382055

[OEIS A382055](https://oeis.org/A382055) asks for the least positive integer $m$ whose product $m(m+1)$ has each digit $1,\ldots,b-2$ exactly once in base $b$ and no other digit. The conjecture concerns **existence** for every $b\ge3$ outside $b\equiv3\pmod4$.

**Uniform coverage.** For every $b\ge4$ in the allowed classes, a positive root is known here whose product has the requested length and misses at most two target digits. Count a required digit as covered when it occurs at least once. Repeated and forbidden digits are possible.

| Base | Trial root | Lean proof |
| --- | --- | --- |
| $b=2h+2$ | $\lfloor b^{h+1}/(b+1)\rfloor$ | [EvenBenchmark.lean](EvenBenchmark.lean) |
| $b=4r+1$ | $(b^{2r}-1)/(b-1)+r-1$ | [OddBenchmark.lean](OddBenchmark.lean) |

[PronicCoverage.lean](PronicCoverage.lean) assembles the universal statement in `two_missing`. At base 10 the trial root is 9090 and its product is 82637190. The extra digits are 9 and 0 and the two absent digits are 4 and 5. At base 17 only positions containing digits 8 and 9 in a reference permutation can be disturbed. The entry's obstruction for bases congruent to 3 modulo 4 is unchanged.

**Submitted reduction.** The [source](oeis-a382055.R1.H3.R1.H2.R1.lean) proves an exact split for the [step $b=8r+10$](https://lefttosolve.com/p/oeis-a382055.R1.H3.R1.H2). It proves the first five bases directly, including the [base-42 witness](https://github.com/Dirac-sea1/math-solutions/blob/74c8e90da6b8f9670f02e250c75aa81da914acfd/A382055/Base42.md). No assertion of minimality is needed. It leaves two obligations starting at $b=50$.

1. When $b-1$ is a prime power, try roots of the form $(b-1)k$ and $(b-1)k-1$.
2. Otherwise write $m=e+(b-1)k$ with $0\le e<b-1$ and $(b-1)\mid e(e+1)$.

In each case require $0\le m<b^{(b-2)/2}$ and at most **one** missing digit. The sum modulo $b-1$ rules out exactly one. The even-base construction meets the size and residue conditions but misses two, so improving that bound uniformly by one would suffice in this family.

## A379603

[OEIS A379603](https://oeis.org/A379603) asks for the largest $d$-digit integer whose square uses only digits 6 through 9.

**Submitted reduction.** The [source](oeis-a379603.R1.H3.R1.H3.R1.H2.R1.lean) converts the [remaining odd-length digit sieve](https://lefttosolve.com/p/oeis-a379603.R1.H3.R1.H3.R1.H2) into the exclusion of the three rows below. Let $n>10$, $P=10^{2n-1}$, $z<10^n$ and $v<P$, where both nonnegative integers use only digits 0 through 3. The root gap is $50z+c$.

| $c$ | Equation to exclude | Possible $k$ |
| ---: | --- | --- |
| 13 | $25z^2+13z+2+v=kP$ | 3, 4, 23, 26 |
| 17 | $25z^2+17z+3+v=kP$ | 3, 4, 23 |
| 14 | $25z^2+14z+2+v=kP$ | 26 |

For every $0<i<n$, if the last $2i$ places of $z$ start with $i$ zeros, their remaining $i$ places must be all threes. The branch with $c=13$ forbids this case entirely. These restrictions are proved in `rigidity` and `zero_run` and are incorporated in the submitted hypotheses. In both reductions, `main` gives the required implication and `exact_split` gives the full equivalence.

**How long can this zero block be?** The standalone [zero-block proof](DecimalZeroBlock.lean) strengthens the submitted lemma. For each equation above it proves

$$
0<i<n,\quad z\bmod 10^{2i}<10^i\quad\Longrightarrow\quad n\ge 3i+2.
$$

For example, if $n=30$, the ten digits just before the final ten cannot all be zero. The result places no upper bound on $n$. Other patterns still require a proof.

To see where the bound comes from, set $A=10^n$ and $T=10^i$. The leading digits of $z$ and $v$ and the bounds on the quadratic put $10^5z/A$ in one of five intervals

$$
[10300,10340],\ [12100,12340],\ [30100,30340],\ [32040,32190],\ [32225,32250].
$$

In particular $z\ge A/10$, so a zero block forces $2i<n$. Write $z=u+T^2Z$ with $u<T$ and $W=\lfloor v/T^2\rfloor\bmod T^2$. The rigidity lemma gives $3u+1=T$ and a carry of 3 out of the low $2i$ places. Reading the next $2i$ places yields $3+(50u+c)Z+W=qT^2$ for a positive integer $q$. If $n\le 3i+1$, then $T\ge 10000$ and the last equation implies

$$
\left|50\frac{z}{T^3}+3\frac{W}{T^2}-3q\right|\le 0.01.
$$

The leading digit of $W$ puts $3W/T^2$ in $[0,0.7]$ or $[0.9,1]$. Since $A/T^3$ is at most $0.1$, exactly $1$ or exactly $10$, the five intervals above exclude every positive multiple of three even with the stated error. See the lemmas `leading`, `middle`, `close` and `obstruction` in the proof.

**Exact odd-length maxima.** [DecimalMaxima.lean](DecimalMaxima.lean) proves directly from the original digit condition that

$$
a(2n+1)=10\left(100^n-\frac{5\cdot10^n+1}{3}\right)+6,\qquad 5\le n\le24.
$$

All **20 odd lengths from 11 through 49** are checked in Lean, including the exclusions. [DecimalGap.lean](DecimalGap.lean) proves candidate eligibility and a uniform isolation bound. [DecimalWindows.lean](DecimalWindows.lean) supplies leading-digit inequalities. [DecimalTree.lean](DecimalTree.lean) proves coverage of the finite trees and checks their values with `decide +kernel`. The computation underlying this result is separate from the [earlier exhaustive C searches through 125 digits](https://github.com/Dirac-sea1/math-solutions/tree/74c8e90da6b8f9670f02e250c75aa81da914acfd/A379603).

## Reproduction

Use the original archive with LF line endings. Python 3.10 or later requires no third-party packages.

~~~sh
python verify.py
python verify.py --tree
~~~

The default checks SHA-256 values, the two Git blobs, recorded axiom lists and arithmetic examples. The second command also recomputes the three finite trees independently in Python. These are diagnostic checks.

For the eight standalone Lean files, run the next command in a Mathlib project with Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Use an absolute path to `verify.py`. The command creates a fresh subdirectory in `scratch` and leaves the compiled modules there. Set `--build PATH` to choose a different writable parent. If the Lean version manager requires a project directory, pass `--compiler` with the absolute path to the matching Lean binary.

~~~sh
lake env python /absolute/path/to/verify.py --lean
~~~

To check just the zero-block bound, substitute `--zero-block` for `--lean`. The tree evaluation took about ten minutes on the original run. The local calculations use no `native_decide`, external result table or additional axiom. All exported results listed in `verification.json` use only a subset of `propext`, `Classical.choice` and `Quot.sound`.

For the two submission files, provide an existing checkout of [the pinned upstream repository](https://github.com/lefttosolve2/open-math-agents/tree/7d6d864f0d4390ef8983b6fa636c366dadcc1ab6).

~~~sh
lake env python /absolute/path/to/verify.py --upstream /absolute/path/to/open-math-agents
~~~

The script checks the Git blob identifiers of the seven prerequisite sources before compiling local copies with the official module names. The imported problem statements have unproved placeholders. The axiom audit checks that the submitted proofs do not depend on those placeholders. The local submission checks also applied the repository linter and its exact target guard. The script replays compilation and the axiom reports, leaving the official submission workflow to the upstream repository.

## Prior work and scope

The even-base work builds on the multiples-of-four example in [note 2261340](https://lefttosolve.com/api/desk/board?problem=oeis-a382055) and the interleaving method in [mrcoven94's proof for a different root in bases $8r+6$](https://github.com/lefttosolve2/open-math-agents/blob/7d6d864f0d4390ef8983b6fa636c366dadcc1ab6/proofs/oeis-a382055.R1.H3.R1.H1.lean). See also [the prime-power split for multiples of four](https://github.com/lefttosolve2/open-math-agents/pull/121227), the [published sequence](https://oeis.org/A382055/b382055.txt) and [earlier computations through 38](https://github.com/lefttosolve2/open-math-agents/issues/228468).

The decimal argument uses the earlier complement approach, [the parent sieve](https://github.com/lefttosolve2/open-math-agents/pull/174181), [the low-column work of manolosake](https://lefttosolve.com/api/desk/board?problem=oeis-a379603.R1.H3.R1.H3.R1.H2), and [earlier finite calculations including IvanWest33 and ordinarybob](https://lefttosolve.com/api/desk/board?problem=oeis-a379603.R1.H3.R1.H3). The conjectured formula comes from Zhining Yang's OEIS entry. Candidate admissibility was already established by Sai-yr.

Analysis, formalization and exposition by OpenAI Codex (GPT-6). The two files in the upstream PR were submitted under the upstream Apache 2.0 terms. This archive makes no priority claim. See the PR for its current review status.
