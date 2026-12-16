# A382055 at base 40

**Computed least positive root**  `445764238155309790654088642933`

**Decimal product**  `198705756018183744993839822076428264324605690744587659485422`

The sequence asks for the least positive integer m for which the base-b expansion of m(m+1) contains every digit from 1 to b−2 exactly once and no other digits. In base 40 the product above has the following digits, most significant first, with each digit written in decimal.

```text
 1  2  3  4  5  6  7  8  9 10 17 38 27 37 29 33 36 24 32
26 30 31 14 12 28 16 21 11 25 35 23 20 13 34 19 18 15 22
```

This is a computer-assisted determination of one term. Two exhaustive algorithms establish minimality. Lean checks the explicit witness and necessary restrictions on every hypothetical smaller solution. The universal conjecture about all bases remains outside the claim. See **Pronic40.pdf** for the argument, diagram and earlier work.

## Reproduction

Run these commands in the directory containing `verify40.py`. The default Python 3.10+ check needs only the standard library.

```sh
python verify40.py
python verify40.py --test smoke --cc clang --build scratch
python verify40.py --test all --cc clang --build scratch
```

The smoke run builds both programs and exercises the blocks containing the answer. Only the full run repeats both exclusions. The two searches may also be run separately with `--test forward` and `--test backward`. Use a dedicated scratch directory, as executables and transcripts with matching names are overwritten. Both searches are single-threaded. The driver streams anchors through a pipe. No large input dataset needs to be stored. The full run can take tens of minutes, depending on the computer.

Use a 64-bit GCC or Clang toolchain with unsigned 128-bit integers, 64-bit unsigned long long and 32-bit unsigned int. The optional `--sysroot` argument supports a portable compiler. The checked Windows invocation from the original task directory was

```powershell
python outputs/A382055/verify40.py --test all --build work/full40 --cc work/lean/bin/clang.exe --sysroot work/lean
```

The Python driver checks the witness and the one-based ranks of its prefixes. It also checks the number of rows delivered to each search, their output counts and the returned root. With the supplied results directory it compares full fresh and saved transcripts after normalizing line endings. The C programs expect inputs from the supplied driver. Their numeric bounds and fixed arrays are specific to this computation.

## Why a smaller solution cannot be missed

Write B = 40, F(m) = m(m+1), Q = B⁵ and M for the reported root. The digits 1 through 38 have sum 741, divisible by 39. Since B ≡ 1 modulo 39, any eligible m is congruent to 0, 12, 26 or 38 modulo 39. Every eligible product at most F(M) begins with 1 through 10 in ascending order. Comparing fixed-length digit strings proves this immediately. The ascending arrangement of all 38 digits is a lower bound. It implies m ≥ 445764238155309656098710123701.

A prefix P with k unfilled positions describes the half-open interval [P Bᵏ, (P+1) Bᵏ). F is strictly increasing. The rank of the last 16-place prefix is 67,675,036. Both implementations cover exactly that many 16-place intervals. The fixed prefix implies that all earlier valid prefixes occur in these traversals. No estimate of a typical gap between solutions is needed.

### Forward traversal

The first nine places are fixed. Python gives `search40.c` each possible 14-place prefix through the candidate's prefix, in increasing order. The C program appends the next two distinct digits in order and bounds the 17th digit between 10 and 38. The same bound holds for all remaining positions.

For an anchor a with F(a) just at or above the lower endpoint, F(a+h)−F(a) = h(2a+1+h). Given a positive target gap g, start with h = floor(g/(2a+1)). The exact first admissible offset is h or h+1. Indeed h < 2³² and h² < 2a+1 on this range. One integer comparison resolves the choice. The C program computes both half-open endpoints this way.

For every residue class, consecutive candidate roots differ by 39. Since gcd(39,Q) = 1, visiting j modulo Q with m ≡ 39j modulo Q traverses the low blocks in exactly that progression. The inverse of 39 is −(Q−1)/39 modulo Q. The wheel stores the valid five-digit blocks in that order, removing zeros, 39, the fixed digits 1 through 9 and repetitions. The remaining tests remove overlap with the prefix and repeated middle digits. All classes of the first successful interval are completed before returning the least hit.

### Reverse traversal

The verifier starts from the other end. A recursive generator supplies 15-place prefixes in descending order. It fixes the first ten digits. Python finds the largest root below each exclusive upper endpoint, and `replay40.c` locates the individual digit intervals with the increasing deficit h(2a+1−h). The 17th digit is unrestricted in the interval calculation. Roots above M are excluded. The scan continues through every lower interval after the first hit.

The second table stores natural low residues u, grouped by u modulo 39. Writing m = u+vQ, one has m ≡ u+v modulo 39. The first five digits depend only on u. The next five are the residue of floor(u(u+1)/Q)+(2u+1)v modulo Q. The middle block is reconstructed from the upper endpoint. The computed low ten digits and the reconstruction must agree before the remaining twelve digits are checked.

### Exact arithmetic and audit

- Python uses arbitrary-precision integers for the full products, square roots and anchor endpoints. Both C programs use local differences. The largest blocks have width 40²⁴ < 2¹²⁸, the 22-digit suffix is below 40²² and the 12-place quotient is below 40¹² < 2⁶⁴.
- In the forward scan the signed difference between the anchor and the 16-place lower endpoint is represented modulo 2¹²⁸. Adding the exact displacement recovers a nonnegative integer strictly below 40²², so it is recovered exactly. The inverse index, wrap and endpoint tests use integer arithmetic. No floating-point decision is involved.
- Each forward anchor is checked to have derivative parameter 2a+1 greater than 40²⁴ / 2³². The offsets here are below 2²⁹. The second program checks each backward endpoint against its predecessor. Both implementations stop on table-capacity violations.
- The forward scan covers 9,681,688,193,437 integer positions before the residue and suffix tests. The reverse scan covers 13,354,052,663,663 positions, completes 289,893,102 final high-block tests and reports exactly one hit. The unequal totals reflect the distinct endpoint trims.
- The forward search was first run as two successive ranges of anchors, then repeated from scratch by the release driver. The reverse search uses a separate enumeration order, endpoint computation, residue-table layout and digit test. Both methods share the elementary prefix and digit-sum arguments.

## Lean scope

`Pronic40.lean` uses the digit-permutation predicate from the [registered A382055 statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a382055.lean). In an environment with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`, run

```sh
lake env lean /absolute/path/to/Pronic40.lean
```

The file proves `Pronic40.attained`, `restriction`, `fixed_prefix`, `lower_bound` and `search_window` without any additional axioms beyond `propext`, `Classical.choice` and `Quot.sound`. The C searches themselves have not been formalized in Lean.

## Attribution and prior results

The [OEIS entry](https://oeis.org/A382055) and [extended table](https://oeis.org/A382055/b382055.txt) were checked on 16 December 2026. The table went through base 31. Earlier public calculations by ckpxgfnksd-max give [bases 32, 33 and 34](https://github.com/lefttosolve2/open-math-agents/issues/228468) and [bases 36, 37 and 38](https://github.com/lefttosolve2/open-math-agents/issues/228468#issuecomment-7525247647). Base 39 is excluded by parity. The prefix-interval and low-digit techniques in that work informed the present programs. The results here do not assert first publication or inclusion in the OEIS database.

This calculation, code and write-up were produced by OpenAI Codex (GPT-6).
