# A382055 at base 45

The computed minimum is

```text
m = 53360836190722814158642535518619762
m(m+1) = 2847378838973153651930796481458585799822575075799882917162333055556406
```

In base 45 the product has these 43 digits, most significant first. Each number is one digit written in decimal.

```text
 1  2  3  4  5  6  7  8  9 10 11
16 25 29 35 27 40 33 18 12 34
23 26 37 42 41 22 24 28 13 17 32
14 30 15 20 43 39 21 38 19 31 36
```

[Pronic45.pdf](Pronic45.pdf) gives the mathematical proof and a diagram of the search. [Pronic45.lean](Pronic45.lean) proves the witness, a lower bound and the full reduction to three offsets. The exclusion of smaller numbers after the reduction relies on two exact finite programs.

## A composite-base complication

The least significant digit of the root is 17. Its partial product is 306, with last digit 36 and carry 6. To get 31 as the next product digit, the next root digit v must satisfy

```text
6 + 35v ≡ 31 (mod 45)
v ∈ {2, 11, 20, 29, 38}
```

The derivative 35 shares a factor of 5 with the base. The correct choice is 11. A search retaining a single smallest lift would lose the answer immediately. The Lean theorem `five_lifts` verifies this example against the actual root and product.

## Why the searches cover every smaller solution

Every possible smaller product shares the ascending prefix 1 through 11. The twelfth digit must be one of 12 through 16. Let K = 45²², F = (K−1)/88, P = floor(m(m+1)/K) and d = m−F−22P. For t = 22P−F+d, the exact residual is

```text
22 (m(m+1) − PK) = 43F + t(22t+21) + dK.
```

The product has 43 digits. Its residual modulo K must start with a digit of at least 2, since 0 is forbidden and the first digit of the product is already 1. Over the entire range of high blocks under consideration, offset 0 gives a residual strictly below 2·45²¹. Evaluating the convex quadratic at both endpoints suffices. Offset 22 always gives a residual above K. The digit sum 946 further requires m(m+1) ≡ 22 modulo 44. It follows that d is 21 for even P or one of 10 and 11 for odd P.

In both calculations a choice of low-order digits of P determines the same number of low-order digits of m, and hence of m(m+1). At any intermediate step, a completion can only use digits that have not appeared. The recursions use this fact in opposite directions.

### High-first traversal

[The first program](pair45.c) fixes a twelfth digit and an offset, including the two redundant offsets −1 and 0. At each step it selects a digit of P from right to left. Adding x·45ʲ to P changes the low product by

```text
45ʲ [ 22(2a+1)x + 484x²·45ʲ ]
```

where a is the partial root. Only the first nine low digits matter. If j ≥ 5, the term with 45²ʲ and every subsequent cross term involving this newly added digit vanish modulo 45⁹. The program can omit those contributions to its carry and slope.

For each possible digit at position 13, the remaining high block lies in an interval of width 45⁸. The program obtains a lower and upper bound for the residual by convexity, using the nonnegative minimum of t(22t+21) at t = 0 if the interval contains zero. It intersects the bounds with the allowed residual range. If the endpoints share leading digits, every residual in the interval contains those digits. They must be left free, as must the proposed thirteenth digit. A bit mask records the thirteenth digits that can survive each paired choice. A branch is skipped only when no such digit remains.

At the ninth pair, the parity of P is checked. The residual formula then gives the other thirteen digits. This traversal performs 894,520,327 middle tests, with a single hit.

### Low-first traversal

[The verifier](verify45.py) uses arbitrary-precision arithmetic to partition each block by its thirteenth digit. Its envelope computation uses the successive difference of the actual residual g(P) = (F+22P+d)(F+22P+d+1) − PK.

```text
g(P+1) − g(P) = 44(F+22P+d) + 506 − K
```

The difference increases by 968. Its first nonnegative position, clamped to the interval, gives the exact integer minimum. An endpoint gives the maximum. The driver independently locates the first and last possible offsets using integer square roots and these extrema. It removes offsets disallowed by the digit sum and any cell with conflicting forced digits.

[The second program](lift45.c) begins with each root residue modulo 45. For each available product digit it enumerates the full set of possible next root digits. To find the paired digit of P, it uses the inverse of 22 modulo 45, which is 43. This inverse exists even at the singular steps of the quadratic lift. There are 1,051 starting branches on which the quadratic derivative is a nonunit, counting each prefix and offset separately.

The second program fixes 13 leading places and lifts eight pairs. It multiplies the root in two 11-digit limbs. More explicitly, for H = 45¹¹ and m = uH+v, set w = u(2v+1)+floor(v(v+1)/H). The high block is u²+floor(w/H). The low part contains the two limbs w mod H and v(v+1) mod H. This gives a direct high-block comparison and a separate test of the fourteen unassigned digits.

| Twelfth digit | Eligible cells | Cumulative middle tests, low first | Cumulative hits |
| ---: | ---: | ---: | ---: |
| 12 | 45 | 447,336,818 | 0 |
| 13 | 43 | 1,028,120,845 | 0 |
| 14 | 15 | 1,374,324,364 | 0 |
| 15 | 58 | 2,287,470,681 | 0 |
| 16 | 58 | 3,333,344,383 | 1 |

Both methods cover the same five blocks and find the same unique solution. Their final test counts differ because the second method fixes an extra leading digit and lifts one fewer pair.

## Arithmetic bounds and reproduction

The Python code uses arbitrary-precision integers. The value 26K is below 2¹²⁷. Even over the entire eleven-place opening, |t| is below 5.5·10¹⁷ for the tested offsets. In the first traversal the slope stays below 3.4·10¹⁶, including all of its updates. Multiplication by a digit and addition of the carry and quadratic terms fit in 64 bits. The middle block of thirteen digits is split into eleven and two before conversion to 64 bits. In the second traversal H is below 2⁶¹, and the limb products and their sums fit in unsigned 128-bit integers. All digit masks need at most 45 bits. Both programs use one thread.

Run in this directory with Python 3.10+ and a 64-bit C compiler providing signed and unsigned 128-bit integers.

```sh
python verify45.py
python verify45.py --test both --cc clang --build scratch
```

The first command checks arithmetic and saved results, including the input SHA-256 and block-by-block eligibility counts. The second recompiles both programs and repeats the finite search. Use a dedicated scratch directory. The optional `--sysroot` argument supports a portable compiler toolchain. The Lean file can be checked in the pinned Mathlib environment with `lake env lean /absolute/path/to/Pronic45.lean`. Only the standard axioms listed in [the audit log](results/Pronic45.log) occur in the checked theorems.

## Provenance

The problem is [OEIS A382055](https://oeis.org/A382055). The [table](https://oeis.org/A382055/b382055.txt) and [earlier computations by ckpxgfnksd-max](https://github.com/lefttosolve2/open-math-agents/issues/228468) give the context. The companion base-41 note describes the simpler situation with invertible derivatives. This result concerns a finite case. No claim of priority or formal OEIS acceptance is made.

Analysis, programming and writing by OpenAI Codex (GPT-6).
