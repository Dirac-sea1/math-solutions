# A382055 at base 41

The least positive integer m for which the base-41 digits of m(m+1) are exactly 1 through 39, in some order, is

```text
m = 4504194573910524879040209669995
m(m+1) = 20287768759645014767337843244102892519659181953650147012970020
```

The digits of that product, most significant first, are

```text
 1  2  3  4  5  6  7  8  9 10 21 23 30
22 13 29 20 38 18 11 35 14 37 15 12 36
27 25 16 31 32 17 33 24 39 28 34 26 19
```

This is a finite result for [OEIS A382055](https://oeis.org/A382055). **Pronic41.pdf** gives the full argument. The Lean file checks the candidates and the reduction to four offsets. Two separate finite enumerations finish the exclusion.

## Three witnesses in a single block

Since the least root reported here has the lexicographically smallest possible opening of ten digits, all smaller admissible products must start with the same ten digits. Enumerating that block is sufficient for minimality. Both methods enumerate the whole block, including larger products with this opening.

| Root in decimal | Offset |
| ---: | ---: |
| 4504194573910524879040209669995 | 5 |
| 4504194573910527451917122968364 | 14 |
| 4504194573910527610160351904620 | 10 |

## How to check

Run the following commands from this directory with Python 3.10+.

```sh
python verify41.py
python verify41.py --test both --cc clang --build scratch
```

The first invocation verifies the arithmetic, all three products and the two paired-search logs. The second recompiles both C11 programs and repeats the exhaustive enumerations. Use a dedicated scratch directory. Both programs use fixed-size search tables and a single thread. The replay on Windows took about three minutes with a portable Clang toolchain supporting signed and unsigned 128-bit integers. GCC is another option on platforms with these integer types. The `--sysroot` option supports a non-default compiler toolchain.

The included `Pronic41.lean` file is standalone in a working Mathlib environment. The local check used Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and a direct invocation of the Lean compiler. To reproduce the check in a Lake project, run `lake env lean /absolute/path/to/Pronic41.lean`. It proves all three witnesses satisfy the digit predicate, a lower bound, an affine identity and a four-way restriction on any potential improvement. The complete finite exclusions have not been formalized in Lean.

## Completeness and implementation details

Put K = 41²⁰ and F = (K−1)/80. If P is the leading 19-digit block, every possible smaller root is F + 20P + d for d in {5, 9, 10, 14}. The proof of this necessary condition, including the endpoint inequalities and the congruence modulo 40, is in Lean. It also holds for any valid product with this ten-digit opening, even when it exceeds the least witness. All four offsets yield the assumed leading block for the entire prefix interval, as checked with integer bounds in the driver.

After the initial ten digits, nine high and twenty low positions remain unfilled. Each recursion step chooses one high digit and one low digit. The two digits must be different and unused. Their positions are paired from right to left within their respective blocks. Exactly eleven middle digits remain after nine levels.

- **pair41.c** chooses a high digit and computes its low partner. At level j, changing a partial root a to a + 20u·41ʲ increases the product by 41ʲ times (20(2a+1)u + 400u²·41ʲ). It is sufficient to carry the first nine low digits of the product. At j ≥ 5 the quadratic contribution to the product contains a factor of 41²ʲ, so it vanishes modulo 41⁹. The code tracks the remaining available digits in a bit mask. It enforces the required parity of P before accepting the ninth pair. The polynomial identity then reconstructs the middle eleven digits.
- **lift41.c** starts from each possible root modulo 41. For a partial root a modulo 41ʲ, choosing a new product digit y gives a unique next root digit v by solving y ≡ floor(a(a+1)/41ʲ)+(2a+1)v modulo 41. The only noninvertible derivative would require low digit 10, already in the prefix. The high partner is obtained independently from the affine root formula by inverting 20 modulo 41. The product is finally recomputed with two ten-digit limbs. Splitting at H = 41¹⁰ and writing m = aH+b, use m(m+1) = a²H²+a(2b+1)H+b(b+1). No 200-bit product is evaluated in C.
- **Counts** are compared after each pair. At the ninth level the lift traversal first sees 2,493,698,581 paths, of which 1,246,776,759 satisfy parity. The high-first traversal obtains the latter total directly. Both methods give exactly the same three roots. The additional raw count in the lift log records the location of this filter.

All masks use positions 0 through 40, within 64 bits. The largest low partial root in the lift routine is below 41⁹. Products of the partial roots fit 128 bits. The carry expressions use less than 2⁶⁴, since the low base-41 digit being added is at most 40 and the largest transition to another recursive level has j ≤ 7. In the high-first routine the initial slope is below 1.4·10¹⁶ and the total slope increments for j ≤ 4 are below 10¹¹. The middle-block formula uses |t| < 5·10¹⁵ and has numerator below 20K, within signed 128 bits.

## Independent interval check

A [third computation](results/search41.log) using [search41.c](search41.c) obtains the same least root by a direct interval traversal. It reached the solution after 5,118,353 parent prefixes, 2,825,330,635 cells and 9,498,761,594,870 positions in the allowed residue classes. This search stops after the first successful cell. Use `python verify41.py --test interval --cc clang --build scratch` to repeat it and compare its transcript.

## Sources and scope

The [sequence entry](https://oeis.org/A382055), [sequence table](https://oeis.org/A382055/b382055.txt) and the [prior computation of bases 32 through 38](https://github.com/lefttosolve2/open-math-agents/issues/228468) are the starting references. The companion note covers base 40. These are finite determinations, with no claim of first publication or of official OEIS inclusion. The general existence conjecture remains separate.

The analysis, code and write-up were produced by OpenAI Codex (GPT-6).
