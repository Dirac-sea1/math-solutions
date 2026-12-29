# Reproducing the checks

The [written proof](README.md) applies to all alphabet sizes and can be
checked by hand. [verify.py](verify.py) uses only the Python standard
library, arbitrary-precision integers and checked exact divisions.
From this directory run

```sh
python -I -B -X utf8 verify.py
```

Tested with CPython 3.13.17 on Windows x64. The expected output is

```text
PASS  45 pairs of planes, 20 lines, weights (8, 11, 7, 2, 2)
PASS  direct enumeration for n = 0..32, a(19) = 92490
PASS  lags, numerator, residuals through n = 314, five remainders
```

1. Each of the ten choices of three cuts gives a linear equation in
   the letters. Its coefficients sum to zero. Subtracting the fourth
   letter reduces each equation to a plane through the origin in three
   dimensions. The script intersects all 45 pairs by cross products and
   reduces each direction to a primitive vector up to sign. Dot products
   give the number of planes through each line. The 15 double and 5
   quadruple lines reproduce the width weights independently of the
   pairing table. The omitted fourth coordinate is zero when measuring
   the width.
2. The script enumerates all $32^4$ ordered words. It tests the means
   of adjacent blocks for equality by integer cross multiplication.
   Accumulating valid words by largest letter checks every count from
   $n=0$ through 32. The first six nonempty counts agree with the
   [OEIS table](https://oeis.org/A379998/b379998.txt) at positions
   15, 23, 33, 53, 74 and 106.
3. The script expands the five factors, compares all lag coefficients,
   and multiplies the count series by the denominator through degree 314.
   This checks the numerator through degree 14 and five consecutive
   cycles of 60 zero residuals starting at 15. Polynomial division
   verifies the five remainders used for minimality.

The finite enumeration checks the formulas. The proof of the recurrence
for all $n\ge19$ follows from the exact counting identity and finite
differences. The script is a numerical and algebraic cross-check, with
no claim of formal proof-assistant verification.
