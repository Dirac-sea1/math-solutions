# A logarithmic bound for zeros of shifted Stern determinants

[Paper](Smoothing.pdf) · [LaTeX](paper/Smoothing.tex) · [Reproduction](VERIFICATION.md) · [Sources and credit](SOURCES.md) · [Earlier counting paper](https://github.com/Dirac-sea1/math-solutions/tree/96351d2ad133c71698899cdaa63bd43518da52a6/Han51/Counting)

Guo-Niu Han asks whether order four is the only positive order at which the shifted Hankel determinant of [Stern's diatomic sequence](https://oeis.org/A002487) vanishes. The entries of $D_n$ are $s(i+j+1)$ for $0\le i,j<n$ and $s(0)=0$.

## Partial result

The number of zeros, including the known one at order four, satisfies

$$
\#\{1\le n\le N : D_n=0\}
=O\!\left(\frac{N}{(\log N)^{257/256}}\right).
$$

More generally, write $E(n)=\nu_2(D_n)-(n-2)$ for $n\ge 2$, with $\nu_2(0)=+\infty$. Uniformly for all integer thresholds $h\ge1$,

$$
\frac{1}{N}\#\{2\le n\le N : E(n)\ge h\}
=2^{-h}+O\!\left((\log N)^{-257/256}\right).
$$

**Conjecture 5.1 remains open here.** The bounds allow isolated further zeros. No usable finite cutoff for the conjecture follows.

## Reading the proof

- Pages 2–10 give the Boolean fiber lemma, the binary transfer and its precision checks. These pages adapt the earlier counting paper.
- Pages 11–17 introduce five pairs of binary words and track the state and its derivatives. The supplied [finite check](code/five.py) tests the resulting tables with two precisions.
- Pages 18–24 use triangular affine maps and averaging in both directions to obtain exponent 1, improving the earlier exponent $1/2$.
- Pages 25–30 prove a separate estimate for these maps and raise the exponent to $257/256$. Page 31 lists the verification steps and sources.

The proof uses Han's quoted valuations, a written argument and finite exact computations. This supplement has no new Lean proof or official submission.
