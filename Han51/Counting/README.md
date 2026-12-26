# Counting zeros of shifted Stern determinants

[Paper](Counting.pdf) · [LaTeX source](paper/Counting.tex) · [Reproduction](VERIFICATION.md) · [Sources and credit](SOURCES.md) · [Earlier edition](https://github.com/Dirac-sea1/math-solutions/tree/cd7f21d94d75092239cbb09129a13d6f0a20301b/Han51)

Guo-Niu Han asks whether order four is the only positive order at which the shifted Hankel determinant of [Stern's sequence](https://oeis.org/A002487) vanishes. Write $D_n$ for the determinant with entry $s(i+j+1)$ in row $i$ and column $j$, starting at zero.

## Result

The number of zero determinants up to order $N$, including order four, satisfies

$$
\#\{1\le n\le N:D_n=0\}
\le\left(\sqrt{\frac{7}{3\pi}}+o(1)\right)\frac{N}{\sqrt{\log_2 N}}.
$$

This improves the earlier $O(N/\log\log N)$ estimate. The paper also gives a bound uniform in the valuation threshold. **The conjecture remains open here.** The new estimate still allows isolated further zeros.

## Approach

The proof turns blocks of fourteen binary digits into independent choices between matched pairs. A bound on the size of a fiber of a function on the Boolean cube limits how many choices can produce a given value. The matching works at every reachable starting residue. The finite calculation checks all 502 starts, with at least 12,694 of 16,384 words covered at each start.

The [paper](Counting.pdf) includes the transfer argument adapted from the previous edition and the proof of the fiber bound. The [calculation](code/mixed_words.py) uses standard Python with two adjacent modules. A separate [rank check](code/boolean_fibers.py) illustrates the fiber argument. No network access is needed for replay.

OpenAI Codex prepared the written proof and programs. This supplement contains no new Lean proof and makes no claim of official acceptance or priority. The earlier paper, family certificates, Lean addendum and original ZIP are unchanged.
