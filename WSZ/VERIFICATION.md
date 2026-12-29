# Reproducing the calculations

The [proof](proof.pdf) and [Python checker](verify.py) suffice. All inputs are fixed in the package. Neither verifier uses the network, a previous data table, random choices or floating-point comparisons.

## Main check

Run from this directory with Python 3. Tested with CPython 3.13.17 on Windows x64.

```sh
python -I -B verify.py
```

Expect exit code zero and the following three results, interleaved with the root costs and the complete lists of child orders.

```text
PASS  minimum=306  radius=3  centers=2
PASS  minimum=28056932  radius=6  centers=1
PASS  minimum=102363804  radius=7  centers=1
```

The code uses arbitrary-precision integers. Write $h=\lfloor n/2\rfloor$. For total size $t=1,\ldots,n-1$, the one-child entry uses the known cost at $t$ if $t\le h$. For each $2\le j\le\min(t,d)$ the remaining entries use all feasible first parts and smaller totals. This fills (1) for attached sizes $2,\ldots,h$ and the whole tree. Leaves have degree one. Each centroid has degree at least two at these orders.

For each nonroot size $9\le s\le h$ and the root whenever $n-1\ge9$, (2) excludes **every** degree at least nine. There are 101,447 tests at order 900 and 329,238 at order 1622. The minimum positive differences are 46,494 and 84,038. No such degree is possible at order eight.

The recovery step needs a unique minimizing degree and a unique child multiset at every reached size. It checks each recovered cost. Repeated entries expand into distinct copies. The final graph check runs breadth-first search from every vertex, counts which endpoint of each edge is closer, evaluates the original index, and locates all centers. The program is specific to the three examples. An ambiguous reconstruction fails the check.

## Independent minimum calculation

[leaf.c](leaf.c) uses a leaf as root and a different treatment of large degrees. A C99 compiler with 64-bit `long long` suffices. Tested with Clang 22.1.4.

```sh
cc -std=c99 -O2 -Wall -Wextra -pedantic leaf.c -o leaf
./leaf
```

The program prints minima 12, 34, 72, 130, 204, 306 at orders 3 through 8, then 28056932 and 102363804. The last degrees explicitly checked at the two large orders are 176 and 251. A decrease on the final pass or a wrong minimum gives nonzero exit status.

Here all attached sizes $1\le s<n$ are allowed. Start with feasible stars, whose root has degree $s$ counting the incoming edge. The initial cost is $s q(s)+(s-1)(s+1)(n-1)$. Each improvement replaces a cost by another attainable one. The initial sweeps through degrees two to six merely speed up the calculation.

For a fixed $d$, the child cost is $a(i)=b(i)+d q(i)$. To minimize a sum for $j$ children totalling $t$, one may select a smallest child first, so $1\le i\le\lfloor t/j\rfloor$. The residual minimum may use any $j-1$ positive parts. This covers a minimizing multiset and only constructs feasible ones. Descending $t$ preserves the previous row at every read of $t-i$.

Let $P$ be the largest current branch cost. Every incident edge contributes at least $d(n-1)$ at the vertex of degree $d$ alone, giving a lower bound $d^2(n-1)$. The last pass tests all $d\ge2$ with $d<n$ and $d^2(n-1)\le P$. No cost decreases. Induction on size now proves that all costs are exact, since every partition uses strictly smaller children. Every tree admits a leaf root, so the answer is $b(n-1)+n-1$. This second implementation checks the minima. The Python reconstruction checks uniqueness.

For $n\le1622$ the initial costs are below $2n^3$ and never increase. Each child term is below $3n^3$. A sum of at most $n$ terms plus the root charge is below $4n^4<2^{45}$. The code promotes products to `long long` before large multiplications. The only divisions in the loops are positive integer divisions.

## Typesetting

The [LaTeX source](proof.tex) uses the included [vector figure](figures/eight.pdf). To typeset the paper again in a working copy with TeX Live 2026, run the following command twice.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error proof.tex
```

The exact checks above are finite computer-assisted proofs for the stated orders. The first failure at order eight also has the short partition check on page 1. No characterization for all orders or proof-assistant certification is claimed.
