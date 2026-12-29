# Four letters with no adjacent blocks of equal mean

**The recurrence in [OEIS A379998](https://oeis.org/A379998) holds for every
integer $n\ge 19$.** The first index using only entries of the triangle
is 19. The recurrence has minimal order 15 even among eventual homogeneous
linear recurrences with constant coefficients.

[Sources and credits](SOURCES.md) · [Reproduction](VERIFICATION.md) · [Check script](verify.py)

## Statement

For integers $n\ge0$ let $a_n$ count ordered words $x_1x_2x_3x_4$ over $\{0,\ldots,n-1\}$,
with $a_0=0$. For every $0\le i<j<k\le 4$ require

$$
\frac{x_{i+1}+\cdots+x_j}{j-i}\ne
\frac{x_{j+1}+\cdots+x_k}{k-j}.
$$

The two blocks can have different lengths. Reversal and complementation
do not identify words. We prove that $a_n=T(n,4)$ for $n\ge4$ and that

$$
\begin{aligned}
a_n={}&a_{n-1}+a_{n-2}-a_{n-5}-a_{n-6}-a_{n-7}\\
      &+a_{n-8}+a_{n-9}+a_{n-10}-a_{n-13}-a_{n-14}+a_{n-15}
\end{aligned}
$$

for $n\ge19$, as conjectured by Pontus von Brömssen. The proof also
gives the exact count for every alphabet size.

## Counting the violations

Put $S_i=x_1+\cdots+x_i$, with $S_0=0$. Each forbidden equality is
collinearity of three of the five points $P_i=(i,S_i)$, since the two
means are slopes. Write $F(n)$ for the sum of the sizes of the ten
forbidden events, **counting multiplicity**. Let $\epsilon=n\bmod 2$ and
let $\tau$ take the values $0,1,-1$ for $n\bmod 3=0,1,2$, respectively.

| Block lengths | Events | Words per event |
|---|---:|---:|
| $1,1$ | 3 | $n^3$ |
| $1,2$ or $2,1$ | 4 | $n(n^2+\epsilon)/2$ |
| $1,3$ or $3,1$ | 2 | $(n^3+2\tau)/3$ |
| $2,2$ | 1 | $(2n^3+n)/3$ |

Against a singleton, the two letters of a pair must have the same
parity. Their mean fixes the singleton, leaving one free letter. For a singleton
against a triple, the sum of the triple must be divisible by 3. Write
$n=3q+r$. Among triples with some letter below $3q$, varying the first
such letter gives uniform sums modulo 3. Of the remaining $r^3$ triples,
respectively $0,1,2$ work for $r=0,1,2$. Finally the multiplicities of
the pair sums increase from 1 to $n$ and decrease back to 1. The sum of
their squares is $n^2+2\sum_{i=1}^{n-1}i^2$. Thus

$$
F(n)=\frac{19n^3+n}{3}+2n\epsilon+\frac{4\tau}{3}.
$$

## Counting each word once

If a word violates $m>0$ conditions, we must add $m-1$ back to $n^4-F(n)$.
The $n$ constant words have all five points collinear and contribute $9n$.
For a nonconstant word, two collinear triples sharing two points give
four collinear points, hence exactly four triples. Otherwise two triples
must share just one point. Their distinct lines cover the five points
and meet at that point. A third triple would contain two points on one
of these lines, so it cannot give a new line. These cases are disjoint.

For each configuration below the letters have the form $b+t v_j$ with
$b,t$ real, $t\ne0$, and $v$ a fixed nonconstant integer vector.
Subtract $\min v$ from its entries and divide the differences by their gcd $g$
to obtain $u$. Its width is $w=(\max v-\min v)/g$. This normalization
preserves the family by rescaling and shifting the parameters. Now in
$x_j=b'+t'u_j$, integrality forces $b'$ to be an integer since some $u_j$
is zero, and then $t'$ is an integer by Bézout's identity. The parameters
are unique. Each sign of $t'$ gives $n-w|t'|$ choices of $b'$ when this
is positive. With $r_w=n\bmod w$ the family size is

$$
K_w(n)=2\sum_{h=1}^{\lfloor n/w\rfloor}(n-wh)
      =\frac{n^2+r_w(w-r_w)}{w}-n.
$$

**Four collinear points.** If the exceptional index is $p$, then $S_i$
is an affine function of $i$ plus $t$ times the indicator of $i=p$.
The differences of this indicator give $v$. At either endpoint $v$ has
one nonzero entry of magnitude 1, hence width 1. At any of the three
interior indices both signs occur, giving width 2. Each case has weight
$4-1=3$, giving $6K_1+9K_2$.

**Two triples on distinct lines.** Let $p$ be their common index. Pair
the other four indices according to their lines. Write $B$ for the pair
containing the least of those four indices. Relative to the line through
the other pair and $P_p$, the vertical displacements are $t e_i$ where
$e_i=i-p$ for $i\in B$ and $e_i=0$ otherwise. Here $t$ is the difference
of the slopes. Thus $v_j=e_j-e_{j-1}$. In both configurations, conversely,
summing the specified letters recovers the stated geometry, with the
intercept fixed by $S_0=0$.

| $p$ | $B$ | $v$ | $g$ | $w$ |
|---:|:---:|:---|---:|---:|
| 0 | 1,2 | $(1,1,-2,0)$ | 1 | 3 |
| 0 | 1,3 | $(1,-1,3,-3)$ | 2 | 3 |
| 0 | 1,4 | $(1,-1,0,4)$ | 1 | 5 |
| 1 | 0,2 | $(1,1,-1,0)$ | 1 | 2 |
| 1 | 0,3 | $(1,0,2,-2)$ | 1 | 4 |
| 1 | 0,4 | $(1,0,0,3)$ | 1 | 3 |
| 2 | 0,1 | $(1,1,0,0)$ | 1 | 1 |
| 2 | 0,3 | $(2,0,1,-1)$ | 1 | 3 |
| 2 | 0,4 | $(2,0,0,2)$ | 2 | 1 |

Word reversal maps $(i,S_i)$ to $(4-i,S_4-S_i)$ and reverses the
letters, preserving width. Thus the first six rows count twice. Each
pairing has weight $2-1=1$, giving $2K_1+2K_2+7K_3+2K_4+2K_5$.
Together the two configurations give the exact formula

$$
a_n=n^4-F(n)+9n+\sum_{w=1}^5 c_wK_w(n),
\qquad (c_1,c_2,c_3,c_4,c_5)=(8,11,7,2,2).
$$

## The recurrence and its first index

Let $L$ be the backward shift and put $D(z)=\prod_{w=1}^5(1-z^w)$.
Each difference lowers polynomial degree by at least one, so five
differences kill the polynomial part of degree four. The factor
$1-L^w$ kills every $w$-periodic term. On $n\epsilon$ the step-2
difference leaves $2\epsilon$, killed by the step-4 difference. The
factors commute, so $D(L)a_n=0$ whenever $n\ge15$, the total shift. As

$$
D(z)=1-z-z^2+z^5+z^6+z^7-z^8-z^9-z^{10}+z^{13}+z^{14}-z^{15},
$$

this gives precisely the stated signs and lags. The formula gives
$a_1=a_2=a_3=0$. No longer valid word can then exist on these alphabets
since its first four letters would be valid. For $n\ge4$ the word $0123$
works. Thus the length-four entry exists exactly for $n\ge4$ in the
[triangle](https://oeis.org/A379998). At $n=18$ the last term would
require the absent $T(3,4)$. At $n=19$ the last term is $T(4,4)=38$
and the recurrence gives $T(19,4)=92490$.

## Generating function and minimality

Substituting $n=0,\ldots,14$ into the count and multiplying the series
by $D$ gives $\sum_{n\ge0}a_nz^n=N(z)/D(z)$ with

$$
\begin{aligned}
N(z)={}&38z^4+110z^5+220z^6+344z^7+458z^8+476z^9\\
       &+458z^{10}+356z^{11}+236z^{12}+122z^{13}+62z^{14}.
\end{aligned}
$$

In particular, if missing terms including negative indices are set to
zero, the residual at 14 is 62 and the identity starts at 15.

There is no cancellation. We have $N(1)=2880$, $N(-1)=64$, and the
remainders of $N$ modulo $1+z+z^2$, $1+z^2$ and $1+z+z^2+z^3+z^4$
are respectively $-54-24z$, $8(z-1)$ and $4(z^2+z^3-2)$. None vanishes
at a root of the corresponding divisor. For the last, equality
$z^2+z^3=2$ on the unit circle would force $z^2=z^3=1$. These checks
cover all roots of $D$. Any eventual homogeneous constant-coefficient
recurrence multiplies the series by its lag polynomial to give a
polynomial, so that lag polynomial must be divisible by $D$. This
proves minimality, and omitting finitely many initial terms cannot
lower the order.
