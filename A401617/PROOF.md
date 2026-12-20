# A401617 | Exact maximum run lengths from four onward

For a nonnegative integer $n$ let $R(n)$ be the greatest length of a run of identical digits in any ordinary base $b\ge2$ expansion. No leading zeros are allowed. We may take $R(0)=1$ as in [OEIS A401617](https://oeis.org/A401617). Taking the empty digit list at zero instead has no effect on the assertions below. Put $G(X)=\#\{0\le n<X:R(n)<5\}$ and $A_k(X)=\#\{0\le n<X:R(n)=k\}$.

**Theorem.** For each integer $r\ge0$,
$$
G(16^r)\ \ge\ (32/3)^r.
$$
For every integer $k\ge4$ and every $r$ with $4r\ge k+1$,
$$
A_k(16^r)\ \ge\ 2^{-(k+1)}(32/3)^r.
$$
In particular each such $k$ occurs infinitely often. The [separate computer-assisted proof](FOUR.md) handles $k=3$. The case $k=2$ remains open in this work.

Charles L. Hohn posed the problem. The [earlier reduction](https://github.com/lefttosolve2/open-math-agents/pull/120594) by perturbedmuffin uses a first crossing and the [carry lemma](https://github.com/lefttosolve2/open-math-agents/pull/244737) proved by faddat. [Public note 2422682](https://lefttosolve.com/api/desk/board?problem=oeis-a401617) by wzwzwz9394 describes a six-digit exclusion for $k\ge5$. We use a five-digit exclusion with two separate counts of boundary effects. The estimates below do not assume the six-digit claim. All decimals denote exact rationals.

## 1. Which integers to remove

Fix $X=2^M$ for an integer $M\ge0$. All intervals denote integers, including the left endpoint and excluding the right. At layer $d\ge0$ put $T=2^d$.

**Bases $b\ge3$.** A suffix of length $s$ has scale $t=b^s$. Charge it to layer $d$ when $T\le t<2T$. At most one such $s$ exists at each $(b,d)$. Call $b$ present if it exists.

If the next five digits above the suffix all equal $a$, write $m$ for the part above those five digits and $i=bm+a$. Then
$$
\left\lfloor n/t\right\rfloor
 = b^5m+a(1+b+b^2+b^3+b^4)
 = b^4 i+(i\bmod b)(1+b+b^2+b^3)=L_i.
$$
We have $i>0$ because the five digits must belong to the expansion. Delete $[tL_i,t(L_i+1))$ for each $i\ge1$. Since $b^4i\le L_i<L_i+1\le b^4(i+1)$, there is one deleted interval of width $t$ in each positive-index tile of width $b^4t$. The initial tile has none. Only finitely many bases can affect $[0,X)$. For consistency with Lean, sums over nonbinary bases may use $3\le b<X+4$.

**Base two.** At layer $d=s+1\ge1$ delete
$$
[(64m+31)2^s,(64m+33)2^s),\qquad m\ge0.
$$
To see coverage, select the five most significant positions of any maximal run of length at least five. The preceding bit differs, with a fictitious preceding zero allowed for leading ones. Reading down from this bit gives either $011111$ or $100000$. Thus the quotient after removing the lower $s$ bits is $31$ or $32$ modulo $64$. A fictitious run of leading zeros cannot be used.

Each binary interval has width $T$ and endpoints divisible by $T/2$. Every aligned tile of width $16T$ contains exactly $T/2$ of its points when summed over this family. Those points lie at the right end of an even tile and the left end of an odd tile. At $d=0$ there is no binary deletion.

See [RunLayers.lean](proof/RunLayers.lean) and the digit-to-interval proof in [FiveFree.lean](proof/FiveFree.lean).

## 2. Counts at the boundary of the survivors

Let $S_d$ consist of the integers in $[0,X)$ avoiding all deletions at layers $j\ge d$. Write $F_d=|S_d|$. The sets increase with $d$, contain zero and equal $[0,X)$ at $d\ge M$. Write $H_d$ for the number of positive left endpoints of components of consecutive integers in $S_d$. Equivalently, this is the number of interior gaps. Let $E_d$ count positive places $y$ at which membership differs between $y-1$ and $y$ and $2^{\max(d-1,0)}$ does not divide $y$. Membership beyond $X-1$ is false.

For any width $h>0$, at most $F/h+E$ aligned tiles meet a finite set of size $F$, where $E$ counts its membership changes away from multiples of $h$. A full tile contributes $h$ points and each partially occupied tile contains a distinct interior change. If zero is present and there are $H$ interior gaps, the total number of positive changes is $2H+1$. Dropping the initial tile bounds the number of positive-index occupied tiles by $F/h+2H$.

Let $N_{b,d}$ count positive-index tiles of width $b^4t$ meeting $S_{d+1}$ for present $b\ge3$. Set this count and its cost to zero at absent bases. Let $B_d$ be the number of elements of $S_{d+1}$ removed by the binary family at layer $d$. Counting all cuts even when they overlap gives
$$
F_{d+1}-F_d\ \le\ B_d+\sum_{b\ge3}tN_{b,d}.
\tag{1}
$$
Two further bounds are
$$
T H_d\le T H_{d+1}+F_{d+1}-F_d,\qquad
E_d\le E_{d+1}+2\sum_{b\ge3}N_{b,d}.
\tag{2}
$$
Indeed a gap between two surviving points either contains an old gap or consists of newly removed points and contains an entire deletion of width at least $T$. Distinct gaps cannot use the same old gap. A deletion clipped at the outside boundary cannot by itself form an interior gap. For the second inequality an old misaligned change is counted in $E_{d+1}$ if it is counted at $d$. Newly created changes can only occur at endpoints of cuts meeting the old set. Binary endpoints are aligned, and each nonbinary cut has at most two endpoints.

For every $j\ge1$, the inclusion $S_{d+1}\subseteq S_{d+j}$ and the tile count yield
$$
tN_{b,d}\le F_{d+j}/b^4+2tH_{d+j}.
\tag{3}
$$
For the binary family use tiles of width $16T$ at $d+5$, which is exactly the alignment in $E_{d+5}$. Thus
$$
B_d\le F_{d+5}/32+(T/2)E_{d+5}.
\tag{4}
$$
When $M<d+4$ we have $X\le8T$ and no binary hit, so we need (4) only for $d+5\le M+1$.

See [IntervalCount.lean](proof/IntervalCount.lean) and [LayerCosts.lean](proof/LayerCosts.lean).

## 3. A bound over four layers

Put $g=3/2$, $h=0.31$, $e=0.33$. For $b\ge3$ define
$$
u_b=\begin{cases}
2& b=3,4,\\
3& 5\le b\le7,\\
4+v&8\cdot2^v\le b<16\cdot2^v,\quad v\ge0,
\end{cases}
\qquad
c_b=\begin{cases}2& b=4,\\4& b\ne4.\end{cases}
$$
For a present base, $2t\le c_bT$ since a power of four in this layer equals $T$. Introduce the costs
$$
w_b=g^{u_b}\left(\frac1{b^4}+\frac{hc_b}{2^{4u_b+1}}\right).
$$
We claim $w_3\le0.034$ and $\sum_{b\ge4}w_b\le0.029$ for any finite cutoff. For the first bound substitute $b=3$. For the second, telescoping
$$
b^{-4}\le\frac1{3(b-1)^3}-\frac1{3b^3}
$$
gives an upper bound $1/(3(a-1)^3)$ on the sum of $b^{-4}$ for $a\le b<2a$. Taking $a=8\cdot2^v$ gives $a-1\ge 7\cdot2^v$. Thus the cost of that block is at most $Q(3/16)^v$, where
$$
Q=g^4\left(\frac1{3\cdot7^3}+\frac{32h}{2^{17}}\right).
$$
The exact margin $0.029-\sum_{b=4}^7w_b-16Q/13$ is $65847259/3835453440000>0$.

Let $U_d$ be the sum of costs of present bases $b\ge4$ up to the cutoff. Let $V_d$ be $w_3$ if base three is present and zero otherwise. Define
$$
p_d=1-0.055-V_d-U_d\ \ge\ 0.882.
$$
For each $b\ge4$, consecutive powers differ by a factor at least four, so $U_d+U_{d+1}\le0.029$. Base three cannot be present in four consecutive layers because four distinct powers span a ratio at least $27>16$.

Consequently $p_dp_{d+1}\ge0.911\cdot0.882$. If one of these two layers lacks base three, the bound increases to $0.945\cdot0.882$. Indeed for $a\ge b\ge0.911$ and $u,v\ge0$ with $u+v\le0.029$ we have $(a-u)(b-v)\ge a(b-u-v)$. At least one of the two disjoint pairs in any four consecutive layers gets the stronger estimate. Therefore
$$
p_dp_{d+1}p_{d+2}p_{d+3}\ \ge\ 0.911\cdot0.945\cdot0.882^2\ >\ 2/3.
\tag{5}
$$
See [PriceBounds.lean](proof/PriceBounds.lean) and [Frequency.lean](proof/Frequency.lean).

## 4. Closing the induction

We prove simultaneously by descending induction
$$
F_d\ge p_dF_{d+1},\qquad 2^dH_d\le hF_d,\qquad
2^d E_d\le eF_d\quad (d\le M+1).
\tag{6}
$$
The restriction in parentheses applies only to the last assertion. Above $M+1$ the set is the full interval and has no interior gap. At $d=M+1$ the only positive membership change is at $X=2^M$, a multiple of $2^{d-1}$. Hence $E_{M+1}=0$, as required at the endpoint. Assume (6) at all larger indices. Multiplying (5) over successive groups gives
$$
F_{d+1+4u}\le g^u F_{d+1}\qquad (u\ge0).
$$
Apply (3) with $j=1+4u_b$. Its right side is at most $w_b F_{d+1}$. In the nonempty binary case (4) is at most
$$
g(1/32+e/64)F_{d+1}\ \le\ 0.055 F_{d+1}.
$$
Now (1) proves the first assertion of (6). Total loss is at most $0.118F_{d+1}$ and the sum of the nonbinary costs is at most $0.063F_{d+1}$. Since $T\le t$ for every present base, (2) proves the remaining two assertions using
$$
h/2+0.118\le0.882h,\qquad e/2+2\cdot0.063\le0.882e.
$$
This proves (6). Take $M=4r$. The full interval at level $M$ has $16^r$ points, hence $F_0\ge(2/3)^r16^r$. Section 1 showed that every integer with a five-digit run is deleted. This proves the first assertion of the theorem, including $r=0$.

See [Bounds.lean](proof/Bounds.lean) and [FiveFree.lean](proof/FiveFree.lean).

## 5. From avoiding five to attaining exactly k

The established carry lemma states that if $k\ge2$ and $n+1$ contains a run of length $k+1$ in some base, then $n$ contains a run of length $k$ in some base. It is proved again in [SourceRun.lean](proof/SourceRun.lean) using the upstream argument.

Fix $k\ge4$, put $W=2^{k+1}$, and take any $n$ with $R(n)<5$. At the right endpoint $z=(\lfloor n/W\rfloor+1)W$ of its aligned tile, the binary expansion has at least $k+1$ terminal zeros. Let $x$ be the first integer in $(n,z]$ with a run of length $k+1$. The carry lemma gives a run of length $k$ at $x-1$. Minimality and $R(n)<5$ exclude any longer run there. Therefore $n\le x-1<z$, and $R(x-1)=k$.

When $4r\ge k+1$, the range $[0,16^r)$ is a union of complete tiles of width $W$. Each tile containing a five-run-free point thus contains an exact $k$ point. Each tile accounts for at most $W$ of the former, giving $A_k(16^r)\ge G(16^r)/W$. Distinct tiles contribute distinct witnesses. The lower bound grows without limit for fixed $k$.

See [ExactLevels.lean](proof/ExactLevels.lean) and the [verification record](VERIFICATION.md).

## Residual claims

For $k=3$ one needs unboundedly many integers with no four equal consecutive digits in any base. For $k=2$ the corresponding requirement is avoidance of triples. Each is necessary by the definition of the maximum and sufficient by the same crossing argument with the appropriate starting bound. In fact triple avoidance implies both and would solve the entire original problem. Neither follows from the five-digit count.
