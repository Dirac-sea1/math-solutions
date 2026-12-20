# A401617 | Infinitely many exact threes

Write $R(n)$ for the largest run length in the ordinary integer-base expansions of $n$, with no leading zeros. For infinitely many positive multiples $M$ of 60 there are at least
$$
\frac14(33/20)^M
$$
integers $n\in[2^M,2^{M+1})$ with $R(n)<4$. At least $(33/20)^M/64$ integers in that interval have $R(n)=3$.

This addresses the $k=3$ case of [Charles L. Hohn's question](https://oeis.org/A401617). See [the earlier result for $k\ge4$](PROOF.md) and [source and credit notes](SOURCES.md). The proof uses an interval tree, separate bounds on lost weight, and finite integer checks. No equidistribution or independence of digits in different bases is assumed. The remaining triple-avoidance assertion R1.H1 is stronger than four-run avoidance.

All finite decimals denote exact rationals. Intervals are left-closed and right-open unless stated otherwise. The verification files are in [verification/four](verification/four). Section 6 describes their roles.

## 1. A binary tree with separate deficits

Let $L=2^M$. Start with $[L,2L)$ and binary prefix 1. Bisect intervals, appending 0 to go left and 1 to go right, suppressing a child whenever it completes a run of four. Stop at unit intervals. A node has state $+i$ if the prefix ends with a run of $i$ ones and $-i$ for zeros, where $1\le i\le3$. We use weights independent of sign,
$$
(w_1,w_2,w_3)=(1,0.83928,0.54369),\qquad
\ell=1.83928,\qquad \lambda=1.65.
$$
A change of bit gives state of magnitude 1. Repeating the bit increases the magnitude by one if allowed. Thus the children's weights sum to at least $\ell w_i$, directly by the three inequalities $w_1+w_2\ge\ell w_1$, $w_1+w_3\ge\ell w_2$ and $w_1\ge\ell w_3$.

Consider the finitely many bases $b\ge3$ with $b^3<2L$. Larger bases have fewer than four digits in this interval. For each $b$ take a charge $a_b\ge0$ specified below. The **deficit** $D_b$ at a unit interval $[n,n+1)$ is its weight $w$ if $n$ has four equal consecutive digits in base $b$, and zero otherwise. At a nonterminal node of weight $w$ set
$$
D_b=\min\left(w,\max\left(0,\frac{\sum_{\rm child}D_b-a_bw}{\lambda}\right)\right).
\tag{1}
$$
All uses of this recursion omit suppressed children. It is monotone in the children's bounds.

If $\sum_b a_b\le\ell-\lambda$, put $F=(w-\sum_b D_b)_+$. At an internal node with $F>0$, no $D_b$ equals $w$, so $\sum_{\rm child}D_b\le\lambda D_b+a_bw$. Consequently
$$
\sum_{\rm child}F\ \ge\ \ell w-\lambda\sum_bD_b-w\sum_b a_b\ \ge\ \lambda F.
$$
When $F=0$ bypass that calculation. Nonnegativity alone gives $\sum_{\rm child}F\ge\lambda F$ in that case. A leaf has $F\le1$, and $F=0$ unless $R(n)<4$. It remains to bound the charges and the root deficits.

| Bases | Sum of charges, at most | Sum of root deficits, at most |
|---|---:|---:|
| 3, 5, 6, 7, 9, 10, 11 | 0.1166 | 0.14 |
| 4, 8, 16, 32 | 0.0257 | 0.04 |
| All others from 12 onward | 0.0463 | 0.50 |

The first row requires a simultaneous approximation condition on $M$. All bounds apply to every sufficiently large $M$ satisfying that condition and $60\mid M$.

## 2. Seven small nonbinary bases

### 2.1. Lengths that recur

For each base in this table put $\alpha=b^p/2^h$ and $\beta=b^q/2^k$. The grid size is $N$ and the charge is in units of $10^{-4}$.

| $b$ | $N$ | $10^4a_b$ | $h$ | $p$ | $k$ | $q$ |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 4500 | 635 | 485 | 306 | 1054 | 665 |
| 5 | 10000 | 190 | 1493 | 643 | 339 | 146 |
| 6 | 10800 | 130 | 791 | 306 | 1719 | 665 |
| 7 | 15316 | 87 | 1603 | 571 | 5115 | 1822 |
| 9 | 18000 | 51 | 485 | 153 | 2108 | 665 |
| 10 | 20000 | 40 | 2136 | 643 | 2621 | 789 |
| 11 | 22000 | 33 | 3411 | 986 | 3283 | 949 |

Integer comparisons give $0.99<\alpha<1-10^{-5}$ and $1+10^{-5}<\beta<1.01$. Let
$$
J=[\alpha/2,\beta/2].
$$
In a binary node of length $l$ measure length in units $T$, a possibly fractional integer power of $b$. Write $\rho=l/T$. If $\rho\in[1/2,\beta/2]$, descend $h$ bits and replace $T$ by $T/b^p$. If $\rho\in[\alpha/2,1/2]$, descend $k$ bits and replace $T$ by $T/b^q$. The length ratios become $\alpha\rho$ and $\beta\rho$ respectively, both in $J$. Either choice works at equality.

In a path of either length, start with the entire indicated interval $[u,v]$ of possible ratios. At each step put $g=b$ if $bv\le2$ and $g=1$ otherwise, replace $T$ by $T/g$ and replace $[u,v]$ by $[gu/2,gv/2]$. All ratios remain at most one. The product of the $g$ values is exactly the prescribed power of $b$, as checked by integer comparisons. The sequence depends only on the selected path.

### 2.2. States and the finite inequality

A node of length at most $T$ meets at most two consecutive cells of width $T$. Let $x\in[0,1)$ be the position of its left endpoint in the first cell, divided by $T$. Record $j=\lfloor Nx\rfloor$. A cell has a base-$b$ prefix. Record the last digit $d$ in the first cell, hence $(d+1)\bmod b$ in the next. For each prefix give its final run length $P$ or $Q$, using 4 if any four-run has already occurred. Two dead cells use a single absorbing state. The remaining pairs are
* for $d<b-1$, all $(P,Q)\in\{1,2,3,4\}^2$ with $P=1$ or $Q=1$,
* for $d=b-1$, the pairs $(i,i),(4,i),(i,4)$ for $i=1,2,3$.

For the first list the prefixes differ only in their final digit. In the second list the number of trailing copies of $b-1$ on the left is the number of trailing zeros on the right. A previous violation may persist. Equivalently, closure of these lists follows directly from the transitions below. When the second cell is unused we may choose any allowed label for it. All descendants stay within the node.

Suppose the scale is changed by $g$. For $g=b$, subdivide each cell into $b$ pieces. In piece $i$ of a cell, append digit $i$ to its prefix. A dead prefix stays dead. Otherwise set the run length to one if the appended digit differs from its predecessor, and increment it on equality. For $g=1$ keep the cells. In the resulting $2g$ cells, take the adjacent pair starting at the cell containing the child's left endpoint. A missing second label beyond the array cannot be used. For definiteness choose it to be 1, except that a live first prefix with last digit $b-1$ uses its own run length for that label.

In units of the new grid the left endpoints of the two children have coordinates $Ngx$ and $Ngx+N\rho'$ relative to the start of the first old cell. Here $\rho'=g\rho/2$. If the new range of $\rho'$ is $[u',v']$, use the integer ranges
$$
[gj,g(j+1)),\qquad
[gj+\lfloor Nu'\rfloor,g(j+1)+\lceil Nv'\rceil).
\tag{2}
$$
These contain the respective floors. Discard indices at least $2gN$. Dividing an index by $N$ gives the starting cell and its remainder gives the new position bin.

A table gives an integer bound for each pair, position bin and signed binary state in units of $10^{-5}$. Use weights $W_i=10^5 w_i$ and $c=10^4 a_b$. For each valid child take the maximum of its entries over (2), with the updated pair and binary state. For their sum $S$ return
$$
\min\left(W_i,\max\left(0,\left\lceil\frac{10000S-cW_i}{16500}\right\rceil\right)\right).
\tag{3}
$$
Use full weight for the absorbing state. Starting with table $B$ at the end of a path and applying (3) backwards gives an upper bound at its beginning.

### 2.3. Certificate and terminal justification

The finite assertion is that there is a table $B$ with entries in $[0,W_i]$ which dominates both backward evaluations of itself. Require full weight for two dead cells and also whenever $P=4$ and $j+\lfloor N\alpha/2\rfloor\le N$. The latter includes every case where the entire node fits inside a dead first cell.

The verification constructs $B$ starting at the required full entries and zeros elsewhere. Replace each entry by the maximum of itself and the two backward evaluations. Stop after a pass with no increases. A separate checker reads the resulting table, verifies the mandatory entries, bounds and labels, then recomputes (2) and (3) directly. This is the complete finite assertion needed here.

To apply it to a finite binary tree, allow extra binary digits beyond the units place and append base-$b$ digits past that place as needed. This is only for an upper bound on the cost. Begin a path at a node whose ratio is in $J$, then repeat from its endpoint. Continue until the scale $T$ at a return is at most one and the length is at most one. Such a return exists because each path decreases both lengths by fixed factors greater than one. Every original bad unit interval has all its descendants in cells whose prefixes are dead, since each new cell of width at most one is contained in some unit interval. If a final node stays in its first cell the mandatory first-cell bound applies. If it meets both cells they are both dead. Propagating the full weights up to the original bad unit interval still gives full weight because $\ell-a_b\ge\lambda$. At an original good unit interval any nonnegative bound suffices. Thus backward evaluation from the extended horizon bounds the true deficits. At every return the bound is again at most $B$. This argument never infers an integer solution from a fractional digit condition.

### 2.4. Initial entries

Assume for each of these seven bases there is a positive integer $e_b$ with
$$
|L/b^{e_b}-1|<10^{-5}.
\tag{4}
$$
At the two children of the root take $T=b^{e_b}$. Both ratios belong to $J$. For the left child the first cell index is 0 or 1, with position bin $N-1$ or 0 respectively. For the right child it is 1, with bin $N/2-1$ or $N/2$. These inclusions follow from $3N<200000$. Cells 0, 1, 2 may all use a one-digit prefix with run length one. In cell 0 the fictitious initial zero is harmless since the next digit is positive throughout the part of that cell used here. No relevant integer has a leading zero run.

Take the maximum over each child's two possibilities, with binary states $-1$ and $+2$ respectively. Apply (3) once at the root.

In each of the seven cases the certificate requires that this upper bound be at most 2000 in units of $10^{-5}$. This gives the claimed total bound 0.14. The per-base output and input hashes are in the verification record.

## 3. Bases 4, 8, 16 and 32

Write $b=2^r$ for $2\le r\le5$. Since $60\mid M$, prepend $r-1$ zeros to the initial 1 to obtain complete groups of $r$ bits. Four equal base-$b$ digits are four adjacent copies of the same word of $r$ bits starting on a group boundary. Four zero words or four all-one words are impossible on the binary tree. For zero words the initial group contains a 1, so the extra padding cannot cause an exception.

Use the following finite automaton for each $r$. Let $\mathcal P$ consist of all fourfold repetitions of nonconstant $r$-bit words. Store the signed binary state, the longest suffix of the padded prefix that is a proper prefix of a pattern in $\mathcal P$ (the empty word is included), and the number of bits left modulo $r$. Initially these are $+1$, the padded group and 0. To update, append a permitted bit to the stored suffix and decrement the residue. If this gives a pattern and the new residue is 0 the child has full deficit. Otherwise retain the longest suffix which is a proper pattern prefix. Indeed deleting the newly appended bit from any new nonempty match or partial match yields a proper prefix that was a suffix before the step, hence a suffix of the stored word.

Enumerate all states reachable without a hit. Start their bounds at zero, repeatedly applying (3) with these transitions, counting hits at full weight. An unchanged pass proves the required inequalities at each state. This bounds the true finite-depth deficits by backward induction, because after a hit the full weight is an upper bound, and an unhit unit leaf has deficit zero.

| Base | $10^4a_b$ | States | Passes including last | Root in $10^{-5}$ |
|---:|---:|---:|---:|---:|
| 4 | 193 | 32 | 30 | 2768 |
| 8 | 51 | 168 | 41 | 461 |
| 16 | 11 | 593 | 40 | 77 |
| 32 | 2 | 1437 | 38 | 0 |

The total root deficit here is at most $0.03306<0.04$.

## 4. All remaining bases

### 4.1. Capacity of one interval

Use $D$ from (1) for arbitrary sets of marked unit leaves with fixed charge $a$. Define their capacity to be the same quantity with zero charge. Adding a set of leaves increases $D$ by at most the capacity of the added set. Indeed at each node the increase is at most $w$ and at most the sum of the child increases divided by $\lambda$. This also proves subadditivity of capacity.

Fix
$$
d=13/18,\qquad C=147/100,\qquad 2^d\le\lambda.
$$
For any interval of width $u$ within or across a binary node of length $l$, the marked unit leaves contained in the interval have capacity at most
$$
C(u/l)^d.
\tag{5}
$$

Here is a proof including the finite constant check. Continue valid prefixes infinitely, and use their real values in the binary interval. Every prefix has at least one such continuation. These values are strictly inside the corresponding unit interval whenever the prefix is a leaf, since an eventually constant tail is forbidden. The convex hulls for positive states, scaled to the unit interval, are
$$
[1/15,(15-2^i)/15]\quad(i=1,2,3).
$$
The lexicographically least tail is the periodic repetition of 0001, and the greatest starts with the allowed remaining ones, then repeats 0111. Negative states give the reflections. Write $m_i$ for the hull widths, namely $12/15,10/15,6/15$. At each split with two children the open interval between their hulls has width $l/15$. The only child in the unary case has the same hull as its parent. In particular any two distinct descendants of length $l'$ have hulls at distance at least $2l'/15$, by their first differing bit.

Prove (5) by induction on height. If the leaf itself is marked then $u\ge l$ and the estimate holds. If only one child contains marked leaves, apply induction to the child and use $2^d\le\lambda$. Otherwise reflect to the positive state $i=1$ or $2$. The interval touches a suffix of the left child hull and a prefix of the right child hull. We can bound the cost by stopping nine **further** bits into each child, allowing full cost on each descendant hull touched. If the original tree ends earlier, extend its marked leaves to all their descendants at that depth. All those hulls are in the interval, and full weight propagates to full weight at zero charge. For a deeper original tree, the full weight upper bound at the stopping depth suffices.

The following recursion makes this a small finite check. In a positive state $i$ list the hulls of its descendants $j$ steps down, ordered from either end. For each one record the distance from that end to its nearer endpoint and the upper cost of including all hulls up to and including this one. At $j=0$ the sole entry is $(0,W_i)$. To pass to $j>0$ concatenate the child lists in the selected order, reversing the direction inside a negative state by reflection. Halve the distances, then for the second child add the first child's scaled hull width and the gap $1/15$. Map each cost $v$ to
$$
\min(W_i,\lceil 20(v+v_{\rm old})/33\rceil)
$$
where $v_{\rm old}$ is zero for the first child and the full first-child weight for the second. Rounding is always upwards.

At the two-child split use the lists from the left end of positive states 1 and $i+1$ at $j=9$. The first list represents a suffix of the reflected left child. For every pair $(x,v),(y,z)$ the check gives
$$
10^{-5}\min(W_i,\lceil20(v+z)/33\rceil)
\le C\left(1/15+(x+y)/2\right)^d .
$$
The actual interval must span at least this normalized width for its last touched hull on either side. There are 63020 and 40826 pairs respectively. Distances have denominator $15\cdot2^9$ before the last halving, so raising to the 18th power gives integer comparisons. This proves (5).

### 4.2. Cuts and the scales to be paid for

Fix $b\ge12$ other than 16 or 32. Put
$$
H=b^3+b^2+b+1,\quad P=H-1,\quad B=b^4 .
$$
For the suffix scale $t=b^s$, $s\ge0$, delete the intervals
$$
[t(pB+jH),t(pB+jH+1)),\qquad p\ge0,\quad 0\le j<b,\quad (p,j)\ne(0,0).
$$
These are exactly the cuts for four copies of digit $j$ above the suffix. Excluding $(0,0)$ prevents fictitious leading zeros. Since $(b-1)H=B-1$, join the two cuts touching at each positive multiple of $Bt$. This gives singles of width $t$ and doubles of width $2t$. The gap between successive cuts is at least $Pt$, and between doubles at least $(B-2)t$. The first cut starts at $Ht$.

Choose $b_0$ as the largest first-column value at most $b$, and use that row's $A,q$. Set $a_b=\lambda Cq/P^d$. The factor $\lambda$ is needed for the discount in (6).

| $b_0$ | $A$ | $q$ |
|---:|---:|---:|
| 12 | 3.7 | 0.565 |
| 14 | 4.3 | 0.507 |
| 16 | 5.8 | 0.436 |
| 20 | 6.1 | 0.421 |
| 32 | 10.5 | 0.344 |
| 50 | 15.6 | 0.308 |
| 64 | 20.6 | 0.282 |
| 128 | 25.9 | 0.242 |

We show that in any node of length $l\ge APt$ the deficit for the union of all cuts of scales at most $t$ is zero. Induct on $s$, taking no smaller cuts when $s=0$. For each $s$ it suffices to consider
$$
y=l/(Pt)\in[A,2A),
$$
since larger nodes may be bisected repeatedly until this holds. Take
$$
h=\lfloor\log_2(y b_0/A)\rfloor.
$$
Then $h\ge1$ and every depth-$h$ descendant has length $l'=l/2^h\ge APt/b_0\ge APt/b>15t$, by $A b_0^2>15$. In particular the depth fits inside the tree. Each such descendant has zero deficit from smaller scales by induction. Its full deficit is at most the capacity of its scale-$t$ cuts by the increase bound in Section 4.1.

Each cut can affect at most one depth-$h$ descendant because $2l'/15>2t$. At most one double can affect the starting node, since
$$
m_1 y < 2m_1A < b_0-1 \le b-1=(B-b)/P < (B-2)/P .
$$
Here affecting a node requires a marked unit leaf inside it, hence intersection with the node's hull.

### 4.3. Charging the ancestors

Suppose the starting node has positive deficit. Keep it and, down to depth $h$, every positive child of a kept node. Every kept node above depth $h$ has a kept child by (1). In this argument use only the scales through $t$. Let $S_j,W'_j$ be the sums of deficits and weights at kept nodes of depth $j$, respectively. Every positive node satisfies $\lambda D_b+a_bw\le\sum_{\rm child}D_b$. Thus
$$
\lambda S_j+a_b W'_j\le S_{j+1}.
$$
Put $Z=\sum_{j=0}^{h-1}\lambda^{-j}W'_j$. Divide the level inequalities by $\lambda^{j+1}$ and sum. As $S_0>0$, this gives
$$
\frac{a_b}{\lambda} Z
< S_0+\frac{a_b}{\lambda} Z \le \lambda^{-h} S_h .
\tag{6}
$$
At $h=1$ this implies $S_1>a_b W'_0$, which also follows immediately from positivity.

Let $k$ count the distinct scale-$t$ cuts affecting the kept nodes at depth $h$. Each kept node there needs at least one such cut. By uniqueness of its descendant, each cut is counted once. There is at most one double. By subadditivity, (5), and $2^d\le\lambda$, the right side of (6) is at most
$$
\lambda^{-h} C(k-1+2^d)(t/l')^d
\ \le\ C(k+\lambda-1)/(yP)^d .
\tag{7}
$$

To bound $Z$ below, a kept node at depth $j$ with state magnitude $i$ can contain at most
$$
K_i(j)=1+\lfloor m_i y/2^j\rfloor
$$
of the $k$ cuts assigned to the depth-$h$ nodes under it. This uses the gap $Pt$ between cuts and the hull width. Let $z_i(j,r)$ be the following relaxed minimum discounted cost starting in this node, with $r$ assigned cuts. Set $z_i(j,0)=0$. For $r>K_i(j)$ put $z_i(j,r)=+\infty$. At $j=h$ all allowed counts cost zero. Otherwise for $1\le r\le K_i(j)$ put
$$
z_i(j,r)=w_i+\lambda^{-1}
\min_{u+v=r}\big(z_1(j+1,u)+z_{i+1}(j+1,v)\big),
$$
where both counts are nonnegative, and at $i=3$ require $v=0$ with zero cost for that missing child. Empty minima are infinite. This relaxation includes the actual allocation of all $k$ cuts, so $Z\ge z_i(0,k)$ for the initial state $i$.

For the eight rows above the exact finite check is
$$
k+\lambda-1\ \le\ q\,z_i(0,k)\,y^d
\tag{8}
$$
for all positive counts of finite cost. To see why only finitely many $y$ need testing, all cap jumps occur at integer multiples of $1/m_i$ for some $i$. Indeed a jump at depth $j$ is an integer multiple of $2^j/m_i$. Start at $A$ and test every such multiple of $1/m_i$ in $[A,2A)$. Between successive test points the cap functions stay fixed. An increase in $h$ can only increase the minimum cost, by restricting a longer allocation to the previous depths. The factor $y^d$ increases. Thus the left endpoints suffice, including the case of simultaneous jumps. Raising to the 18th power checks (8) with rationals, in 65, 74, 155, 166, 401, 852, 1461 and 2335 cases respectively.

Combining (7), (8) and $z_i(0,k)\le Z$ gives
$$
\lambda^{-h} S_h
\le \frac{C(k+\lambda-1)}{(yP)^d}
\le \frac{Cq}{P^d} z_i(0,k)
\le \frac{a_b}{\lambda} Z,
$$
contradicting (6). This proves the zero-deficit claim.

### 4.4. Root cost and the infinite sum

At the root the scales with $y\ge A$ contribute zero deficit as a group by the claim, or there are none. A larger scale that can hit $[L,2L)$ must have $Ht<2L$, hence $1/2<y<A$. At most one power of $b$ qualifies because $2A<b$. Charge it by capacity. There are at most $1+\lfloor m_1 y\rfloor$ relevant cuts with at most one double. Its root cost is bounded by
$$
\frac{C}{P^d}\frac{m_1 y+\lambda}{y^d}
\ \le\ \frac{C}{P^d}(A^{1-d}+\lambda^2)
\ <\ \frac{6C}{P^d}.
$$
Here $A^5\le3^{18}$ in every row.

For $12\le b<128$ omit 16 and 32 and round $P^{-13/18}$ up to a multiple of $10^{-12}$ by testing integer powers. The remaining sum of $P^{-d}$ is at most
$$
\sum_{b\ge128}b^{-13/6}\le\int_{127}^\infty x^{-13/6}\,dx=\frac{6}{7}\,127^{-7/6}.
$$
Rounding the last power upwards in the same way yields
$$
\sum a_b\le 0.0459399315505107285 < 0.0463,\qquad
\sum D_b(\mathrm{root})\le0.39713885197812 <0.50
$$
for the bases of this section.

## 5. Infinitely many lengths and exact maxima

For any integer $Q>1$, divide the seven-dimensional unit cube into $Q^7$ half-open boxes of side $1/Q$. Place the fractional parts of the coordinates of
$$
j(60\log_b 2)_{b=3,5,6,7,9,10,11},\qquad j=0,\ldots,Q^7,
$$
in the boxes. Two occupy the same box. Taking the positive difference of the indices times 60 gives $M$ with $|M\log_b2-e_b|<1/Q$ for integers $e_b$ simultaneously. These $M$ are unbounded as $Q$ grows, since no positive power of 2 equals a power of 3. By continuity (4) holds for all sufficiently large $Q$ in this construction. No rational independence of the seven coordinates is needed.

The charges in Section 1 sum to at most $0.1886<\ell-\lambda=0.18928$, and the root deficits to at most $0.68$. The weight inequality therefore gives at least $\lambda^M/4$ surviving unit intervals. This proves the first assertion.

For the second, partition the original interval into aligned tiles of width 16. The right endpoint of each tile has at least four terminal zeros in base 2. Starting at any survivor inside that tile, let $x$ be the first later integer with a four-run. By [faddat's carry lemma](https://github.com/lefttosolve2/open-math-agents/pull/244737), $x-1$ has a three-run, and minimality gives $R(x-1)=3$. The predecessor stays in the tile, even when $x$ is the right endpoint. This is the first-crossing argument of [perturbedmuffin's reduction](https://github.com/lefttosolve2/open-math-agents/pull/120594). Each such tile held at most 16 survivors. The exact-three count follows, and the dyadic intervals for distinct $M$ are disjoint.

## 6. Finite certificates and scope

[Replay instructions and receipts](VERIFICATION.md) accompany this argument. [phase.py](verification/four/phase.py) computes the ratio intervals in Section 2 exactly. [boxes.c](verification/four/boxes.c) constructs the tables. [replay.py](verification/four/replay.py) uses a separate integer construction of the length ranges, and [check_table.c](verification/four/check_table.c) tests the exported bounds directly. [powers.py](verification/four/powers.py) enumerates the aligned patterns in Section 3. [tail.py](verification/four/tail.py) checks the rational inequalities of Sections 1 and 4.

The result is a computer-assisted mathematical argument. The complete Lean result concerns $k\ge4$. The modules [FourAccounting](proof/FourAccounting.lean) and [FourLengths](proof/FourLengths.lean) verify auxiliary inequalities and a recurrence-of-lengths lemma. No official verdict or priority claim is made here.
