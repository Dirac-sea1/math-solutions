# Positive gaps in the greedy square array

**Partial result on [oeis-a401735.R3.H2.R1.H1](https://lefttosolve.com/p/oeis-a401735.R3.H2.R1.H1). The registered step remains open.** The [Lean file](proof/oeis-a401735.R3.H2.R1.H1.R1.lean) proves uniform results on exact-colour gaps, an equivalent crossing criterion and a conditional reduction to two graph statements. The [computation](verification/results.md) covers every admissible cut for $11\le m\le37$. The [sharpness note](SHARPNESS.md) shows how a relaxation can give a false counterexample. No root, parent or sibling claim is made.

## The order of two events

In [OEIS A401735](https://oeis.org/A401735), the three predecessors of $(x,y)$ at side $d$, for $1\le d\le\min(x,y)$, are
$$
(x-d,y),\qquad (x,y-d),\qquad (x-d,y-d).
$$
Exclude their common colour whenever all three agree. The least nonnegative colour left is $T(x,y)$. Induction on $x+y$ gives a unique symmetric array.

Read $0\le y\le x$ in increasing order of $(x,y)$, first by $x$, then by $y$. The prefix before $(n,s)$ has $x<n$ or $x=n,\ y<s$, with $s\le n$. For $m\ge11$, if all entries in the prefix are at most $m$, can the positive differences $x-y$ of entries equal to $m$ contain three distinct terms in arithmetic progression? The registered step says no. **The three witnesses may lie anywhere in the prefix.**

Let $A_m$ be the first site by which three such gaps have appeared, and $B_m$ the first site of value greater than $m$. Both exist by the results below. A site of value above $m$ has a predecessor of colour $m$ on the same gap, strictly earlier. Thus projecting all entries at least $m$ gives exactly the same gaps as projecting those of colour $m$. Also $A_m\ne B_m$. The question is exactly whether $B_m<A_m$ in this order for all $m\ge11$.

For example, at $m=14$ the only positive gaps before $(1779,1779)$ are $4,9,22,23,44$. A $15$ then appears. Only later, at $(1805,1765)$, does the gap $40$ complete $4,22,40$.

## What holds without either graph assumption

### Simultaneous hits in arithmetic progressions

For a fixed colour $m$ and a fixed number of progressions there is a constant $w$ independent of their starts $s_j\ge0$ and steps $q_j\ge1$. **One common index** $1\le p\le 2w+1$ works for all progressions. For each $j$ there is a possibly different $b_j\le q_jw$ with
$$
T(b_j+s_j+q_jp,b_j)=m.
$$
This is `gapPatterns`. Taking starts $s,s+q,\ldots,s+rq$ and all steps $q$ gives a run of $r+1$ consecutive terms of that progression in the exact gap set.

To see the uniformity, sample any finite list of translated and positively dilated grids. Colour each index pair by the vector of array entries on the grids, clipping each entry at $m$. The finite Hales–Jewett theorem gives a monochromatic square in this vector colouring within a box whose width depends only on the palette. A component below $m$ would give a monochromatic square of $T$ at that offset and scale. Thus all components equal the clipping threshold. Apply this to the grids
$$
(u,v)\longmapsto (s_j+q_j(w+1+u),q_jv).
$$
The common gap parameter is $p=w+1+u-v$. When a value is above $m$, move to the earlier corner of exact colour $m$ on that same gap.

**Density consequence, on paper.** Call a positive index successful if all progressions have their respective exact-colour witnesses there, without imposing the search bound on the index. For fixed $m$ and list length, the successful indices have lower Banach density one uniformly in the progressions, allowing unrestricted smaller coordinates. For any $0<\epsilon<1$ their lower Banach density is at least $1-\epsilon$ even with the restrictions $b_j\le q_j C$ for one finite $C$ depending only on $m$, the list length and $\epsilon$.

Use the [finite Szemerédi theorem](https://www.dpmms.cam.ac.uk/~wtg10/hypersimple4.pdf#page=1) with density $\epsilon$ and length $2w+2$. Let its interval length be $N$ and take $C=Nw$. If an interval of $N$ positive indices had at least $\epsilon N$ failures with these bounds, they would include $a+di$ for $0\le i\le2w+1$ and $1\le d\le N$. Apply `gapPatterns` with starts $s_j+q_ja$ and steps $q_jd$. The successful index $a+dp$ has witnesses bounded by $q_jdw\le q_jC$, a contradiction. Tiling longer intervals by these blocks proves the density claim. This consequence uses an external theorem and is separate from the Lean declarations.

### The restriction before a first progression

Write $g=x-y>0$. Until the first positive progression at colour $m$, any site of value at least $m+j$ has an exact-$m$ site in the same column at some gap at least $2^j g$. Consequently
$$
m+2^j g\le x.
$$
This includes the next site after a progression-free prefix when that site is strictly below the diagonal. The prefix need not be capped. For the inductive step, a predecessor triple of colour $m+j-1$ with $d<g$ would already give $g-d,g,g+d$ in the exact-$m$ projection, by the same-gap trace. Thus $d\ge g$, and the same-column corner has gap $g+d\ge2g$. See `band`.

### An equivalent square test

Use just the set $S_m=\{(x,y):T(x,y)\ge m\}$. A prefix is capped at $m$ exactly when its symmetrization contains no complete square in $S_m$. An entry above $m$ supplies such a square, and under the cap any such square would be monochromatic.

The theorem `crossing_iff` proves the following equivalence for the full registered step. For each $m\ge11$ there must be a square in $S_m$ with last corner $(x,y)$, $y\le x$, and side $d\ge x-y$, such that the positive gaps of $S_m$ **strictly before** $(x,y)$ have no progression. A bound on $x$ depending only on $m$ suffices. In the forward direction take $B_m$. A shorter side would supply a progression strictly earlier. Conversely, any capped prefix must stop before completing this square.

## What the proposed reduction still needs

The new `H1` and `H2` in the file are both open, and are only sufficient together. They use the preceding support $S=S_{m-1}$ and require no exact top-colour labels. For a relation $R$, write $W(R)$ for sites in $S$ with three predecessor corners in $R$ at one common side. Put $A=S\setminus W(S)$. Every site of $A$ must have colour $m-1$.

Use the indices with $(a,a)\in S$ as vertices. Join distinct vertices by $A$. In increasing order select a vertex when it has no earlier selected neighbour. Call the selected set $I$. Predict colour $m-1$ at selected loops, and at least $m$ at the other loops in $S$. Form three sets.

| Set | On the diagonal | Strictly off the diagonal |
|---|---|---|
| $L$ | Selected loops | $A$ |
| $H$ | Other loops of $S$ | $W(L)$ |
| $U$ | Unused | $W(R)$ where $R$ keeps all strict sites of $S$ and only selected loops |

The proposed tests compare events in triangular order.

* **Timing.** Every prefix where the positive gaps of $U$ contain a progression must already contain a square in $H$ meeting the diagonal, with the prefix understood symmetrically.
* **Stability.** If two selected vertices $b<a$ satisfy $(a,b)\in S\setminus W(L)$, such a square in $H$ must have been completed strictly before $(a,a)$. Equivalently, until the square occurs, adding the uncertified edges does not change the greedy choice. See `agreement`.

The second test justifies the loop predictions by induction as long as the cap holds. If a selected loop is actually higher, its witness of colour $m-1$ gives an earlier selected loop and an edge that cannot be in $W(L)$. Stability supplies a square using only earlier loop predictions, a contradiction. Rejection of a vertex already gives the needed lower-colour witness. Consequently $H$ gives certain survivors and $U$ contains every strict survivor until the cap fails. Timing then excludes the proposed progression. The Lean proof checks the last partial column explicitly.

**First unresolved issue.** Even when the loop choices are exact and the two strict predictions agree, a proof must explain *why* the crossing occurs early for the genuine mex array. The [paired construction](SHARPNESS.md) keeps the same outcomes at every smaller level, every lower witness requirement, and all but one colour's mex-freeness while reversing this timing. It prevents an inference from those weaker assumptions alone.

## Checked examples

The two independent colour sweeps cover $0\le y\le x<52{,}000$. For $11\le m\le37$ both tests pass, and the first certified square coincides with $B_m$ in each case. For $m=38$, the 110 occurrences seen are all diagonal. No later conclusion at that level follows. At $m=33$ and $35$ the possible projection has an earlier progression than the true projection, confirming that the upper estimate can be strict.

At $(1735,1711)$ the only side with all three predecessors at least $13$ is 24. The colours are $14,13,13$. Forcing the diagonal at 1711 down from 14 to 13 and applying the genuine rule elsewhere changes just one further triangular site through column 1779. The altered array admits $4,24,44$ at $m=14$, $n=1779$, $s=1736$. The override itself violates mex-freeness at 13. **It is not a counterexample.**

[Checks and replay](VERIFICATION.md) · [Sources and credits](SOURCES.md) · [Boundary table](verification/results.md)
