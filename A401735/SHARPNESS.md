# Why every earlier mex-freeness condition matters

This is a sharpness result for the positive-gap question. The two arrays below **fail** the mex rule at a designated colour. Neither is a counterexample to the registered statement.

## Statement

For any array $F$, write $P_m(F)$ for the implication from the cap to progression-freeness at all cuts, **without** including the assumption $\mathrm{IsT}(F)$. The registered statement asks for $P_m(T)$ at all $m\ge11$ under that assumption. A site of value $v$ must have a square with the three preceding corners of colour $c$ for every $c<v$ (the witness rule). There must be no such square for $c=v$ (mex-freeness). These two requirements give exactly the mex.

Fix a genuine array $T$, $m\ge 11$ and **any** $1\le k<m$. There are two symmetric arrays $F_+$ and $F_-$ with the following properties.

1. Both obey every witness rule. All failures of mex-freeness occur at finitely many sites assigned $k$. Each array has at least one such failure.
2. Both agree with $T$ through the first appearance of $m$ in triangular order. Globally $\min(F_\pm,k)=\min(T,k)$ pointwise. For every $11\le j<m$ the cap has its original truth value at each cut, and at every cut satisfying that cap the gaps of colour $j$ are also unchanged.
3. Through a square containing their common first appearance of $m+1$, they have the same multiset in each complete triangular column. For every $c<m$, the sets of gaps of colour $c$ agree between the two arrays at **every cut** through that square, including partial columns.
4. $P_m$ fails for $F_+$ and holds for $F_-$. For $k\le m-2$, even the ordered graph predictions of the accompanying reduction are exact through this square in both examples, evaluated on the arrays without assuming $\mathrm{IsT}$. In particular there is no earlier instability to distinguish the two examples.

Existence of a genuine $T$ needs only induction on the coordinate sum. At each site the forbidden set is finite. Uniqueness and symmetry follow by the same induction. The lemmas used from the [Lean file](proof/oeis-a401735.R3.H2.R1.H1.R1.lean) are **translated** and **patches**. The rest of this note is a mathematical proof, separate from the formal reduction.

## Two tools

Use the lower triangle ordered lexicographically by $(x,y)$ with $y\le x$. On the whole square the time of a site is $(\max(x,y),\min(x,y))$.

The first site of value at least $m$ exists by **patches**. Its value is exactly $m$. Otherwise its $m$-witness would include an earlier site of value $m$ at the same gap. Preserve $T$ up to and including this time $(a,b)$, in both orientations. This region is closed under decreasing either coordinate. It contributes at most one positive gap $e=a-b$ at level $m$.

For any finite list of offset pairs $(u_i,v_i)$ there is a translated copy on which $T\ge k$ everywhere. The base $(X,Y)$ can be chosen in $[A,A+w]\times[B,B+w]$ for arbitrary $A,B$, with $w$ depending only on $k$ and the **number** of offsets. Indeed, colour the base by the vector of clipped values at the offsets. A sufficiently large box gives a monochromatic square of bases by the finite Gallai–Witt theorem, or directly by the Hales–Jewett argument in **grids**. A constant component below $k$ would be a monochromatic square of $T$ at that offset. This uniformity will let us choose the spacing of the last component after knowing $w$.

## A component

For $t\ge0$ and $A\subseteq\{1,\ldots,t\}$ put
$$
d(A)=\sum_{i\in A}4^i,\qquad C_t=\{d(A)\},\qquad W_t=\max C_t.
$$
A component has two disjoint coordinate sets $U=u+\lambda C_t$ and $V=v+\lambda C_t$, with $\lambda$ a positive integer. Put
$$
F(u+\lambda d(A),v+\lambda d(B))=k+1+|A\cap B|
$$
and use the same value at the transpose. Require all coordinate sets of different components to be disjoint, outside $[0,a]$. We also arrange that the coordinate immediately preceding any component coordinate is in no component, and that $T\ge k$ on the component and at each of the other three corners for side 1.

Outside the preserved region and the components, use $\min(T,k)$ inside the finite construction square. Thus all colours below $k$ are unchanged. Colour $k$ is witnessed at a component site by side 1. A smaller required colour above $k$ is witnessed by removing the same nonempty subset of $A\cap B$ from both indices, of the size needed to lower the value to that colour.

Any square all of whose values exceed $k$ lies entirely in the preserved region or in one directed product $U\times V$ or $V\times U$. Indeed consecutive corners share a coordinate, and the coordinate sets are disjoint. In one product let its last corner in the coordinatewise order have digit sets $A,B$. Subtracting the side in either coordinate gives the same signed base-four difference after dividing by $\lambda$. Two expansions with digits in $\{-1,0,1\}$ are identical if they give the same number, since the largest differing power exceeds twice the sum of all smaller powers. The two subtractions therefore remove a common set $R\subseteq A\cap B$ and add a common set disjoint from $A\cup B$. Positivity forces $R\ne\varnothing$. Both singly shifted corners have intersection size $|A\cap B|-|R|$. This excludes a monochromatic square. Inside the preserved region the original mex rule applies.

## Changing the top gaps

Take $t=m-k-1$ and $M=4^{t+2}$. Use four components of rank $t$ and scale 1 inside a rectangle of sites with $T\ge k$. We first specify their coordinates as offsets in the rectangle. With a common $L\equiv1\pmod4$ put
$$
u_i=L+M\alpha_i,\qquad v_i=L+M\beta_i,\qquad
\alpha=(10,31,70,100).
$$
Use $\beta=(0,11,40,47)$ for the plus sign and $\beta=(0,11,47,40)$ for the minus sign. All intervals of offsets on either axis are disjoint on that axis, since $W_t<M$. The only point of colour $m$ in each directed product is obtained from both full digit sets.

To equalize lower gap histories, let $D$ be the finite set of all offsets
$$
h=M(\alpha_i-\beta_i)+c-d,\qquad c,d\in C_t,
$$
for both choices of $\beta$. They are positive multiples of 4. If $t>0$, insert for each $h\in D$ one common component of rank $t-1$ and scale 1 at offsets $p_h+h,p_h$. Take $p_h\equiv1\pmod4$ positive and recursively large enough to separate all earlier intervals. Choose $L$ after all these intervals. Every relative gap $h$ now occurs earlier at every colour $k+1,\ldots,m-1$, by taking equal digit sets of the appropriate size. For $t=0$ there are no such colours to pad.

Choose $D_0$ covering all offsets and their predecessors in $[0,D_0]$. Apply **patches** with this size to obtain $T\ge k$ on a rectangle with first coordinate in $[X,X+D_0]$ and second in $[Y,Y+D_0]$, where $Y>a+1$ and $\Delta=X-Y>2D_0+2a+2$. The initial windows can be separated by more than the uniform waiting bound. Add $X,Y$ to the respective offsets above. In the two different axis intervals all used offsets are $1\bmod4$, so the predecessor requirement holds. The unused $2$ by $2$ square at offsets $\{2,3\}\times\{2,3\}$ has colour $k$ throughout. This is a genuine failure of mex-freeness at $k$.

The new positive top gaps are exactly
$$
\Delta+M\{10,20,30,53\}\quad\hbox{or}\quad
\Delta+M\{10,20,23,60\}.
$$
The first set contains a progression, and the second is progression-free. The optional older gap $e$ cannot form a mixed progression, by the separation of $\Delta$.

Swapping the two lower groups of coordinates preserves the colour counts in each complete triangular column. All changed positions had baseline value $k$, and the map on digit sets of the second coordinate is a bijection. The padding covers every affected gap for colours strictly between $k$ and $m$. For colour $k$ itself the site one step earlier along that gap already has value $k$ in both arrays. Thus changes in the middle of a column do not change any earlier colour's gap set.

## Ending the capped prefix

Add one common component of rank $t+1$. Its coordinate sets will interlace. For scale $\lambda$ use the offsets
$$
(1+\lambda c-\epsilon,\ 1+\lambda d-\eta),\qquad
c,d\in C_{t+1},\quad \epsilon,\eta\in\{0,1\}.
$$
The number of offsets is independent of $\lambda$. Obtain the waiting bound $w$ for **translated** first. Choose an integer $G$ greater than three times all previous positive top gaps of either array, with $G\ge 3$, and take $\lambda>10(G+2w)$. Apply **translated** with both start coordinates beyond every earlier coordinate by at least 2 and the first start exceeding the second by $G+w$. The returned base $(X',Y')$ has difference
$$
G\le g=X'-Y'\le G+2w.
$$
Use component bases $X'+1,Y'+1$. Different digit sums differ by at least 4, so the coordinate sets are disjoint, separated by more than 1 even across the two sets. The offsets also provide the required side-1 predecessors.

The unique unordered pair of value $m+1$ uses both full digit sets. Its triangular column is $n=X'+1+\lambda W_{t+1}$. All other unordered sites in this component precede it in triangular order. Indeed the largest coordinate is the full first index and the largest possible partner is the full second index. Use $[0,n]^2$ as the finite construction square.

A pair at level $m$ in this component has all but one of its $t+1$ digits in the intersection. The additional positive gaps are therefore
$$
\{g\}\ \cup\ \bigcup_{i=1}^{t+1}\{\lambda 4^i-g,\lambda 4^i+g\}.
$$
These create no progression in the minus array. To check separation, when adjoining a group in $[B,B+R]$ to numbers at most $H$, the two inequalities $B>2H$ and $B>H+R$ exclude mixed progressions. The first excludes a middle term in the old group, the second a middle term in the new group. They hold for the switch group, then for $g$, then for each pair with $B=\lambda4^i-g$, $R=2g$, $H\le \lambda4^i/4+g$. Each new pair has only two elements.

Complete both arrays outside the finite square by the actual mex rule in increasing coordinate sum. Symmetry persists, and induction preserves the clipping at $k$ because all lower colours have exactly their original positions. All later prefixes containing the first $m+1$ fail the cap. The outcomes of $P_m$ differ as stated. For $j<m$, every capped prefix must end before the preserved first $m$ and is identical to the corresponding prefix of $T$.

## Effect on the graph tests

For $k\le m-2$ take the preceding layer $S=\{F\ge m-1\}$ used by the graph tests. Through the finite square every site of value $m-1$ has **no** predecessor triple in $S$. In the old region this follows from the first-$m$ cutoff and mex-freeness at $m-1$. In the new components either singly shifted corner of a full square in $S$ has strictly smaller rank than its tip. All other sites outside the old region have value at most $k$, except for the components.

Consequently $A=S\setminus\operatorname{tip}(S)$ is exactly colour $m-1$. The ordered independent set selects precisely the loops of that colour. Two such loops cannot have an edge of that colour between them, and a higher loop has an earlier witness of that colour. On strict pairs the upper and lower graph predictions therefore coincide with $\{F\ge m\}$. The instability condition never arises before the common final square. That square meets the diagonal since its side $\lambda4^{t+1}$ exceeds $g$, and supplies the required earlier certificate at every later instability. In the plus array the progression precedes any such certificate. In the minus array there is no earlier progression.

This argument isolates a missing hypothesis in a proposed proof method. For example, knowing the earlier gap histories, a stable diagonal computation, and every witness rule still leaves the timing question undetermined if one drops mex-freeness at just one lower colour. It makes no assertion that either outcome can be obtained after restoring the full rule.
