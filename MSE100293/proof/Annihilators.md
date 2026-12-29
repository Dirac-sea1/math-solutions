# Periodic replacement in planar exact covers

## Main results

Write $G=\mathbb Z^2$. A binary array $a:G\to\{0,1\}$ has a **nonzero annihilator** if, for some finitely supported $f:G\to\mathbb Z$ other than zero,

$$
(f*a)(x)=\sum_z f(z)a(x-z)=0 \qquad(x\in G).
$$

We use the ring $\mathbb Z[X^{\pm1},Y^{\pm1}]$ for such kernels, identifying a monomial with a translation. An array is **fully periodic** if it is invariant under some $qG$, $q\ge1$. A single period means invariance under one nonzero translation.

**Theorem 1 (exact cover).** Let $F_1,\dots,F_m$ be nonempty finite subsets of $G$. The following are equivalent.

1. There is a fully periodic tiling by translates of these shapes.
2. There is a tiling in which each placement indicator $a_i$ has a nonzero annihilator.
3. There is a tiling in which, with at most one exception, the indicators $b_i$ of the cells covered by shape $i$ have nonzero annihilators.

Here a tiling means that

$$
\sum_{i=1}^m 1_{F_i}*a_i=1,\qquad b_i=1_{F_i}*a_i.
\tag{1}
$$

The shapes may be disconnected. There is no requirement that all types occur. The new solution need not preserve the old frequencies, the original annihilators, or additional constraints on assemblies of tiles.

**Theorem 2 (systems).** More generally, take finitely many binary unknowns $a_i$ on $G$ and finitely many equations of the form

$$
\sum_{(i,d)\in L_j} a_i(x+d)=1 \qquad (x\in G),
\tag{2}
$$

where each $L_j$ is a finite list. If a solution exists in which each $a_i$ has a nonzero annihilator, there is a fully periodic solution of (2).

The theorem for systems will be proved first. The argument uses the structure of individual binary arrays from Greenfeld and Tao, [*Some variants of the periodic tiling conjecture*](https://arxiv.org/abs/2505.06757), especially §8. The key issue here is to keep **all** equations (2) intact while changing several unknowns. We give the needed simultaneous version of the normal form below, with an elementary way of avoiding exceptional sites. We then use level one to separate the equations and remove the nonperiodic terms in pairs. The scalar periodicity theorem alone would not justify independent replacements.

## 1. A simultaneous normal form

**Lemma 3.** Under the hypothesis of Theorem 2 there is a solution of (2) and a common positive integer $q$ such that each array

$$
u_{i,r}(t)=a_i(r+qt),\qquad r\in\{0,\ldots,q-1\}^2,\quad t\in G,
$$

is of one of the following kinds.

* **S.** The array has a nonzero period. This includes constant arrays.
* **E.** Its mean on $\{1,\ldots,N\}^2$ tends to $1/2$, and on every progression $t_0+nh$, $n\ge1$, $h\ne0$, its mean exists and belongs to $(0,1)$.

In particular, a type E array has no nonzero period, and it is never constant on an infinite arithmetic progression. These properties and the mean on squares also hold for each fixed translate of the array.

### 1.1 Bounded directional summands

Start with the given joint solution. For each array separately write $a=a_i$, and translate its annihilating kernel $f$ so that $f(0)\ne0$. For every prime $p>\sum_z |f(z)|$, the $p$-fold convolution power of $f$ annihilates $a$. Modulo $p$ that power is the dilation putting coefficient $f(z)$ at $pz$, by the binomial theorem. Since the sum against a binary array has absolute value less than $p$, the dilated kernel annihilates $a$ over the integers as well. Iterate this argument. For $M$ the product of the primes at most $\sum_z |f(z)|$, every dilation factor $1+kM$, $k\ge0$, works.

Average the resulting identities for $0\le k<N$. Take a subsequence along which all the bounded averages of $a(x-(1+kM)z)$ converge for all $x,z$ in question, by a countable diagonal argument. For $z\ne0$ the limit has period $Mz$ by telescoping. Isolating the term $f(0)a(x)$ and combining parallel directions gives

$$
a=\sum_{w\in W} g_w ,
$$

where $W$ consists of pairwise nonparallel primitive integer vectors and each bounded real $g_w$ has period $m w$ for a common $m>0$. If the sum is empty, $a=0$.

For each $w$ take a pointwise subsequential limit $\psi_w(x)$ of averages of $a(x+kmw)$, taking the same subsequence for all the $g_v$ in this average. Then $0\le\psi_w\le1$ and $\psi_w$ has period $mw$. The contribution of $g_w$ is unchanged. The contribution of each $g_v$ for $v\ne w$ has both periods $mw,mv$, hence is fully periodic. Consequently

$$
a=c+\sum_{w\in W}\psi_w
\tag{3}
$$

for a fully periodic real array $c$. Take a common $q_0$ for all the arrays so that all the $c$ have period lattice $q_0G$ and all the summands have the indicated periods $q_0 w$. The sets $W$ can differ between arrays.

### 1.2 Residue classes and polynomial phases

On $r+q_0G$, in the coordinate $t$ with $x=r+q_0t$, $\psi_w$ depends only on $n=\det(w,t)\in\mathbb Z$, since $w$ is primitive. Write this function as $U_w(n)$. In (3) modulo $1$ the left side vanishes and $c$ is constant. For a fixed $w$, take one difference in an integer multiple of each other direction $v$, choosing the multiples so the increment in $\det(w,t)$ is the same positive integer $D$ for all $v\ne w$. Each difference kills the corresponding summand. Thus $\Delta_D^{|W|-1}U_w=0$ modulo $1$ if $|W|\ge2$. If $|W|=1$, $U_w$ is constant modulo $1$.

On each class modulo $D$ this gives a polynomial modulo $1$, by the finite difference formula with binomial coefficients and real representatives of the initial differences. The formula extends to negative integers as the recurrence works in both directions. After a common subdivision into finer square lattice cosets, each $U_w$ is polynomial modulo $1$ in the new coordinate $\det(w,t)$. Subdivide again by multiples of denominators of the rational coefficients. In each substitution $n=b+kt$, the positive powers arising from a rational coefficient now have integral coefficients and can be dropped modulo $1$. The highest irrational coefficient of positive degree, if present, remains irrational. Since $0\le U_w\le1$, we have on each new coset one of three alternatives.

* $U_w$ is constant.
* $U_w$ is $\{0,1\}$-valued.
* $U_w(n)=p_w(n)\bmod 1$ for a nonconstant real polynomial with irrational leading coefficient, with equality understood in $\mathbb R/\mathbb Z$.

These alternatives persist under further subdivision, allowing binary terms to become constant. Fix a common modulus $q$ for them, large enough that $qG\subset q_0\mathbb Zw+q_0\mathbb Zv$ for each pair of nonparallel directions of any one array. This is possible because those subgroups have finite index.

### 1.3 A common shift limit

Here we change the original solution only by a limit of **joint** translations by vectors of $qG$. Such limits retain (2). We arrange two additional properties.

First, on a coset with a binary term $\psi_w$, if this term is nonconstant after taking the limit, then $a=\psi_w$ throughout that coset. To see this, fix two sites $x,y$ in that coset. Consider shifts $s$ for which the values of $\psi_w$ at $x+s,y+s$ are $1,0$, respectively, but the values of $a$ there are not $1,0$. This exceptional set has density zero in growing squares of shifts $s\in qG$.

Indeed, first allow all $s\in G$ and work along a progression of shifts with step $q_0w$. The condition on the two values of $\psi_w$ persists along it. When this condition holds, sum

$$
1-a(x+s)+a(y+s)
$$

along any finite segment of the progression. The constant term in (3) cancels. For each $v\ne w$, the two sequences of values of $\psi_v$ differ by a fixed shift of the progression index because $y-x\in q_0\mathbb Zw+q_0\mathbb Zv$. Their difference therefore telescopes to a sum bounded independently of segment length and starting point. The displayed expression is a nonnegative integer and is positive at each exception. Only a bounded number of exceptions can occur on any segment. A square of side $O(N)$ meets $O(N)$ such progressions, by counting transverse integer coordinates and the $q_0$ residue classes along each line. Restricting to $s\in qG$ still gives density zero. The reversed order of $x,y$ works too.

Second, at every site belonging to a polynomial term we arrange that its limit lies strictly inside $(0,1)$. For each such site and term assign a small positive $\epsilon$ with the sum of all $2\epsilon$ less than $1/2$. Over $s=qz$ with $z\in\{1,\ldots,N\}^2$, the fraction for which the value is within $\epsilon$ of an endpoint tends to $2\epsilon$. This follows from Weyl equidistribution applied to $p_w(n+\det(w,z))$, which has an irrational coefficient of positive degree.

List the countably many requirements of both kinds. For every finite initial list a sufficiently large square contains a good shift, by the union bound. Take shifts satisfying longer and longer lists and pass to a subsequence with pointwise limits of all arrays and summands. Also pass to limits of the coefficients modulo $1$ of each translated polynomial on each coset, in the finite product of the corresponding circles. The leading coefficients stay fixed modulo $1$, so remain irrational. The limits still obey (3). For a binary term, differing values at two fixed sites of the limit eventually occur exactly at those sites of the translated arrays, so the first property follows. For a polynomial term the limiting values are now the ordinary fractional parts, with no ambiguity at the endpoints.

### 1.4 The two possible kinds

In one coset, if a binary summand remains nonconstant, the first property gives kind S. Otherwise absorb constants in (3). With no remaining summands the result is constant. In the remaining case we have

$$
u(t)=c_*+\sum_{j=1}^l \{p_j(\det(w_j,t))\},\qquad l>0,
\tag{4}
$$

where the leading coefficients are irrational and each fractional part is strictly between $0$ and $1$. As in the moment argument in Greenfeld–Tao §8, each term has mean $1/2$ and variance $1/12$ over growing squares, and two distinct terms are asymptotically uncorrelated. For the latter assertion, any nonzero integer combination of the two phase polynomials has an irrational nonconstant coefficient. Restrict to a line in the direction killing one phase and retaining the other with nonzero multiplier. The assertion follows from the nonparallel directions and irrational leading coefficient. Weyl's criterion therefore gives joint uniform distribution. The limiting variance of the binary $u$ is $l/12\le1/4$, so $l\le3$.

The sum of the polynomials in (4) is constant modulo $1$. One term alone is impossible. If there are at least two, eliminate all but one by taking one difference in each other direction. This gives a polynomial difference of order $l-1$ vanishing modulo $1$ at all integers, with nonzero increments. If the original degree were at least $l-1$, the difference would have an irrational leading coefficient, impossible for a polynomial taking integer values at every integer (use successive differences). Thus $l=2$ is impossible and for $l=3$ all the polynomials are linear. Equality in the variance bound gives mean $1/2$ and $c_*=-1$.

On any progression of nonzero step, at most one phase is constant. Each other phase has irrational slope and contributes mean $1/2$. The mean of $u$ is therefore either $1/2$ or the value of a single constant fractional part, which lies strictly between $0$ and $1$. This proves Lemma 3.

## 2. Keeping the cover exact

Apply Lemma 3 and split each equation of (2) into its $q^2$ residue classes. We obtain finitely many rows of the form

$$
\sum_{(\nu,d)\in L} u_\nu(t+d)=1 \quad(t\in G)
\tag{5}
$$

in the residue variables $\nu=(i,r)$. All shifts in these rows are integral. An occurrence represents one term of the list, counting multiplicities.

**Removing type E.** If an equation has any E occurrence, it has no nonzero S occurrence. A nonzero S occurrence takes value $1$ on a whole arithmetic progression, forcing the E occurrence to vanish there, which is impossible. Taking means on squares in (5) shows that the number of E occurrences must be exactly two. Each such row therefore equates one E array to a translate of the complement of another.

Form a finite undirected graph with one vertex for each E variable and one edge for each such row. An odd closed walk would give $u(t)=1-u(t+d)$ for some E variable and some $d\in G$. For $d=0$ this contradicts binarity. Otherwise $2d$ is a nonzero period, also impossible. In particular loops cannot occur. The graph is bipartite, so we can put a constant $0$ or $1$ at each E variable by a proper two-coloring. This preserves every row at once.

**Periodizing the remaining variables.** Each variable now has a period. Assign each a single period direction, arbitrary for constants. Group parallel directions, taking a common period $v_j$ in each group $j$. In a given row let $g_j(t)$ be the sum of the terms from group $j$. These are disjoint binary indicators partitioning $G$, with periods $v_j$. They are all fully periodic. Indeed, choose $kG$ inside every $\mathbb Zv_j+\mathbb Zv_{j'}$ for distinct groups (use $k=1$ with one group). Two points in the same $kG$ coset cannot have different active groups, since their corresponding period lines would have to meet. This proves the assertion for all rows.

For one group keep its prescribed sums $g_j$ in every row. The system now has a solution invariant under $v_j$, with fully periodic right sides also invariant under $v_j$. Write $v_j=mw$ with $w$ primitive and extend $w$ to an integral basis $(w,w')$. At each transverse coordinate along $w'$ record the values of every variable at the $m$ positions modulo $v_j$. This is a finite alphabet on a line. Each equation is local in that line, with prescribed right sides of a common finite period. Choose two indices of the same phase with identical radius-$R$ windows, at distance greater than $2R$, where $R$ dominates all transverse shift magnitudes. Such indices exist by pigeonholing. Repeat the intervening word, including the first index and excluding the second. Every constraint crossing the join sees the original values by the window equality. Thus this group now has two independent periods and keeps every $g_j$ unchanged. Do this for all groups, then intersect the finitely many period lattices. Reassembling the original residues gives a fully periodic solution of (2). This proves Theorem 2.

## 3. Consequences for a rotating tile

Equation (1) is an instance of (2). A fully periodic array has a nonzero annihilator, as does any convolution of it with a finite kernel. More generally a finite sum of arrays with nonzero annihilators has one, by multiplying the kernels. This product is nonzero because the Laurent polynomial ring is an integral domain. In condition 3 of Theorem 1, the missing $b_i$ is $1-\sum_{j\ne i}b_j$, so it too has a nonzero annihilator. If $f_i*b_i=0$, then $f_i*1_{F_i}$ is a nonzero annihilator of $a_i$. The implications now give Theorem 1.

For a polyomino $P$, take one representative $F_i$ of each distinct quarter-turn up to translation, at most four. No reflection is needed. Every tiling in the question gives (1) and conversely. For the forward direction a nonempty finite shape has no nonzero translation symmetry, so the placement relative to its selected representative is unique. Thus **any one of the three conditions gives arbitrarily large connected supertiles of $P$** by the connected transversal argument in [Periods.lean](Periods.lean). They tile by translations alone. Only the geometric one-period implication is formalized there.

The criteria include these special cases.

1. For each but possibly one orientation the cells it covers form a finite disjoint union of sets with a single period each, possibly in different directions. A product of differences annihilates their indicator. This hypothesis concerns the cells, with no imposed period on their partition into tiles.
2. For each but possibly one orientation $i$ there is a nonempty finite domain $D_i$ on which $b_i$ has at most $|D_i|$ distinct translated patterns. These binary vectors lie in a proper rational affine hyperplane. Clearing denominators gives a nontrivial linear combination of translates equal to a constant. A difference then gives a nonzero annihilator. The domains may be different and need not be convex.
3. If exactly two types occur, it suffices for the unlabelled placement array $a_1+a_2$ to have a nonzero annihilator. Subtract $1_{F_2}*(a_1+a_2)$ from (1). The resulting right side has a nonzero annihilator, and the left side is $(1_{F_1}-1_{F_2})*a_1$ with nonzero kernel. Theorem 1 applies. Representatives can be chosen to contain the origin so the unlabelled array is binary.

Conversely, in **every** tiling of a counterexample to the original question, at least two of the orientation cell indicators must have no nonzero annihilator. For each such indicator its translated patterns on **every** finite nonempty domain must affinely span the whole rational coordinate space. This is a necessary obstruction, not a construction of a counterexample. Equation (1) alone gives one relation between different indicators and does not give the separate relations required above. Nor does a failure of periodicity by itself exclude every larger tile.

### Example with no monochromatic progression

Even when neither orientation region contains a whole arithmetic progression, the test can apply to the supplied tiling. Take the domino and partition the plane into $2\times2$ squares based at $(2i,2j)$. In each square choose the horizontal pair when $u(i,j)=1$ and the vertical pair when $u(i,j)=0$, where, for $\alpha=\sqrt2$,

$$
u(i,j)=\{\alpha i+1/3\}+\{\alpha j+1/3\}
       -\{\alpha(i+j)+2/3\}.
$$

This is binary since it is the carry in adding two fractional parts. Its three terms have periods $(0,1),(1,0),(1,-1)$, respectively. Taking the product of the differences in the doubled directions therefore annihilates both orientation cell indicators. On any progression of nonzero step $(a,b)$ in the block coordinates, if $ab(a+b)\ne0$ the mean is $1/2$. If one of $a,b$ is zero, the mean is the corresponding constant positive fractional part. If $a+b=0$, it is one minus the third fractional part. In all cases the mean is strictly between $0$ and $1$. A progression of cells has a subprogression stepping by twice its step with fixed offset inside the blocks, so it cannot be monochromatic either. This example illustrates a distinction between hypotheses on a given tiling. The domino itself of course has easy periodic tilings.

### Additional linear information

The criterion can be used with linear observations other than the individual orientation regions. Suppose there are $m$ observations $\sum_i H_{ji}*a_i$, each with a nonzero annihilator, where the entries of $H$ are finite integer kernels. If $\det H$ is not the zero Laurent polynomial, multiply by the adjugate and use a common product of the annihilators. This gives a nonzero annihilator for each $a_i$. The cover row in (1) is always available as one observation. For instance a further row may come from counting matching marks on exposed edges when a separate geometric argument proves that all legal neighbors match them. No such extra rows are assumed for a general tile.
