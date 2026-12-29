# Exact counts of optimal shapes

We use the notation and the maximum construction in the [short answer](README.md). All polygons have nonempty interior and are counted by their extreme vertices. An invertible affine map transports the whole set of minimizing triangles bijectively, since it preserves containment and multiplies all areas by the same factor. We check congruence separately after applying such a map.

## How to certify all minima

A minimum exists for any planar convex body (a compact convex set with nonempty interior). If the body contains a disk of radius $r>0$, every vertex of an enclosing triangle of area at most $A$ lies within $A/r$ of the disk center. Indeed, use the disk diameter perpendicular to the direction toward that vertex as a base. Bounded triples of vertices admit convergent subsequences, and containment persists in the limit.

We give short proofs of the classical midpoint and flush-side facts and the sliding argument. See [sources](SOURCES.md) for their history. Call a triangle side **flush** if it contains a polygon edge.

**Contacts.** For a polygon $P$, every side midpoint of a minimizing triangle belongs to $P$. To see this for one side, affinely normalize the triangle to $x,y\ge0$, $x+y\le1$. If the contact set on $x+y=1$ misses the midpoint, convexity puts it strictly on one side of the midpoint. Choose the sign of a small $t$ so that

$$
c(t)=\max_{(x,y)\in P}\bigl((1+t)x+(1-t)y\bigr)\le1-\eta|t|
$$

for some $\eta>0$. This follows by checking the finitely many vertices, since those off the line have strict slack at $t=0$. Replacing the third inequality by the corresponding one with right side $c(t)$ gives area $c(t)^2/(2(1-t^2))<1/2$, a contradiction.

At least one side is flush. Otherwise the only contacts are the three midpoints. Affinely normalize the triangle to be equilateral. Rotate it through a small nonzero angle $t$ about its center and scale by $\cos t$ about that center. Each old midpoint remains on its corresponding side line by projection, and every strict vertex inequality stays strict. This reduces area.

**A fixed base line.** Suppose a triangle containing $P$ has base line $L$, and the midpoints $D,E$ of its other sides lie in $P$. They lie at height $h$ above $L$. Any enclosing triangle with that base line and altitude $H$ must fit $DE$ in its section at height $h$. Thus $H>h$ and

$$
\operatorname{area}\ \ge\ \frac{|DE|H^2}{2(H-h)}
\ \ge\ 2h|DE|.
$$

The given triangle attains both bounds. Equality forces $H=2h$ and the section to be exactly $DE$. If either $D$ or $E$ lies in the relative interior of an edge of $P$, the side through it must follow that edge. This fixes the apex at height $2h$ and hence the entire triangle.

Consequently, to certify a list of equal-area enclosing triangles, it suffices that

1. all three midpoints of each belong to $P$, with at least two in relative interiors of polygon edges, and
2. every polygon edge lies on a side of a listed triangle, or gives a strictly larger lower bound as base line.

Indeed, a global minimizer has some flush side. Its base line then forces precisely the listed triangle for that edge. For the second alternative one can use the displayed bound with *any* segment $DE$ of $P$ parallel to $L$ at height $h>0$.

## The finite upper bound

In coordinates with $L$ given by $y=0$, the maps

$$
(x,y)\longmapsto (x+s(y-h),y)
$$

preserve area and fix $DE$ pointwise. If a minimum has only one flush side, use it as base. The other two sides have only their midpoints as contacts, so all sufficiently small shears of the triangle still contain the fixed polygon. If two distinct minima share a flush edge, the equality conditions above give the same $DE$ and height, so one triangle is such a shear of the other. All intermediate shears still enclose $P$, since each horizontal section translates linearly in $s$.

Either interval gives $\mathfrak c$ congruence classes. The sum of squared side lengths is a quadratic in $s$ with positive leading coefficient. If neither slide is possible, each minimum uses at least two edges and no two minima share an edge. Thus there are at most $\lfloor N/2\rfloor$ minimizing triangles in all. This excludes countably infinite counts for polygons.

For $N=4$ even two minima with finite $f(P)$ are impossible. Each would use exactly two edges, and the third side would meet the quadrilateral at its midpoint, a vertex incident to neither edge. The two flush edges therefore meet. Normalize the first triangle to have vertices $(0,0),(2,0),(0,2)$, with the legs flush. The quadrilateral in cyclic order has vertices

$$
O=(0,0),\quad B=(b,0),\quad D=(1,1),\quad C=(0,c),
$$

where $b,c\ge1$ by midpoint contact. The second triangle must have its flush sides meeting at $D$ along $DB,DC$, with third midpoint $O$. Let $U,V$ be the flush midpoints on $DB,DC$ respectively. Then $U+V=D+O$. Since $U_x\ge1$, $V_y\ge1$ and all coordinates are nonnegative, $U=(1,0)$ and $V=(0,1)$. Thus $b=c=1$, so the normalized quadrilateral is a square. Its infinitely many minimizing triangles pull back to infinitely many distinct minimizing triangles, contradicting the finite bound above.

## Rational examples

In each example the polygon sought is obtained by applying the shear $S(x,y)=(x+y,y)$ to the displayed polygon. Write $T^*$ for reflection in the $y$-axis **before** the shear. Vertex lists specify convex hulls.

**Two classes.** Use the pentagon

$$
P_5=\bigl((-1,0),(1,0),(3/2,1),(0,4/3),(-3/2,1)\bigr).
$$

The two enclosing triangles of minimum area are $T,T^*$, where

$$
T=\tfrac18\bigl((15,14),(-21,6),(5,-6)\bigr).
$$

Both have area $5$. The midpoints for $T$ are $(-1,0)$, $(-3/8,5/4)$ and $(5/4,1/2)$. The last two and their reflections lie in the interiors of the four nonhorizontal edges. The remaining base line $y=0$ gives area at least $2\cdot1\cdot3=6$ using the section at height $1$. After $S$, the longest sides have squared lengths $125/4$ and $397/16$.

**Three classes.** Use the hexagon

$$
P_6=\bigl((0,0),(2,6),(1,12),(0,13),(-1,12),(-2,6)\bigr).
$$

Its three minima have area $54$ and are $U,V,V^*$, where

$$
\begin{aligned}
U&=\bigl((-3,0),(3,0),(0,18)\bigr),\\
V&=\tfrac14\bigl((-11,63),(-5,-15),(13,39)\bigr).
\end{aligned}
$$

The midpoints for $U$ are $(0,0)$ and $(\pm3/2,9)$. For $V$ they are $(-2,6)$, $(1,3)$ and $(1/4,51/4)$. The last two in each list, together with the reflections of the last two for $V$, lie in the interiors of all six edges. After $S$, the longest sides have squared lengths $765$, $2817/4$ and $3285/4$.

For both examples one can check containment by taking the signed determinants of each oriented triangle side with every polygon vertex. [Exact arithmetic checks](check_examples.py) reproduce the data. The fixed-base argument proves exhaustiveness.

## Exactly k classes on 2k vertices

We construct a $2k$-gon for every $k\ge3$. Start with $k$ equilateral triangles of inradius $1$. From each keep two side inequalities to define the polygon. The midpoint of the omitted side must be a vertex of the polygon. The other two midpoints must lie strictly inside their edges. These conditions make the fixed-base certificate apply.

Write $u(t)=(\cos t,\sin t)$ and let $R_t$ denote rotation through $t$. Put $a=2\pi/3$ and $d=a/k$. Choose signs $s_0,\ldots,s_{k-1}$ whose sum is $-1$ modulo $3$ as follows.

| $k$ modulo $3$ | First $k-1$ signs | Last sign |
|---|---|---|
| $0$ | $-$ | $+$ |
| $1$ | $+$ | $-$ |
| $2$ | $+$ | $+$ |

Take positive gaps $d_i$ close to $d$, indexed by $0\le i<k$, with $\sum_i d_i=a$. Set

$$
\theta_0=0,\qquad \theta_{i+1}=\theta_i+s_i a+d_i,\qquad n_i=u(\theta_i).
$$

Thus $n_k=n_0$. Triangle $i$ has center $c_i$ and its three side inequalities are

$$
v\cdot(x-c_i)\le1,\qquad v\in\{n_i,R_a n_i,R_{-a}n_i\}.
$$

Omit the one with normal $n_i$. In circular order the full list of $3k$ normals consists of three copies of the successive gaps $d_0,\ldots,d_{k-1}$, since their directions modulo $a$ are the partial sums of the gaps. No two omitted normals are neighbors, by the sign steps. The neighbors of $n_i$ are retained normals from triangles $i-1$ and $i+1$, with indices taken cyclically.

### Midpoint contacts

Define

$$
r(t)=\frac{1-\cos t}{1/2+\cos t},\qquad
c_0=r(d)n_0,\qquad
c_{i+1}-c_i=r(d_i)(n_{i+1}-n_i).
$$

We require $c_k=c_0$. First take all gaps equal to $d$, so $c_i=r(d)n_i$ and closure holds. The retained lines are tangent to the circle of radius $b=1-r(d)/2>0$ about the origin. Their maximum angular gap is at most $2d<\pi$, so their half-planes enclose a bounded polygon.

The omitted midpoint $c_i+n_i$ has radius $1+r(d)=b/\cos d$. It lies on the two neighboring lines and strictly inside every other retained half-plane. Each retained midpoint $c_i+v$ lies on its own line at distance $\sqrt3\,r(d)/2$ from the point of tangency. This is strictly less than $b\tan(d/2)$, since the ratio is $\tan d/\sqrt3<1$. Even with **all** $3k$ tangents at radius $b$, the distance from tangency to either endpoint of a side would be $b\tan(d/2)$. The retained midpoint therefore lies strictly inside its polygon edge.

These strict inequalities persist for all sufficiently small variations satisfying closure. The two required incidences at every omitted midpoint persist **exactly**. Indeed, the next normal $v=R_{d_i}n_i$ is retained from triangle $i+1$, and

$$
v\cdot(c_i+n_i-c_{i+1})
=\cos d_i+r(d_i)(1/2+\cos d_i)=1.
$$

The same identity with the two indices interchanged and the angle reversed gives the preceding incidence at $c_{i+1}+n_{i+1}$. The omitted inequality follows from the two neighboring ones, since the three lines meet there and the omitted normal lies strictly between the other two across a gap smaller than $\pi$.

Thus the polygon has exactly $2k$ edges, and exactly the $k$ given triangles minimize area. They all have area $3\sqrt3$. We next make their shapes distinguishable by a single affine map.

### Separating the orientations

It suffices that the $\theta_i$ be distinct modulo $\pi/3$. Then the triangles have pairwise disjoint sets of unoriented side directions. Rotate the whole configuration through $\phi$ and stretch the horizontal coordinate by $2$. A side with unit normal $u(t)$ then has squared length $12(1+3\sin^2(t+\phi))$. Two nonparallel sides give equal lengths for only finitely many $\phi$ modulo $\pi$. Avoid these finitely many angles for all pairs.

At equal gaps, $\theta_i\equiv 2i(\pi/3)/k\pmod{\pi/3}$. For odd $k$ this suffices. For even $k$, the only coincidences modulo $\pi/3$ at equal gaps come from opposite indices. We must make each sum of $k/2$ consecutive gaps different from $a/2$ while keeping closure.

On the hyperplane $\sum_i d_i=a$ the closure equation in $\mathbb R^2$ is

$$
F=\sum_i r(d_i)(n_{i+1}-n_i)=0.
$$

Write $b_i=n_{i+1}-n_i$ at equal gaps. There the derivative in a direction $w$ with $\sum_i w_i=0$ is $r'(d)\sum_i w_i b_i$. Indeed, the terms differentiating the normals telescope and $r'(d)>0$. The first $k-1$ vectors $b_i$, viewed as points, are distinct on a circle centered at zero. This follows because the first $k-1$ sign steps are identical and the $n_i$ are distinct. Hence three of these points are noncollinear and the derivative has rank two. The implicit function theorem gives a smooth solution manifold with tangent space

$$
W=\{w:\ \textstyle\sum_i w_i=0,\quad \sum_i w_i b_i=0\}.
$$

For even $k\ge6$ no sum over a block of $k/2$ consecutive indices vanishes identically on $W$. Otherwise its indicator vector would belong to the row span of these constraints, so its entries would be the values of one affine function on the $b_i$. Either the block or its complement avoids the last index and contains at least three noncollinear points. Constancy there would force constancy everywhere.

For $k=4$ the normal angles are $0,150,300,450$ degrees. Here $b_1$ and $b_3$ are respectively $(1+\sqrt3)/2$ and $1$ times $(1,-1)$. Set $w_0=w_2=1$ and solve

$$
w_1+w_3=-2,\qquad w_1 b_1+w_3 b_3=b_1+b_3.
$$

The two distinct multiples give a unique solution. It belongs to $W$ because $\sum b_i=0$, and neither $w_1$ nor $w_3$ equals $-1$. All consecutive pair sums are nonzero.

In either case choose $w\in W$ with all such sums nonzero, using that finitely many proper subspaces cannot cover a real vector space. Along a curve in the solution manifold with velocity $w$, all the required sums move away from $a/2$ for sufficiently small nonzero parameter. All other pairs remain separated. This completes the even case.

## Increasing the number of vertices

In each finite construction above there are $k$ minimizing triangles. Each has at least two side midpoints in relative interiors of polygon edges. At most $k$ polygon vertices are therefore side midpoints of any minimum, leaving a vertex free to cut off. This also holds for a triangle, which gives the starting example for one class.

Cut off such a vertex by a line with fixed outward normal strictly inside its normal cone, avoiding all outward side normals of the finitely many minima. A sufficiently small cut adds one vertex to the count, preserves all midpoint contacts and keeps the interior contacts interior.

To see that no new minimum appears, suppose the contrary along cuts tending to zero. The new minima have areas bounded above by the old minimum. The cut polygons contain a common disk, so by compactness a subsequence of the new triangles tends to a triangle containing the original polygon, since the cut polygons converge to it. The area bound makes that limit an original minimum. Each new triangle has a flush side. Pass to a subsequence using the same old edge line or the new cut line. The latter is impossible by the choice of normal. On an old line the limiting triangle still supplies its two opposite midpoints after every sufficiently small cut, at least one of them interior to an edge. The fixed-base bound and uniqueness then force the new triangle to equal that old minimum, a contradiction. Thus all and only the original minima persist. The new vertices are unused as midpoints, so the cut can be repeated.

Together with the [continuum construction](README.md#the-maximum-in-a-few-lines), this proves the table.

## A direct construction for arbitrary counts

When the vertex count is free there is a simpler way to obtain any prescribed $k$. We also use it for smooth bodies.

The minimum area of a triangle containing the unit disk is $3\sqrt3$. For an enclosing triangle with angles $A,B,C$ and inradius $R\ge1$ the tangent length formula gives

$$
\operatorname{area}
=R^2\bigl(\cot(A/2)+\cot(B/2)+\cot(C/2)\bigr)\ge3\sqrt3
$$

by strict convexity of cotangent on $(0,\pi/2)$. Equality requires an equilateral triangle with the unit disk as incircle. Indeed, the three distances from the disk center to its sides are at least one, with weighted average $R$ when weighted by the side lengths.

Write $T(t)$ for such a triangle with outward normal angles $t,t+a,t+2a$, where $a=2\pi/3$. Under the stretch $(x,y)\mapsto(2x,y)$ its longest side has squared length $12(1+3\sin^2(t+2a))$, strictly increasing on $0\le t\le\pi/6$.

For $j=1,\ldots,k$ take $t_j=j\pi/(6k)$. Intersect the $T(t_j)$ and then apply the stretch. Before stretching, all $3k$ tangent lines give edges, since each disk contact point lies strictly inside every other half-plane. These are the only directions in which the polygon touches the disk. Consequently the only enclosing triangles attaining $3\sqrt3$ are the $k$ selected ones. After stretching they give exactly $k$ classes.

## Affine images of regular polygons

Here is the precise reach of [Elkies's suggestion](SOURCES.md#problem). For a regular $N$-gon with $N=3m$, the largest count over invertible affine images is $m/\gcd(m,2)$. For $3\nmid N$, every such image has continuum many classes.

**If $N=3m$**, take inradius one and outward normals at $2\pi j/N$. By the disk argument the minima are precisely $T(2\pi j/N)$ for $0\le j<m$. When $m$ is even, indices differing by $m/2$ give centrally reflected triangles, which remain congruent after any affine map. All remaining pairs have disjoint sets of unoriented side directions. Rotate through $\phi=\pi/(4N)$ and stretch horizontally by $2$. Nonparallel sides with normal angles $t,t'$ from the list cannot acquire equal lengths, since $t+t'+2\phi$ cannot be a multiple of $\pi$. This proves the formula. In particular the nonagon gives three, and a regular $6k$-gon gives any prescribed $k$ after this transformation.

**If $3\nmid N$**, put $d=\pi/N$ and use vertices $v(t)=(\sin t,-\cos t)$ at odd multiples of $d$. Let $M$ be the midpoint of the bottom edge $v(-d)v(d)$. One of $2\pi/3\pm d/3$ is an odd multiple $t$ of $d$. Write $v(t)=M+(p,q)$, with $p,q>0$. Use the triangle with vertices

$$
M+(\pm2p,0),\qquad M+(0,2q).
$$

Its right sloping side has midpoint $v(t)$ and outward normal $(q,p)$. If $\beta$ is the direction angle of $(p,q)$, then $|\beta-t/2|<d/2$. Indeed, this vector is the average of the two chord vectors from $v(\pm d)$ to $v(t)$, of directions $(t\pm d)/2$. The normal thus points along $v(\pi-\beta)$, where

$$
|\pi-\beta-t|\le |\pi-3t/2|+|t/2-\beta|<d.
$$

It supports the polygon uniquely at $v(t)$. Reflection gives the other sloping side. The fixed-base bound proves optimality for the bottom edge, and by symmetry all edge lines give the same optimum. Since a global minimum must be flush, our triangle is one. It has only one flush side, a property preserved under invertible affine maps, so the slide applies throughout.

## Smooth convex bodies

Let $E$ be any nonempty compact subset of $[0,\pi/6]$. We realize exactly $|E|$ classes. Choose a smooth nonnegative function $g$ of period $a$ whose zero set modulo $a$ is $E$. For example, on the circle of length $a$ cover the complement by countably many open intervals with closures in the complement. Sum smooth bumps positive on these intervals and zero outside them, scaling the $j$th so that all derivatives through order $j$, including order zero, have norm at most $2^{-j}$.

For small $\epsilon>0$ let $h=1+\epsilon g$, so $h+h''>0$. The curve

$$
X(t)=h(t)u(t)+h'(t)u'(t)
$$

bounds a smooth strictly convex body with support function $h$. Indeed $X'=(h+h'')u'$, so for each $s$ the function $u(s)\cdot X(t)$ has its unique maximum modulo $2\pi$ at $t=s$, of value $h(s)$. Thus the curve traces the boundary of its convex hull, which contains the unit disk.

Our body contains the disk and is enclosed by every $T(t)$ with $t\in E$. By the disk equality case these are precisely its minimizing triangles, since all three support values must be $1$. The same stretch therefore gives exactly $|E|$ classes.

This realizes every positive finite cardinal, countable infinity (use a convergent sequence and its limit), and the continuum. These exhaust the possibilities. The sorted side-length triples of minimizing triangles form a nonempty compact subset of $\mathbb R^3$ by the compactness argument above. An uncountable compact set contains continuum many points. Indeed, only countably many points can have a neighborhood meeting the set countably, by second countability. Around two other points take disjoint closed balls of arbitrarily small radius, each meeting the set uncountably. Iterating with diameters tending to zero embeds the binary sequences in the set.
