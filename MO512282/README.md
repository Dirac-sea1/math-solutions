# How many shapes can minimize the area of an enclosing triangle?

For a convex polygon $P$ with $N$ vertices, let $f(P)$ count the Euclidean congruence classes of triangles of least area containing $P$. Reflections count as congruences. Each side of a minimizing triangle touches $P$, since otherwise one could move that side inward. This is the convention in [Nandakumar R's MathOverflow question](https://mathoverflow.net/questions/512282/on-convex-polygons-that-have-multiple-least-area-circumscribed-triangles-that-ar).

**The maximum is $1$ for $N=3$ and the continuum $\mathfrak c$ for every $N\ge4$.** A single square already admits a continuous range of different optimal shapes.

The [proof](PROOF.md) also determines every possible count for each fixed $N$. We count only global minimizers.

| Number of vertices | Possible finite counts | Possible infinite counts |
|---|---|---|
| $3$ | $1$ | none |
| $4$ | $1$ | $\mathfrak c$ |
| $N\ge5$ | $1,2,\ldots,\lfloor N/2\rfloor$ | $\mathfrak c$ |

In particular, [a pentagon gives exactly two and a hexagon exactly three](PROOF.md#rational-examples). Both use the fewest possible vertices for their counts. For general planar convex bodies every positive finite count, countable infinity and the continuum occur, even with smooth, strictly convex boundary.

## The maximum in a few lines

A triangle of vertical span $H$ and maximum horizontal section length $W$ has area $WH/2$. Its section lengths rise linearly from zero to $W$ and fall linearly back to zero, allowing one branch to have zero height for a horizontal side. If the triangle contains the unit square $[0,1]^2$, the levels with length at least $1$ span at least one unit. Thus $W>1$ and

$$
1\le H(1-1/W),\qquad
\operatorname{area}\ge \frac{W^2}{2(W-1)}\ge 2.
$$

For $0<s<1/2$, take the triangle with vertices

$$
(-s,0),\qquad (2-s,0),\qquad (s,2).
$$

It has area $2$ and section $[s(y-1),1-(1-s)(y-1)]$ at height $0\le y\le2$. It contains the square. Its longest side has squared length $4+4(1-s)^2$, strictly decreasing in $s$.

For any $N\ge4$, add to the square $N-4$ distinct points

$$
(x,1+x(1-x)/2),\qquad 0<x<1,
$$

and take the convex hull. Strict concavity gives an upper chain through all the added points and the two upper corners. Both bottom corners remain extreme. Since $x(1-x)/2\le\min(x,1-x)$, **the same polygon** lies in every triangle above. The square inside it certifies the minimum.

There are at most $\mathfrak c$ triangles in the plane. For $N=3$ the polygon itself is the unique minimizer, since proper containment between convex bodies strictly increases area.

## Reading and checking

- [Proof of the exact counts and the smooth case](PROOF.md)
- [A short construction for any prescribed finite count with unrestricted vertex count](PROOF.md#a-direct-construction-for-arbitrary-counts)
- [When affine images of regular polygons work](PROOF.md#affine-images-of-regular-polygons)
- [Sources and credits](SOURCES.md), including earlier descriptions of the square and of equal-area sliding
- [Verification](VERIFICATION.md) and [exact checks for the examples](check_examples.py)

The area questions above are resolved by a written proof. Perimeter and inscribed-triangle variants are outside its scope.
