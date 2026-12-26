# A loss of radius before rounding

[Read the eight-page proof](Rounding.pdf) · [TeX source](paper/Rounding.tex) · [Sources and statements](SOURCES.md) · [Reproduce the files](VERIFICATION.md)

Rotate a copy of a planar convex body about its current area centroid and intersect it with the original. Recompute the centroid after each step. Can repeated independent uniform rotations leave just a point? The almost-sure positive-radius conjecture in [MathOverflow 265431](https://mathoverflow.net/q/265431) remains open here.

## The obstruction

For each fixed loss coefficient $C>0$, there is a probability $p_C>0$ such that for every sufficiently small $\delta>0$ one can choose a smooth strictly convex body between the concentric disks of radii $1$ and $1+\delta$ with centroid zero. With probability at least $p_C$, **no time** on the trajectory satisfies both tests below.

1. About the current centroid, the outer radius is at most $1+\delta/2$ times the inner radius.
2. The inner radius is at least $1-C\delta$.

The body is chosen before the random angles. A single interval restriction on each of finitely many angles causes the failure. Before a controlled time, the radial oscillation is still too large. From then on, the area is too small to contain the required disk anywhere. All later rotations are unrestricted.

The proof constructs a centered angular profile whose shape changes slowly under intersection and recentering, while its mean decreases on every controlled step. Smoothing and explicit error estimates realize the behavior with actual smooth initial bodies. The quantitative statement and constants are on page 1.

## Scope

The written argument refutes three sufficient estimates in the [reduction tree](https://lefttosolve.com/p/mo-265431). Their exact identifiers and authors are in [SOURCES.md](SOURCES.md). It leaves the weaker uniform survival step R1.H4 and the original conjecture unresolved. Even on the exceptional event, a smaller disk could survive.

This edition contains a mathematical argument reviewed internally using OpenAI Codex. It has no Lean certificate or official verdict. No computation is used as a premise in the proof. The numerical figure illustrates the ordering of cells.
