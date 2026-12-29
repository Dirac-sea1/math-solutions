# Larger polyominoes from planar exact covers

**Partial result for [gerdur's question](https://math.stackexchange.com/questions/100293/tiling-with-polyominos).** If a plane-tiling polyomino $P$ has a tiling with even one nonzero translation symmetry, then there are arbitrarily large connected polyominoes $Q$ tiled by copies of $P$ that themselves tile by translations. The same conclusion holds under a criterion on the separate orientation patterns in a tiling. **The unrestricted question remains open here.**

The motions are quarter turns and integer translations. All tiles are finite, nonempty and connected by sides. No extra assumption on holes is made. The question asks for some $Q$ of area greater than $|P|$, with no prescribed number of copies or obligation to group the initial tiling.

## Results and dependencies

1. [Periods.lean](proof/Periods.lean) gives a Lean proof of the single-period case. For some integer $n>0$ and every integer $k>0$, there is a connected union of whole copies meeting every cell residue class modulo $kn$ exactly once. Its area is $(kn)^2$.
2. [Refinement.lean](proof/Refinement.lean) proves that a periodic tiling by a larger tile passes down to its constituent tile. Consequently, the original assertion is equivalent to asking whether every plane tile with **no periodic tiling** can tile a larger plane tile with **no periodic tiling**.
3. [Periodic replacement in planar exact covers](proof/Annihilators.md) is a mathematical proof in prose. A finite system of translation-invariant exact-one equations in binary arrays has a fully periodic solution if it has a solution in which each unknown satisfies some nonzero finite linear relation among its translates. The relations may differ between unknowns. In particular it suffices that, in one tiling, the cell indicators of all but one of the distinct orientations satisfy such relations. The [domino example](proof/Annihilators.md#example-with-no-monochromatic-progression) illustrates why the criterion need not require any period of the supplied tiling.

Thus in any counterexample, **every** tiling would have at least two orientation cell indicators whose translated patterns have full rational affine span on every finite nonempty domain. This is an obstruction only. The exact-cover equation jointly constrains the orientations but need not supply separate relations for the particular placement arrays initially given.

## How the geometric construction works

At a cell, record its entire tile with that cell moved to the origin. Only finitely many records are possible. Local agreement means that moving within a recorded tile gives the same tile with a new origin.

Let $v$ be a nonzero period and put $h(x)=\det(v,x)$. A strip of bounded $h$-width has only finitely many cells modulo $v$. Choose a width covering all $h$-displacements within a tile. Among widely separated transverse shifts by multiples of the quarter turn of $v$, two such strips have the same records. Repetition of the intervening region respects every tile crossing the join by the agreement of records. This yields a second independent period. The period lattice contains $n\mathbb Z^2$ for some $n>0$.

Take any positive multiple $s$ of $n$. A single tile injects into the cell residues modulo $s$, since a collision would give it a nonzero translation symmetry. Start with the tile at the origin. Grow a connected union of whole tiles while retaining injectivity. If some residue is missing, a grid path supplies a missing residue adjacent to a represented one. Lift this edge from the chosen representative in the patch. The entire new tile avoids all previously used residues. Indeed a collision would translate it by an $s\mathbb Z^2$ vector to a tile of the patch, putting even the missing residue there. The growth terminates with one representative per residue. Translation by $s\mathbb Z^2$ now tiles the plane. Taking $s$ large ensures strict enlargement, even if the first period quotient had only one tile.

Conversely, apply this construction to a periodic larger tile $Q$. Subdivide each $Q$ in the resulting finite patch using a fixed dissection into copies of $P$, transported by the motion of that occurrence. Repeating the subdivided patch gives a periodic tiling by $P$.

See [sources and credits](SOURCES.md) and [verification and replay](VERIFICATION.md).
