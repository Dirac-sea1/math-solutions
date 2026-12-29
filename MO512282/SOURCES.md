# Sources and credits

## Problem

Nandakumar R, [MathOverflow 512282](https://mathoverflow.net/questions/512282/on-convex-polygons-that-have-multiple-least-area-circumscribed-triangles-that-ar), 13 June 2026. We use [revision 6](https://mathoverflow.net/revisions/512282/6), edited by Lực Ta on 19 June 2026 at 14:33:18 UTC. The author's [enclosure convention](https://mathoverflow.net/questions/512282/on-convex-polygons-that-have-multiple-least-area-circumscribed-triangles-that-ar#comment1336866_512282) and [question about fewer than nine sides](https://mathoverflow.net/questions/512282/on-convex-polygons-that-have-multiple-least-area-circumscribed-triangles-that-ar#comment1337250_512282) are included.

[Noam D. Elkies](https://mathoverflow.net/questions/512282/on-convex-polygons-that-have-multiple-least-area-circumscribed-triangles-that-ar#comment1337143_512282) suggested using an affine image of a regular nonagon for three classes. The author [discussed the idea further](https://mathoverflow.net/questions/512282/on-convex-polygons-that-have-multiple-least-area-circumscribed-triangles-that-ar#comment1337176_512282). We use the same principle of changing shape while preserving area comparisons. The [related blog post](https://nandacumar.blogspot.com/2026/06/mutually-non-congruent-inscribed.html) raises additional problems involving inscribed triangles or perimeter.

## Earlier geometry

- David K, [answer to “Smallest possible triangle to contain a square”](https://math.stackexchange.com/questions/1028600/smallest-possible-triangle-to-contain-a-square#1045432), Mathematics Stack Exchange, 30 November 2014. The final paragraphs describe a varying family of optimal triangles for a square. Our short answer uses a section argument, checks noncongruence and preserves that family while increasing the vertex count. In [another answer](https://math.stackexchange.com/questions/1028600/smallest-possible-triangle-to-contain-a-square#1769863), James Parks reports prior area calculations for regular polygons. We have not checked those calculations and do not rely on them.
- V. Klee and M. C. Laskowski, [Finding the smallest triangles containing a given convex polygon](https://www.sciencedirect.com/science/article/abs/pii/0196677485900057), *Journal of Algorithms* **6** (1985), 359–375. We consulted the abstract and the statements of the classical contact results in the next reference.
- J. O'Rourke, A. Aggarwal, S. Maddila and M. Baldwin, [An optimal algorithm for finding minimal enclosing triangles](https://doi.org/10.1016/0196-6774%2886%2990007-6), *Journal of Algorithms* **7** (1986), 258–269. See [pp. 258–261](https://prografix.github.io/source/orourke1986.pdf#page=1), particularly Theorems 1–2 and Lemma 1 with Figure 2, for midpoint contact, a flush side and the equal-area slide. A single segment of their minima can contain a continuum of Euclidean congruence classes.
- G. Rote, [extended class notes on inscribed and circumscribed triangles](https://page.mi.fu-berlin.de/rote/Papers/pdf/The%2Blargest%2Binscribed%2Btriangle%2Band%2Bthe%2Bsmallest%2Bcircumscribed%2Btriangle%2Bof%2Ba%2Bconvex%2Bpolygon%3A%2Ban%2Boverview%2Bof%2Blinear-time%2Balgorithms.pdf#page=7), 3 June 2019, Lemmas 4 and 14. These give the related fixed-direction area comparison and credit S. Chandran and D. M. Mount for the connection between the two optimization problems.

## Preparation

The problem was commissioned for investigation by the collection owner. The proof and example checker were developed using OpenAI Codex (`gpt-6.3-astra`), including a separate calculation that supplied the hexagon. The proof is self-contained. All exposition and code here were prepared for this edition. The linked sources retain their own terms.

The source and literature check on 29 December 2026 found the precedents above. The result carries no claim of priority.
