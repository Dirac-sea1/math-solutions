# Two conjectures on trees of minimum weighted Szeged index

**Conjectures 4.4 and 5.1 are both false.** The [three-page proof](proof.pdf) gives a small example by hand, two explicit larger trees and an exact certificate of optimality. The objective is the minimum weighted Szeged index over **all trees of the specified order**.

| Statement in [Hell, Hernández-Cruz and Hosseini (2024)](https://doi.org/10.26493/2590-9770.1702.63d) | Counterexample | Minimum |
|---|---|---:|
| 4.4, nonincreasing degrees from any center to any leaf | The first failure has 8 vertices. From one of its two centers a path has degrees 2, 3, 2, 1. | 306 |
| 4.4, even with a unique center | At order 900 a path from the center starts with 6, 4, 5. No choice of root works. | 28,056,932 |
| 5.1, at most one exceptional main branch | At order 1622 the branches of sizes 262 and 315 have unequal child sizes within each branch. Both attach to the unique center. | 102,363,804 |

Each example is the unique minimizer of its order up to isomorphism. At orders 900 and 1622 the center is also the unique maximum-degree vertex. These examples respectively disprove Conjectures 7 and 6 of the [preprint](https://arxiv.org/abs/2007.10510v1). The results leave the minimum over general connected graphs and the other conjectures in the paper outside their scope.

## Reproduce the proof

Run the standard-library Python verifier in this directory.

```sh
python -I -B verify.py
```

It reconstructs all three trees from the optimization, checks ties and prints the branch lists and three `PASS` lines. A separate C program checks the minima by rooting at a leaf.

[Verification and independent calculation](VERIFICATION.md) · [Sources and credits](SOURCES.md) · [Proof source](proof.tex) · [Python verifier](verify.py) · [C cross-check](leaf.c) · [File inventory](MANIFEST.json)
