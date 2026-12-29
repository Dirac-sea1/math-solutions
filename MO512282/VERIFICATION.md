# Verification

This is an analytic proof in [README.md](README.md) and [PROOF.md](PROOF.md). Its only computations with specific polygon coordinates concern the two rational examples. All are short enough to check by hand. The optional checker uses Python integers and `fractions.Fraction` throughout.

## Reproduce the examples

Run in the directory containing [check_examples.py](check_examples.py) with Python 3. The check was tested with CPython 3.13.17 on 29 December 2026. It needs only the standard library.

```text
python -I -B -X utf8 check_examples.py
```

Expected output and exit code 0

```text
PASS  N=5  area=5  squared maxima=125/4, 397/16
PASS  N=6  area=54  squared maxima=765, 2817/4, 3285/4
```

The program checks strict convexity of the listed polygons, orientation, containment, area, midpoint contacts, coverage of the base lines and distinct squared longest sides after the shear. For the pentagon it also checks the segment giving the strict lower bound on the remaining horizontal base.

## Check the proof independently

1. For the maximum, the section profile gives the lower bound for every enclosing triangle. The same added vertices must work for the entire interval of parameters.
2. For the finite upper bound, check the midpoint and flush-side conditions, then the equality case for a fixed base. A nontrivial interval of shears yields a continuum of distinct length triples.
3. For the $2k$-gon, the retained inequalities supply all edges. The omitted midpoints are intersections of adjacent retained lines. At equal gaps the remaining inequalities are strict. For even $k$, the implicit function theorem is applied on the fixed-sum hyperplane. The two closure constraints have independent derivatives there, including at $k=4$. The orientation test uses directions modulo $\pi/3$.
4. Small corner cuts retain the same minimizers by the compactness and fixed-base arguments. For smooth bodies the unit disk forces every minimizing triangle to be equilateral before the stretch.

The coordinate checker verifies the input to the fixed-base argument. Exhaustiveness, the perturbation for general $k$, and the infinite cardinalities follow from the written proof. No numerical search or formal proof assistant is required.
