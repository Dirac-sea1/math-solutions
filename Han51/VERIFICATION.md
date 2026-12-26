# Reproducing the written proof and calculations

[Han51.pdf](Han51.pdf) contains both arguments, with a map of the calculations on page 15. The tested environment is Windows x64, CPython 3.13.17 and TeX Live 2026. All integer computations use the standard library. Start in the directory containing this file. Keep the scripts together and use a fresh directory if extracting the archive.

## Check the Lean addendum

The [separate proof and build instructions](lean/README.md) cover all pairs from odd parts up to 31. They require the stated Lean and Mathlib revisions. The original paper predates this addendum. All original paper and Python bytes are preserved. Both consecutive orders in each pair are checked, with only order four zero.

## Check the computations

```powershell
python -I -B code/rays.py
python -I -B code/word_checks.py
python -I -B code/direct.py
```

Each command must exit with status zero. Keep assertions enabled. The programs require no network access and write no output files. The large integer calculation can take several minutes.

| Program | Expected results and limits |
|---|---|
| [rays.py](code/rays.py) | The order-16 certificate gives 5, 14, 30, 30 modulo 37. In the larger check the starting orders without a direct witness are 2, 3, 4, 6, 7, 8, 11, 12, 22, 24. The program covers 2048 odd parts, with largest start multiplier 16. A missing witness is not a zero test. |
| [word_checks.py](code/word_checks.py) | One transient state and 80 recurrent states, positive ninth power, stationary masses 16/128. There are 502 bases modulo eight, including 115 of type zero, with complementary translations in 59 and 56 cases. The linear maps agree with the paper on the reachable input residues. |
| [direct.py](code/direct.py) | Diagnostic comparison against exact rational systems at orders 2 through 48. It uses the hyperbinary product for the moments, elimination for orthogonal polynomials and fraction-free determinants for the valuation comparison. Base precision is 1024 and scalar precision is 512. |
| [dynamics.py](code/dynamics.py) | Shared series arithmetic and digit transitions used by both distribution checks. The scripts load this adjacent file by path. They do not load additional packages. |

The mathematical arguments explain why the base computation can propagate through arbitrarily many doublings and why low-order difference tests suffice at all higher precisions. A finite search alone would prove neither statement.

## Rebuild the PDF

The [source](paper/Han51.tex) uses pdfLaTeX with New TX, Helvetica and Inconsolata fonts. Run twice in the same fresh build directory for the internal links.

```powershell
New-Item -ItemType Directory -Path typeset
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=typeset paper/Han51.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=typeset paper/Han51.tex
```

Expect 15 pages and resolved references. Tool and font versions may affect PDF bytes. [MANIFEST.json](MANIFEST.json) lists file sizes and SHA-256 digests for the distributed edition except the manifest itself. There is no requirement to rebuild the paper to check the mathematics.
