# Reading and reproduction

This is a written argument. The only program in the edition creates a diagram. It does not certify the theorem. The area and probability estimates, the centering argument and the cell inequalities are mathematical proofs for sufficiently large odd integers. No explicit minimum such integer is claimed.

## Files

- [Rounding.pdf](Rounding.pdf) is the eight-page paper. [Rounding.tex](paper/Rounding.tex) is its source.
- [Cells.pdf](paper/Cells.pdf) is the one-page vector graphic included on page 2. At $u=0$, both arguments of the terminal minimum coincide for every admissible parameter, since $-u=u$. The chart uses the center recurrence directly. The paper chooses the actual parameter by continuity.
- [figure.py](paper/figure.py) recreates that graphic in the current working directory. It requires Python and ReportLab and writes a file named Cells.pdf. Use a new directory so that it cannot overwrite earlier output.
- [SOURCES.md](SOURCES.md) records the source statements and credits. [MANIFEST.json](MANIFEST.json) covers every other file in the edition with byte counts and SHA-256 digests.

## Optional local build

Use the directory containing this file as the working directory after extraction. Windows x64, TeX Live 2026, pdfLaTeX and the packages in the source are the tested configuration. The supplied figure is enough. Start with a fresh output directory. No shell escape or network access is required.

```powershell
New-Item -ItemType Directory -Path typeset
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=typeset paper/Rounding.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=typeset paper/Rounding.tex
```

Both commands should exit successfully. Check for eight pages and resolved cross-references. Reproduction on other distributions or with different font packages can change the file bytes.

To remake the diagram separately, use CPython with ReportLab 4.4.10 installed in its environment. The isolated invocation ignores per-user package directories.

```powershell
New-Item -ItemType Directory -Path drawing
Push-Location drawing
try {
    python -I -B ../paper/figure.py
}
finally {
    Pop-Location
}
```

The expected result is one chart page in drawing/Cells.pdf. The two plots show the same recurrence in physical and forward order, with the reflected arm suppressed in the forward plot. No numerical external input is needed. Do not infer a rigorous angle or area estimate from the illustration.
