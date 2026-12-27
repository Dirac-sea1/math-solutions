# Verification

[Paper](Smoothing.pdf) · [LaTeX source](paper/Smoothing.tex) · [Input inventory](MANIFEST.json) · [Sources](SOURCES.md)

The reproduction environment is Windows x64, CPython 3.13.17 with assertions enabled and TeX Live 2026. Use a fresh extraction of the ZIP and work from its `Smoothing` directory. Check the outer SHA-256 against the collection at the same revision. The manifest records byte counts and hashes for every enclosed file except the manifest itself.

## Exact checks

The scripts use the standard library without network access or external data. Leave the three Python files together in `code`.

```powershell
python.exe -I -B -X utf8 code/word_checks.py
python.exe -I -B -X utf8 code/five.py
```

Both must exit with status zero. The first script loads [the earlier transition code](code/dynamics.py) by local path. The second uses a separate implementation of the state and scalar formulas in the paper.

| Scope | Expected outcome |
|---|---|
| [Checks A and B](code/word_checks.py) | One transient state, 80 recurrent states with positive ninth power, weight 16/128 per pair. Tangent check for both labels from all 81 base residues. The loop check is included for continuity. |
| [Steering graph](code/five.py) | Reach all 1,002 states in the reverse search after 13 steps. The program checks each intermediate count. |
| Low scalar bits | The fixed representative gives paired outputs 12 and 8 for bit 2, then 0 and 8 for bit 3, modulo 16. The derivative check uses the two words 100 and 01100. |
| Five switches | Verify all five rows of (10) at both stated inputs, with precisions 9 and 11 and increments 32 and 128 respectively. The masks of (12) agree in both runs. The program checks the five linear combinations as well. |

Pages 13–16 justify the finite precision, lifting and propagation steps. The numerical checks alone do not certify the asymptotic estimates. Those also use the arguments on pp. 17–30.

## Rebuild the PDF

Run the following from the extracted directory with no existing `typeset` subdirectory. The source uses pdfLaTeX with New TX, Helvetica and Inconsolata.

```powershell
New-Item -ItemType Directory -Path typeset
pdflatex.exe -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=typeset paper/Smoothing.tex
pdflatex.exe -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=typeset paper/Smoothing.tex
pdflatex.exe -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=typeset paper/Smoothing.tex
```

Expect 31 A4 pages with resolved references and no missing characters. PDF bytes can vary across installations. The earlier Lean check covers specific infinite families only. This supplement contains a written proof with computer-assisted finite steps.
