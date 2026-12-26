# Verification

[Paper](Counting.pdf) · [Source](paper/Counting.tex) · [Inventory](MANIFEST.json)

Tested on Windows x64 with CPython 3.13.17 and TeX Live 2026. Start in the extracted `Counting` directory. Check the ZIP against the collection's SHA256SUMS before extracting. The package manifest gives byte counts and SHA-256 hashes for all enclosed files except the manifest itself.

## Reproduce the calculations

Use standard Python with assertions enabled. Keep the four scripts together in `code`. They use no network or external datasets.

```powershell
python.exe -I -B -X utf8 code/mixed_words.py
python.exe -I -B -X utf8 code/boolean_fibers.py
```

Each command must exit with code zero. The first is the proof calculation. It loads [the transition formulas](code/dynamics.py) and [the finite-state checks](code/word_checks.py) by local path.

| Check | Expected evidence |
|---|---|
| A | One transient state and 80 recurrent states. Positive ninth power on the latter. Weight 16 out of 128 for each type and parity pair. |
| B | Derivative columns for both labels at 81 reachable bases modulo four. The precision argument is on pages 9 and 10. |
| D | For each of 502 starting residues, count all 16,384 words of length 14. The minimum and maximum numbers of matched words are 12,694 and 13,722. The argument retains 12,288 at every start. |

The [main script](code/mixed_words.py) also checks 64 choices across six paired slots. The [separate calculation](code/boolean_fibers.py) checks the subset bases and dimensions of the graded quotient in dimensions 0 through 12 for moduli 1, 2, 4, 8 and 16. These are diagnostics. The general arguments are on pages 2–4 and 12–13. Check C in the earlier paper is unnecessary for this supplement.

## Rebuild the paper

Run twice from the same extracted directory using a fresh output directory. The source uses pdfLaTeX, New TX, Helvetica and Inconsolata.

```powershell
New-Item -ItemType Directory -Path typeset
pdflatex.exe -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=typeset paper/Counting.tex
pdflatex.exe -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=typeset paper/Counting.tex
```

Expect 16 A4 pages with resolved references. Fonts and tool versions can affect the rebuilt PDF. The written proof uses the cited inputs in [SOURCES.md](SOURCES.md). The calculation does not decide any further individual zero, and the earlier Lean addendum does not cover this counting theorem.
