# Verification and limits

## Status

- The paper gives written proofs of partial results. Mathematical review was internal and model-based. There is no Lean formalization or official checker result for the new statements. No assertion here resolves the permutation question.
- The [executable replay](verify.py) tests finite calculations only. Its full deterministic output is in [results.json](results.json). It uses Python's standard library, requires no input table and does not access the network.
- The [manifest](MANIFEST.json) covers every other file in the directory. Digests are for byte comparisons.

## Run the checks

Extract the directory to a normal writable local path and run this command inside it. The tested environment was Windows x64 with CPython 3.13.17. Keep assertions enabled.

```powershell
python -I -B -X utf8 verify.py
```

A successful run exits with code 0 and prints JSON. Compare the parsed result with the supplied JSON. Assertion failures are failures of the replay. The program explicitly refuses optimized mode. No claim about another platform or Python version is made.

## What is checked

1. A suffix automaton stores precisely the old binary factors for the first implementation. To test a new ending, it tries all positive lengths of candidate prefixes with the appropriate trailing bits of the target. The other implementation indexes factors as integers by bit length, retains only lengths that can still occur, and uses literal substring search on an old suffix and the candidate. Both start empty, use the one-bit bound from Section 1 and scan fresh candidates in increasing order. The first term is treated by the same test with the empty old tape. The implementations compare every selected value, the count of trials and the full list of choices needing new digits. For 13,143 of these trials the second implementation also searches the entire extended tape literally.
2. Each construction produced 10,000 values after 3,120,680 trials. The SHA-256 of the two-column text, written as the decimal index, a space, the decimal value and LF per line, was `ea64f5cbd38b7f6f89e0f24649286ea99096c1490ad162401d7c3ead97879874`. This is the digest of the [source table](https://oeis.org/A364201/b364201.txt) used for comparison. The sum was 50,498,950 and the tape length was 123,639. The least missing positive value at this cutoff was 7,026.
3. The suffix classification was compared with the literal ending position on every ordered list of one to five distinct labels in 1 through 8. Candidates were tested through the sum plus five. The full-layer and isolated-candidate counts are applied only in the stated interval. A second test covered all 10,000 actual prefixes with candidates 1 through 32, the sum and its next two successors, and the actual next choice where available. Testing a 100-bit suffix is sufficient because every tested target is shorter. Even a previously used candidate can be tested. These checks covered 925,689 and 2,169,945 pairs of candidate and prefix length respectively.
4. For each dyadic scale from 2 through 4,096, the old-tape construction of Section 5 is computed from exact integers and independently from rational arithmetic with literal words. The selection rule uses only terms available by the tested time for the witness and compares the offset with the actual next choice. There is a check that each such offset already appeared. Maximum frequency counts times for a single label, and the largest gap counts consecutive labels missed by this particular rule in the scale range. Empty lists of hits are allowed. The per-scale digest uses the time, source index and offset in that order, one space between decimal integers, LF after each triple, ordered by time. The script does not assert that these finite scales are large enough for the asymptotic theorems.

## Typeset the paper

The PDF is supplied. Optional reproduction uses TeX Live 2026 with pdfLaTeX and the packages named in [the source](paper/BinarySums.tex). Run twice from this directory with shell escape disabled. The intermediate files go into a fresh directory. No external figure files are needed.

```powershell
New-Item -ItemType Directory -Path typeset
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=typeset paper/BinarySums.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=typeset paper/BinarySums.tex
```

The typeset note has 18 pages. PDF byte identity across different TeX distributions or substitute fonts is outside the tested scope.
