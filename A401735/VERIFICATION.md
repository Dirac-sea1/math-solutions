# Verification and replay

**Local conditional reduction.** All 14 Lean declarations were checked. The two graph hypotheses remain open. The paired construction in [SHARPNESS.md](SHARPNESS.md) and the density consequence in [README.md](README.md) are mathematical arguments outside the formal file. The finite computations are independent of the Lean proof.

## Lean

The dependency revisions used on 29 December 2026 UTC were [open-math-agents](https://github.com/lefttosolve2/open-math-agents/tree/8d85277432123cc588d92411a6ed8b7033a8dc45), [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), with Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The source SHA-256 is `f5feb578967a273d821e384a91082457f1833d823050ffa8b19d92cb26b8c7e8`.

Two fresh builds used only the run directory and the prebuilt Mathlib dependency paths. The upstream statement was built with its single published placeholder. The two reductions imported from upstream, the new file and the guarded version compiled with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`. The upstream `lint.py` accepted the proposed path and the three merged dependencies. The unmodified `oma_guard.lean` command accepted the exact type
`H1 → H2 → OMA.R_oeis_a401735_R3_H2_R1.H1`.
The first two names here are local to the proposed reduction. The audit of each declared theorem and definition used only subsets of `propext`, `Classical.choice` and `Quot.sound`. The upstream placeholder contributes no axiom. These checks do not establish an official `tools/check.sh` verdict. Bash could not start in the verification sandbox.

For a direct replay, keep the pinned OMA sources with LF line endings and have Mathlib and its packages already built. From the directory containing this file run the following with the appropriate paths. Choose a fresh output directory on each run.

```text
python -B verification/lean_replay.py --oma OMA_DIR --mathlib MATHLIB_DIR --lean LEAN_BINARY --out NEW_BUILD_DIR
```

The replay checks the pinned dependency and guard blobs, rebuilds the import chain, compiles the exact file, repeats with the trusted goal guard and reads the axiom audit. It is independent of the platform client. It does not rerun the platform's source linter.

## Computation

Both scans used $N=52000$, with $0\le y\le x<N$. Each sweep assigns one colour $c$ at a time. The live cells are exactly those still eligible after all smaller colours. Within the current colour, scan by increasing column and then increasing smaller coordinate. For an off-diagonal cell all predecessor sites are earlier after transposition into the triangle. For a diagonal cell the two side corners are a previously processed cell and its transpose. Thus assigning $c$ at a live site precisely when no triple already has $c$ implements the original mex rule. No later site can affect this decision.

* `forward.c` treats colour zero by Ferudun's disjoint-bit test. After assigning $(x,y)$ it updates both orientations and removes a future candidate $(x,i)$ for $i>y$ when $(x+y-i,i)$ and $(x+y-i,y)$ both have colour $c$. It intersects an antidiagonal and a reversed row. The same mask clears $i=y$.
* `mirror.c` starts from all sites, including colour zero, and tests each candidate independently. Put $g=x-y$. A side exists precisely when some $z<y$ has colour $c$ at $(x,z),(z+g,z),(z+g,y)$. This is one intersection of the current row, a gap mask and the row for $y$ shifted by $g$. Only earlier bits of the current row can be set.
* The runs agreed on the 39 layer counts and cutoffs, totalling 1,352,026,000 assigned triangular cells. For each $k\ge10$ both wrote the first 65,000 entries of $T\ge k$ in triangular order, or the entire layer if smaller. Each record has $k,x,y$ and the bit for $T>k$. The two streams were identical at 1,731,636 records. The Windows text-mode stream was 29,667,943 bytes with SHA-256 `fa2e3d2565fa16d40c1f5116e6c6d239de859d9e6bb0abadd8bbcf3c40bfacd0`. LF-only systems produce a different byte digest.
* `check.py` derives the graph predictions from the coordinates alone and reconstructs the next layer independently from explicit predecessor triples before checking the annotation. `compare.py` also extracts the exact capped gaps and tests their sorted triples directly. The first site above each $11\le m\le37$ and the first positive progression were inside the recorded prefix for $k=m-1$. No graph instability occurred up to the relevant certificates. Later events cannot overturn either prefix implication, since the same certified square remains present. At $m=38$ only the finite range $x<N$ is covered.
* The two C programs operate on 64-bit unsigned words. All word offsets, indices and lengths are nonnegative where used. In the forward scan, $K=52096$, the alignment origin $K-x-y+64\lfloor y/64\rfloor$ is positive and the largest word read is at most 815 of indices 0 through 816. In the mirror scan the last shifted read is at most 813 of indices 0 through 814. No shift count is 64. Counters for total cells and allocation products use 64-bit arithmetic. The graph routines use Python integers.

### Direct sensitivity test

`defect.c` recomputes every site through column 1779 by enumerating every legal side. It rejects any predecessor colour or mex outside the available 64-bit mask. It tests both the genuine array and the single forced assignment at $(1711,1711)$. All smaller-colour witnesses persist. The only failed mex-freeness check is for the forced 13. The only other changed triangular site is $(1735,1711)$, which rises from 13 to 14. Both arrays have counts $896,130,1$ at colours $13,14,15$ respectively. An independent direct row-and-gap computation reproduced the difference.

## Reproduce the numerical checks

The runs used Clang 22.1.4 on x86-64 Windows and Python 3.13.17. Use a compiler with `__builtin_ctzll` and 64-bit `unsigned long long`. With standard system headers, an example from an empty working directory is below. Set `SRC` to the absolute path of `verification`. Each scan needs a separate working directory. The full rerun is resource intensive, especially the mirror scan. The two executables need about 1.36 GB and 1.02 GB respectively, sequentially.

```sh
cc -O3 -march=native "$SRC/forward.c" -o forward
cc -O3 -march=native "$SRC/mirror.c" -o mirror
cc -O3 "$SRC/defect.c" -o defect
mkdir first replay
./forward 52000 65000 first/layers.tsv > first/run.txt
(cd replay && ../mirror 52000 65000 > run.txt)
python -B "$SRC/compare.py" first replay
./defect
```

For the header-limited Windows Clang included with Lean, the compilation flags used were `-DBUNDLED -O3 -Wall -march=native -fuse-ld=lld --rtlib=compiler-rt` and `-L` pointing to Lean's `lib` directory. Use native stdout capture rather than a shell redirection that changes text encoding. The standalone small test is `python -B verification/check.py --self-test`.
