# Least pronic permutations in bases 40, 41, 42 and 45

[OEIS A382055](https://oeis.org/A382055) asks for the least positive integer $m$ such that the base-$b$ digits of $m(m+1)$ are exactly $1,2,\ldots,b-2$, in some order. The sequence records zero if there is no such integer.

| Base | Computed least $m$ | Argument | Lean | Audit notes |
| ---: | ---: | --- | --- | --- |
| 40 | 445764238155309790654088642933 | [PDF](Pronic40.pdf) | [Proof](Pronic40.lean) | [Two interval scans](Base40.md) |
| 41 | 4504194573910524879040209669995 | [PDF](Pronic41.pdf) | [Proof](Pronic41.lean) | [Four offsets](Base41.md) |
| 42 | 46113341807998386308985972720559 | [PDF](Pronic42.pdf) | [Proof](Pronic42.lean) | [Trimmed and untrimmed cells](Base42.md) |
| 45 | 53360836190722814158642535518619762 | [PDF](Pronic45.pdf) | [Proof](Pronic45.lean) | [Composite-base lifts](Base45.md) |

Each finite minimum is supported by two exhaustive integer searches. Their source, verification drivers and [saved records](results/README.md) are included. The Lean proofs check the witnesses and restrictions on any smaller solution. The exhaustive programs themselves have not been translated to Lean.

## One restriction for a family of bases

For $b=4r+1$ put $h=2r$, $K=b^h$, $F=(K-1)/(4h)$ and $P=\lfloor m(m+1)/K\rfloor$. If a valid product starts with $1,\ldots,r$ in ascending order, then

$$
m=F+hP+d,\qquad -\lfloor h/4\rfloor\le d<h,\qquad h\mid(F+d)(F+d+1).
$$

[The general argument](OddBase.md) and its [Lean proof](OddBase.lean) explain why the search can fill two digit positions at a time. The hypothesis on the opening digits is essential to the stated result. The full existence conjecture for all admissible bases remains outside the claim.

## How to reproduce

Run the following commands in this directory. Python 3.10 or later suffices for the quick checks. The scripts use only the standard library.

```sh
python verify40.py
python verify41.py
python verify42.py
python verify45.py
```

These check the arithmetic without repeating the expensive exclusions. The drivers for 41, 42 and 45 also check stored search transcripts. To repeat the two main searches for each base, run

```sh
python verify40.py --test all --cc clang --build scratch
python verify41.py --test both --cc clang --build scratch
python verify42.py --test both --cc clang --build scratch
python verify45.py --test both --cc clang --build scratch
```

Use a dedicated scratch directory and a 64-bit C11 compiler with signed and unsigned 128-bit integers. Each search is single-threaded. The drivers support a custom compiler path and an optional `--sysroot`. The quick smoke test `python verify40.py --test smoke --cc clang` targets only the blocks containing the base-40 answer. Use `python verify42.py --test smoke --cc clang` for the final 32 base-42 parent prefixes. A third base-41 interval check, [also completed](results/search41.log), can be repeated with `--test interval`. It takes considerably longer than the two paired searches.

Lean checks used Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. In a matching Mathlib project, use `lake env lean /absolute/path/to/OddBase.lean` and repeat for each of the four standalone `Pronic*.lean` files. Each file prints its own axiom audit.

The SHA-256 manifest covers all files in the archive except the manifest itself. The decimal strings in the JSON files preserve the exact values even in readers that cannot represent large integers.

## Context and scope

The [OEIS table](https://oeis.org/A382055/b382055.txt) consulted on 16 December 2026 ended at 31. Public calculations by ckpxgfnksd-max cover [32 through 34](https://github.com/lefttosolve2/open-math-agents/issues/228468) and [36 through 38](https://github.com/lefttosolve2/open-math-agents/issues/228468#issuecomment-7525247647). The known parity obstruction gives zero for bases congruent to 3 modulo 4. This archive addresses the four named bases. No claim of first publication or official OEIS inclusion is made.

The computations, proofs and exposition were prepared by OpenAI Codex (GPT-6).
