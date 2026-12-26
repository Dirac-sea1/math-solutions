# A Lean proof for sixteen odd parts

[Source](Han51Rays.lean) · [Paper](../Han51.pdf) · [Full scope](../README.md)

Let $D_n$ be the integer determinant of the matrix with zero-based entry $s(i+j+1)$, where $s$ is Stern's diatomic sequence.

**Checked theorem.** For all natural $n,m,k$, if $m$ is odd, $m\le31$, and either $n=2^k m$ or $n=2^k m+1$, then $D_n=0$ if and only if $n=4$. There is no upper bound on $k$. The theorem includes the exceptional order explicitly.

The paper uses a separate integer calculation for all 2048 odd parts through 4095. This file checks the first 16 of them and the general propagation argument. It does not formally verify the other 2032 starting families, the distribution of valuations or the full conjecture.

## What the file proves

The namespace is `OMA.S_stern_shifted_hankel_determinants_nonvanishing`. The definition of `stern` is reproduced from the [credited upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/86feaf3e34557ae0fbcf035b8b8e96bf353d0fcc/statements/stern-shifted-hankel-determinants-nonvanishing.lean) by @cenyejinxi. No upstream theorem or proof placeholder is imported.

| Declaration | Role |
|---|---|
| `Certificate.rays` | Over a field, a monic annihilator with one extra zero residual, the specified two nonzero residual/constant conditions, nonzero quadratic norm and an invertible unshifted block certifies every double and its successor over the integers. |
| `column_regular` | Two short vectors suffice to check regularity. One detects the last coefficient of a putative kernel vector. The other supplies a recurrence to shift that vector. Iteration forces every coefficient to vanish. |
| `at_four` | The nonzero integer vector $(-2,-1,1,1)$ is in the kernel at order four. |
| `paired_iff` | The full equivalence under the odd-part and order hypotheses above. |
| `dyadic_iff` | The specialization to powers of two and their successors. |

Two facts keep the argument independent of large determinant expansion. The even and odd parts of a putative kernel vector give a pair of moment sequences with a three-periodic linear recurrence. Reduction modulo $1+X+X^2$ detects whether they can be nonzero. Under doubling the two residue coordinates $(a,b)$ change to $(a-b,-b)$, preserving $a^2-ab+b^2$. This also works in characteristic three.

The initial field certificates are written as explicit lists. The supporting primes and field equalities are proved in Lean. The odd parts 1, 3, 7 and 11 start propagation at 16, 48, 14 and 44 respectively. Finite tests cover each earlier pair. Every other odd part up to 31 starts at that odd order itself.

## Reproduction

The tested environment was Windows x64, Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and [Mathlib revision 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) with its matching precompiled dependencies. These versions correspond to [the formal-conjectures pin](https://github.com/google-deepmind/formal-conjectures/commit/9097e2f90e66d2f6244209cb1c07f7120d17ec53). The existing library and its dependencies can be read-only.

In a fresh directory containing just a copy of the Lean source, with the matching Lean executable and only those precompiled libraries on the Lean search path, run

```powershell
lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o Han51Rays.olean Han51Rays.lean
```

Expect exit status zero and five axiom reports. The permitted set is `propext`, `Classical.choice`, and `Quot.sound`. The file uses kernel evaluation for concrete arithmetic, without native decision procedures. All dependencies must be prepared before running offline. No prebuilt proof object is distributed.

The Lean source SHA-256 is `2e53c7b16155e5744798e00fae364149509045fc1027de78c9babdae9ba424d4`. Two clean local builds produced matching object bytes. A local proof of this theorem gives no official verdict on the original question.

## Source and redistribution

The upstream statement's definition of `stern` is reproduced unchanged. The rest of this file, including the propagation theorem and its Lean certificates, was prepared for this edition. The upstream theorem statement and its placeholder were omitted. The header records these contributions and the original credit to @cenyejinxi.

The [Apache License 2.0](LICENSE) and the [upstream attribution notice](NOTICE) accompany the reproduced definition. Both are unmodified copies from [Left to Solve at the same revision](https://github.com/lefttosolve2/open-math-agents/tree/86feaf3e34557ae0fbcf035b8b8e96bf353d0fcc). The notice describes the upstream repository. Its references to other material do not describe the contents of this distribution.
