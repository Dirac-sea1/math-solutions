# Scaled rises in the Booker–Alkan recurrence

[Paper](ScaledRises.pdf) · [LaTeX](paper/ScaledRises.tex) · [Lean](proof/RiseBoundary.lean) · [Reproducibility](VERIFICATION.md) · [Sources and credits](SOURCES.md)

[OEIS A335898](https://oeis.org/A335898) asks whether the sequence defined by

$$
a(1)=a(2)=1,\qquad b(j)=a(\lfloor j/a(j)\rfloor),\qquad a(j+2)=b(j)+b(j+1)
$$

ever misses a positive integer. A [binary lift criterion](https://github.com/lefttosolve2/open-math-agents/pull/262882/files) studies an adjacent rise $a(q)=r$, $a(q+1)=r+1$ together with an equal pair at the scaled boundary $x=d(q+1)$, for $d=2r$ or $2r+1$. Call these four equalities $W(r,d;q)$, so the last two are $a(x-1)=a(x)=d$.

## Result for powers of two

**For every integer $k\ge4$ there is a positive $q$ with $W(2^k,2^{k+1}+1;q)$.** This supplies the odd conclusion for every power of two in the domain of the second hypothesis of the binary lift criterion.

There is a sharp obstruction to looking only near the first rise. Put $p=2^k$, $Q_2=28$ and $Q_i=2^i(Q_{i-1}+1)$ for $i>2$. An early witness satisfies

$$
\left\lfloor\frac{(2p+1)(q+1)-2}{2p}\right\rfloor < (p+1)(Q_{k-1}+1).
$$

Such a witness exists exactly when $k\not\equiv1\pmod4$. For $p=32$ the early range contains 312 rises, all unsuccessful. Yet $q=122880$ works. The two scaled indices are 7,987,264 and 7,987,265, both carrying 65. The exceptional exponents need a different construction. The paper places three simultaneous quotient paths by nested intervals, then checks a finite transition rule at the upper level.

## Scope of the checks

| Claim | Evidence |
|---|---|
| The odd witness is equivalent to the four-term pattern $2r+1,2r+1,2r+1,2r+2$. The even witness is equivalent to an equal pair followed by a rise with a specified left sample. | [Lean equivalences](proof/RiseBoundary.lean), including the exact joint criterion for $r\ge11$ |
| Early classification and existence for every dyadic input in the odd test | [Written proof](ScaledRises.pdf), Sections 2–12, with finite certificates |
| Small exponents, transition tables and intermediate integer widths | [Eight reproducible calculations](evidence/computations.txt) |

The general odd test, the general even test and the original surjectivity conjecture remain open in this work. The Lean equivalences do not assume or prove that the required patterns always occur. This supplement has its own file inventory and leaves the [previous fixed-offset edition](https://github.com/Dirac-sea1/math-solutions/tree/b26b51a9628c80908858f4434cdefe016f37f8a7/A335898) intact.

Prepared with OpenAI Codex, GPT-6.3 Astra. The repository owner authorized publication and is not credited with mathematical authorship. No external peer review, priority or official acceptance is claimed.
