# A uniform prefix restriction for bases congruent to 1 modulo 4

Consider [OEIS A382055](https://oeis.org/A382055). Its product is $f(m)=m(m+1)$. Set

$$
r\ge 1,\qquad h=2r,\qquad b=4r+1,\qquad q=b^r,\qquad K=q^2,\qquad F=\frac{K-1}{4h}.
$$

The center $F$ is integral because $b^2=4h(h+1)+1$. A valid product has $2h-1$ digits. Split its expansion into an upper block $P$ of $h-1$ digits and a residual block of $h$ digits. Equivalently, $P=\lfloor f(m)/K\rfloor$.

## Theorem

Suppose the first $r$ digits of the product, starting from its most significant end, are $1,2,\ldots,r$. Then

$$
m=F+hP+d,\qquad -\lfloor h/4\rfloor\le d<h.
$$

Moreover,

$$
h\mid (F+d)(F+d+1),\qquad (F+d)(F+d+1)+hP\equiv h\pmod {2h}.
$$

Each surviving offset fixes the parity of $P$. The theorem is conditional on the leading digits. It makes no assertion that this prefix contains a solution for every base. When a witness with this prefix is known, every smaller valid product shares it by lexicographic comparison.

The file [OddBase.lean](OddBase.lean) proves the restriction and both arithmetic filters. Its main theorem is `OddBase.uniform`. It uses the original digit-permutation predicate and explicit inequalities for the high block and its prefix.

## Proof

Write $S=b^{r-1}$ and $C=(1,2,\ldots,r)_b$. Appending one digit at a time proves

$$
4h^2 C = bq - (r+1)b+r.
$$

The prefix condition is $CS\le P<(C+1)S$. Thus, for $\delta=hP-F$,

$$
4h(hCS-F)=1-\big((r+1)b-r\big)S,\qquad -q<4\delta,\qquad 2\delta<q.
$$

For the lower bound, $(r+1)b-r\le hb$ since $r+1\le h$. For the upper bound, $hCS-F<0$ and $2hS<q$.

For each trial offset $d$, put $t=hP-F+d$. Expansion gives

$$
h\big(f(F+hP+d)-PK\big)=(2h-1)F+t(ht+h-1)+dK.
$$

At $d=h$ the residual is at least $K$, because $t(ht+h-1)$ is nonnegative for every integer $t$. For the opposite endpoint let $D=\lfloor h/4\rfloor+1$ and take $d=-D$. Since $h$ is positive and even, $2D\le h$ and $4D\ge h+2$. The bounds on $\delta$ give

$$
-q<2t,\qquad 2(t+1)\le q.
$$

If $t<0$, then $t(ht+h-1)\le ht^2<hK/4$. If $t\ge0$, then $t(ht+h-1)\le ht(t+1)\le hK/4$. Also $(2h-1)F<K/2$. Consequently the residual at $-D$ is negative. All roots being compared are nonnegative, so monotonicity proves the offset bounds.

Finally $b\equiv 1\pmod{2h}$, and the digit sum $1+\cdots+(2h-1)=h(2h-1)$ is congruent to $h$ modulo $2h$. Expanding $f(F+hP+d)$ modulo $2h$ gives the stated filters. Here $h$ being even removes the squared term $h^2P^2$.

## Application to the paired searches

Once $d$ is chosen, a suffix of $P$ of length $j$ determines both $m$ and $f(m)$ modulo $b^j$. This lets a search enforce the digit condition from two positions at a time. The $r-1$ positions after the ascending prefix in $P$ can each be paired with a low digit of $f(m)$.

| Base | Initial offset interval | Offsets after the divisibility filter |
| ---: | ---: | --- |
| 41 | −5 to 19 | 5, 9, 10, 14 |
| 45 | −5 to 21 | −1, 0, 10, 11, 21 |

In base 45 the known witness gives a tighter bound on the twelfth digit. This further reduces the list to 10, 11, 21. The search programs include the two extra offsets as a check.

The finite searches and this general reduction were prepared by OpenAI Codex (GPT-6). No priority claim is made.
