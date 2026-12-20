# Fixed offsets above large powers in the Booker–Alkan recurrence

This is a written argument. The [Lean implication](OffsetCore.lean) assumes the fixed-offset statement below. Its premise is proved here on paper.

**Theorem.** Fix an integer \(r\ge1\). There are arbitrarily large \(k\) with \(2^k+r\) in the sequence. In particular every residue class modulo every power of two is visited infinitely often. This implies [R1.H1](https://github.com/lefttosolve2/open-math-agents/blob/f55578ccdf021abacf6faab15473529c00ef1f5e/reductions/oeis-a335898.R1.lean) of @jh005479-sudo. The estimates depend on \(r\) and give no upper bound of the required kind on the first visit in R1.H2.

The recurrence is [OEIS A335898](https://oeis.org/A335898) by Altug Alkan following Andrew R. Booker, registered by @eltociear. We use
\[
 a(1)=a(2)=1,\qquad b(n)=a(\lfloor n/a(n)\rfloor),\qquad
 a(n+2)=b(n)+b(n+1)\quad(n\ge1).
\]
The child indices are valid. Through 4 this follows directly. Thereafter the two preceding terms are at least 2, their indices after division are positive by induction, and the sum of the new indices is at most the current index. Thus \(1\le a(n)\le n\), and \(a(n)\ge2\) for \(n\ge3\). This also identifies the sequence with the list readout of the [registered statement](https://github.com/lefttosolve2/open-math-agents/blob/f55578ccdf021abacf6faab15473529c00ef1f5e/statements/oeis-a335898.lean) by induction on list length.

## 1. The first strip

Write \(E_l=l(l+1)/2,\ T_l=2^{E_l},\ P_l=2^l\). Set \(Q_2=28,\ L_2=14\) and for \(l>2\) set
\[
 Q_l=P_l(Q_{l-1}+1),\qquad L_l=P_l L_{l-1}+2.
\]
We recall the plateau argument from [connoranderson's PR 262882, extend and bands](https://github.com/connoranderson/open-math-agents/blob/d0edab4d6eb766f35bce69c079e1b9c4d3e4cf8f/reductions/oeis-a335898.R1.H1.R1.lean). For \(l\ge2\),
\[
 T_l\le L_l<2T_l,\quad 3T_l\le Q_l<4T_l,\quad 2L_l\le Q_l,\quad
 a|_{[L_l,Q_l]}=P_l,\quad P_l\le a|_{[L_l,Q_{l+1}]}\le2P_l.
\]
Here and throughout, statements about integer intervals refer to all integers in them. The numerical bounds follow by iteration, using
\(L_l/T_l=14/8+\sum_{m=3}^l2/T_m\) and \(Q_l/T_l=28/8+\sum_{m=2}^{l-1}1/T_m\).
For completeness put \(L_1=3\). The bounds for the values on \([L_1,Q_2]\) and the plateau at 4 follow directly from
\(a(1),\ldots,a(14)=1,1,2,2,2,2,3,3,2,3,4,3,3,4\)
and the recurrence through 28. Suppose the plateau at \(p=P_l\) and the bounds \([p/2,p]\) on \([L_{l-1},Q_l]\) hold. Extend to \(Q_{l+1}\) one term at a time. For \(Q_l<n\le Q_{l+1}\) each parent \(j=n-2,n-1\) has \(p\le a(j)\le2p\) and \(j\ge Q_l-1\ge2pL_{l-1}\). If \(j<L_{l+1}\), then \(j\le2pL_l+1<p(Q_l+1)\). Otherwise \(a(j)=2p\) by the part already extended and \(j<2p(Q_l+1)\). Thus both quotients lie in \([L_{l-1},Q_l]\), and for \(n\ge L_{l+1}\) both are at least \(L_l\). This proves the claims. In particular for \(Q_l\le j<Q_{l+1}\) the quotient \(j/a(j)\) is at least \(L_{l-1}\) when \(l\ge3\).

Define
\[
 \lambda=28/8+\sum_{m=2}^\infty 2^{-E_m},\qquad
 \lambda T_l=Q_l+1+(1+o(1))/P_{l+1}.
\]
The residue \(Q_l\bmod3\) is periodic of period 4, with \(Q_2,Q_3,Q_4,Q_5\) congruent to \(1,1,2,0\).

At level \(l\) denote the offsets by \(v_l(n)=a(n)-P_l,\ h_l(n)=b(n)-P_l/2\). Then
\[
 v_l(n)=h_l(n-1)+h_l(n-2),\quad
 h_l(n)=v_{l-1}\left(\left\lfloor n/(P_l+v_l(n))\right\rfloor\right).
\]
On the first strip
\[
 Q_l\le n<Q_l+Q_{l-1}+1\qquad(l\ge3)
\]
both offsets take values in \(\{0,1\}\). If \(v_l(n)\ge1\) then \(h_l(n)=0\), because the quotient lies on the preceding plateau. Otherwise it samples \(v_{l-1}(\lfloor n/P_l\rfloor)\) on the previous first strip. Indeed the maximum sampled index is \(Q_{l-1}+1+\lfloor Q_{l-1}/P_l\rfloor\), within that strip for \(l\ge4\). For \(l=3\) the sampled indices are 29 through 32 with values \(5,5,4,5\). At the start \(h_l(Q_l-2)=h_l(Q_l-1)=0\) by the plateaus. Thus each pulse \(h_l=1\) prevents a new pulse in the next two steps. This proves the assertion by induction. It gives \(v_l(Q_l),\ldots,v_l(Q_l+3)=0,1,1,0\).

We will use a local rule even outside this strip. Suppose on the blocks in question that a positive offset in the denominator always gives child offset zero, while denominator \(P_l\) samples the preceding level. A whole block of \(P_l\) zeros sampled at that denominator forces \(h_l=0\) throughout, independently of the incoming pair, provided the offsets are nonnegative. If the next two sampled blocks have value 1, then \(v_l\) on them repeats \(0,1,1\) starting with zero at the left endpoint of the pair of blocks. When the sample indices of this pair are \(Q_{l-1}+1,Q_{l-1}+2\bmod3\), the zeros are at \(Q_l\bmod3\). A zero sample alone forces \(v_l=0\) from the third position through the end of its block. Truncated blocks work in the same way up to the last position used.

## 2. Quotient paths

Fix \(r=s+1\) with \(s\ge1\). The case \(r=1\) follows from the first strip. We will choose \(J\equiv1\bmod4\) arbitrarily large and put \(k=J+s,\ z=2^{-J}\). Our real location parameter is
\[
 W=\lambda(1+Cz)+O(\epsilon z),\qquad C=1-2^{-s-1},
 \qquad |W-\lambda(1+Cz)|\le\epsilon z
\]
with \(\epsilon>0\) fixed and sufficiently small, say \(2^{-s-6}\). At level \(J+i,\ 1\le i\le s\), division by \(P_{J+i}+d_i\) changes a real location \(T_{J+i}WR\) to \(T_{J+i-1}WR/(1+2^{-i}d_i z)\). Thus a path has direction
\[
 R(z)=\prod_{i=1}^s(1+2^{-i}d_i z)^{-1},\qquad
 D_R=\sum_{i=1}^s2^{-i}d_i,\quad d_i\in\mathbb Z_{\ge0}.
\]
Use zero for steps not taken. We need the finite set of distinct directions with \(D_R<C\). At any of these directions
\[
 WR=\lambda+\big(\lambda(C-D_R)+O(\epsilon)+o(1)\big)z,
\]
where the absolute error from \(\epsilon\) is at most \(\epsilon\) in the coefficient. There is a fixed positive gap from both 0 and \(\lambda\) in that coefficient, by the grid of mesh \(2^{-s}\). Therefore \(T_JWR\) lies strictly inside the first strip at level \(J\), with distances from the ends tending to infinity. At levels \(l\le J\) tending to infinity the same upper endpoint bound follows from \(P_l z\le1\). At each \(J+i\) the locations are above \(Q_{J+i}\) and below \(Q_{J+i+1}\) with distances tending to infinity. These statements hold for bounded perturbations, and at levels \(J,\ldots,k\) even for perturbations of size \(O(P_{J+i})\).

If an actual denominator would take \(D_R\) across \(C\), the child offset is zero. Indeed, at the smallest such \(d_i\) the new location is below \(Q_{J+i-1}\) by a distance tending to infinity, by the same gap and expansion. Larger \(d_i\) decrease the quotient further. Its lower bound is \(L_{J+i-1}\) by Section 1. This applies throughout bounded multiples of a block around the indicated location.

Write
\[
 R_i=\prod_{h=i+1}^s(1+2^{-h}z)^{-1},\qquad 0\le i\le s .
\]
Call these the selected directions. They correspond to paths starting from the top with some ones and then only zeros. These are the only paths giving the indicated products. Indeed the smallest required positive factor coefficient \(2^{-s}\) can only come from \(d_s=1\). Remove that factor and continue down the list. Equality of products here is polynomial equality, justified by their linear factors. In particular a deviation from the selected path pattern can never be repaired by appending steps.

We treat any congruence of real numbers modulo a positive integer as equality up to an integer multiple of that modulus. For a real \(u\) say it is active at level \(l\) if \(\lfloor u\rfloor\not\equiv Q_l\bmod3\). This is a condition on a phase only. Section 1 converts it to actual value information once a preceding pair is available.

We need the following placement result. Constants in it may depend on \(s\).

**Placement lemma.** For arbitrarily large \(J\equiv1\bmod4\) there is a closed interval of \(W\)'s of length at least \(\eta/T_{J-1}\), for a fixed \(\eta>0\), satisfying the above bound and the following properties.

* For selected \(R\), \(T_{J-1}WR\) is congruent modulo \(3\cdot 2^{s+1}\) to a number in \([\eta,1/10]\), and \(v_{J-1}\) at its floor has value 1 in a local \(0,1,1\) pattern with zeros at \(Q_{J-1}\bmod3\). The pattern holds for at least ten positions on either side.
* For every unselected direction with \(D_R<C\), the offset \(v_J\) vanishes at every integer within 10 of \(T_JWR\).

The proof in Sections 3–5 addresses the dependence between the many rational directions. Section 6 then completes the dynamical argument.

## 3. Two elementary counting facts

All constants in this section are fixed while \(N\) tends to infinity. We choose \(J\) in \([N,2N]\).

**Small products.** The number of distinct products \(ab\) with positive integer \(a,b\le A\sqrt N\), for fixed \(A\), is \(o(N)\). Here is an elementary density proof. Let \(\nu_Y(n)=\sum_{p\le Y}v_p(n)\) over primes. For fixed \(Y\), over integers \(1\le n\le X\) as \(X\to\infty\) the mean tends to \(\mu=\sum_{p\le Y}1/(p-1)\) and the variance tends to \(\sum_{p\le Y}p/(p-1)^2\le2\mu\). To see this sum the indicators of divisibility by \(p^j\). The tails for the first two moments are bounded by convergent geometric sums with at most linear weights. For two different primes use joint densities \(p^{-j}q^{-h}\). Also \(\mu\to\infty\), since otherwise \(\prod_{p\le Y}(1-1/p)^{-1}\) stays bounded despite dominating the harmonic sum through \(Y\). Outside \(O(1/\mu)\) of the factors, \(\nu_Y\ge3\mu/4\) by Chebyshev in the limit. Products of two such factors have \(\nu_Y\ge3\mu/2\), again an \(O(1/\mu)\) fraction of the integers through \(A^2N\). Count exceptional pairs separately, then let \(Y\to\infty\).

**Triangular gaps.** Fix positive integer bounds \(H,F\). Up to \(o(N)\) exceptions, whenever
\[
 E_b-E_m=hJ+c,\quad E_m-E_a=h'J+c',\qquad
 b>m>a\ge0,\quad 1\le h,h'\le H,\quad |c|,|c'|\le F
\]
with integer parameters, one has \((b-m)/h=(m-a)/h'\).
For \(m\le N^{11/20}\), eliminating \(J\) gives
\[
 h'(2b+1)^2+h(2a+1)^2=(h+h')(2m+1)^2+8(h'c-hc').
\]
For each \(m\) the number of pairs is \(O((m+1)^{2/3})\). Indeed the ellipse is a fixed shape scaled by \(O(m+1)\), and for large \(m\) the scale is comparable to \(m\). Parametrize it by rescaled sine and cosine. On a parameter interval of length \(\delta\), any three points span area \(O((m+1)^2\delta^3)\) by the linear Taylor term and quadratic remainder. For \(\delta\) a sufficiently small constant times \((m+1)^{-2/3}\), this is below \(1/2\). Three distinct lattice points on the ellipse are noncollinear and have area at least \(1/2\). Bounded or degenerate cases cost \(O(1)\). Summing gives \(O(N^{11/12})\), with \(J\) determined. For \(m>N^{11/20}\) put \(u=b-m,\ w=m-a\). Both are \(O(N^{9/20})\) by the gaps, and
\[
 (h'u-hw)(2m+1)+h'u^2+hw^2=2(h'c-hc').
\]
Unless the asserted ratios agree, each pair determines \(m\) and then \(J\), costing \(O(N^{9/10})\). The finite union over parameters proves the claim.

Consequently we can impose both of the following requirements for any fixed \(H,F\), still leaving arbitrarily large \(J\equiv1\bmod4\).

1. No \(E_b-hJ\) with \(1\le h\le H\) lies within \(F\) of any \(E_a\le (2H+5)J+2F\), \(a\ge0\). Indeed \(b,a=O(\sqrt N)\) in such a coincidence and \(2(hJ+c)=(b-a)(b+a+1)\) for \(|c|\le F\). Use small products.
2. Form a graph on \(0,\ldots,J-1\) with an edge from \(a\) to \(b>a\) if \(|E_b-E_a-hJ|\le F\) for \(1\le h\le H\). In every connected component of at least three vertices all edges have the same ratio \(\rho=(b-a)/h\). For consecutive edges use triangular gaps with tolerance \(2F\). For two edges sharing their smaller or their larger vertex, subtract to obtain the third gap. The two multipliers are distinct for large \(J\) since the larger endpoints are at least of order \(\sqrt J\) in a fork sharing a smaller vertex, and the smaller endpoints in a fork sharing a larger vertex have \(E_a>J+2F\) by requirement 1. Thus the difference multiplier is positive in increasing order. Equality of the two successive ratios yields the same ratio for the longer gap. Propagate along the component.

## 4. Simultaneous small phases

Clear all the finite direction denominators by a polynomial \(D(z)\) with \(D(0)=1\). Put \(W=XD(z)\), so \(g_R=DR\) are polynomials of degree at most \(H\) with dyadic rational coefficients and constant term 1. Fix \(B\) a multiple of 6 large enough that \(B\) times each coefficient is a multiple of \(3\cdot 2^{s+1}\). In this section our aim is that at each high scale \(l\), every \(T_lXg_R(z)\) is very close modulo \(3\cdot 2^{s+1}\) to the same signed, small, nonzero number. Its sign is chosen so the floor is active. We give the details because frequencies \(2^{E_l-hJ}\) from different scales may nearly coincide.

Choose positive integers \(A,G\), with \(B2^{-A}\) as small as desired, and \(G\) large enough that \(2^{1-G}\) times the largest sum of absolute coefficients of a \(g_R\) is below \(1/100\). We first record a scheduling fact. There is a fixed \(M\) such that, under Section 3 with sufficiently large fixed tolerance, we may choose integers
\[
 A\le d_l\le M\quad(l_*\le l\le J-1),\qquad
 l_*=\min\{l:E_l>J\},
\]
with the following property for \(l_* \le a<b\le J-1,\ 1\le h\le H\):
\[
 E_a+d_a\le E_b-hJ
 \quad\text{or}\quad
 E_a+d_a\ge E_b-hJ+d_b+G. \tag{1}
\]
Here \(d_l\) is a digit position offset, unrelated to the path entries of Section 2.

Choose \(d_a\) greedily in decreasing order of \(a\), starting at \(A\) and taking the least allowed integer. With \(c=E_b-hJ-E_a\) the forbidden interval is \(c<d_a<c+d_b+G\). Suppose for the first time \(d_a\) would exceed \(M\). Until the first jump above \(M\), including the jump that crosses it, we need only edges with \(|c|\le M+G\). This also holds for the already made choices, since any forbidden candidate used was between \(A\) and \(M\), with \(d_b\le M\). Use the graph of Section 3 with tolerance at least \(M+G\).

For an isolated vertex or a component of two vertices the choice needs at most \(2A+G\). Otherwise let \(\rho\) be the common ratio and \(x_l=l+1/2-J/\rho\). For every edge
\[
 c=(x_b^2-x_a^2)/2=\rho h\,x_a+(\rho h)^2/2.
\]
If \(\rho>R_0=10(A+G+1)\), at any vertex at most one outgoing edge has \(|c|\le 5(A+G+1)\), since \(c/h\) changes by at least \(\rho^2/2\) between distinct \(h\)'s. Its endpoint has \(x_b=\rho h/2+c/(\rho h)>A\), and hence takes \(d_b=A\), as all its outgoing gaps exceed \(A\). By downward induction \(d_a\le 2A+G\) throughout such a component. Indeed edges with more negative \(c\) end their forbidden intervals below \(A\) and those with larger positive \(c\) begin above this bound, using the induction bound on \(d_b\). The one remaining edge can at worst exclude the starting candidate up to \(2A+G\).

If \(\rho\le R_0\), start with a vertex requiring an increase. When the least allowed integer is above \(A\), it is an endpoint \(c+d_b+G\) of an interval excluding the preceding integer. In a first crossing of \(M\) use instead any such endpoint of an interval excluding \(M\). Follow these endpoints to increasing indices, stopping at \(d_t=A\). Every nonterminal vertex has \(x_l\le A\), since \(x_l>A\) gives all outgoing \(c>A\). Thus \(x_t\le A+HR_0=:U\). For the last edge \(l\to t\), write \(q=t-l\ge1\). Its chosen endpoint \(c+d_t+G=c+A+G\) strictly exceeds \(A\), including when this edge alone crosses \(M\). Hence \(c>-G\). But \(c=(x_t^2-x_l^2)/2=q x_t-q^2/2\), so \(x_t>q/2-G/q\ge1/2-G\). Since \(U>G\), this gives \(|x_t|\le U\). The number of edges is at most \(U-x_a\). By telescoping the chosen endpoint at the first vertex is at most
\[
 A+G(U-x_a)+(U^2-x_a^2)/2\le A+GU+(U^2+G^2)/2 .
\]
Choosing \(M\) greater than this and \(2A+G\) proves (1).


Take \(B=3\cdot 2^u\), with \(u\) large enough as above. Impose Section 3 for \(H+1\) and a tolerance \(F\) sufficiently large compared with the fixed quantities, including \(M\). In particular \(E_{l_*}>J+F,\ E_{l_*-1}<J-F\), by requirement 1 with \(a=0,h=1\). Let \(J\) tend to infinity through these choices. Take \(X_0\) the nearest multiple of \(B2^{-(J+\lfloor F/2\rfloor)}\) to \(\lambda(1+Cz)/D(z)\). Call a scale \(l_*\le l\le J-1\) low if \(E_l<(H+1)J\), and high otherwise. No \(E_l\) here is within \(F\) of any \(hJ,\ 1\le h\le H+1\). Define
\[
 X_1=X_0+\sum_{l\ {\rm high}}\sigma_l B\,2^{-E_l-d_l},
 \qquad
 \sigma_l=\begin{cases}-1&Q_l\equiv0\bmod3,\\1&\text{otherwise.}\end{cases}
\]
Uniformly at high scales, modulo \(3\cdot 2^{s+1}\),
\[
 T_l X_1 g_R(z)=\sigma_l B2^{-d_l}+\text{error},
 \qquad |\text{error}|\le B2^{-d_l}/10. \tag{2}
\]
Indeed for \(w=E_l-hJ,\ 0\le h\le H\), we have \(w>J+F\), so \(2^w X_0\) vanishes modulo \(B\). At \(h=0\) the earlier digits vanish modulo \(B\), since consecutive triangular numbers are separated by more than \(M\). The digit at \(l\) contributes the displayed main term. At \(h>0\) the digits at \(l\) and above are negligible. Earlier ones either vanish modulo \(B\) or have total absolute contribution at most \(2B2^{-d_l-G}\), by (1) and the geometric series for distinct digit positions. The contributions with scale above \(l\) at \(h=0\) tend uniformly to zero, since \(l_*\to\infty\). The choice of \(G\) proves (2).

### Low scales

For low \(l\) there is exactly one \(h_0\in[1,H]\) with \(w_0=E_l-h_0J\) between \(F\) and \(J-F\). Terms with \(h<h_0\) vanish for \(X_0\) modulo \(B\) as before, and terms with \(h>h_0\) have size \(O(2^{-F})\). At \(h_0\),
\[
 2^{w_0} X_0=2^{w_0}\lambda+O(2^{-F})=2^u m_l+O(2^{-F})
\]
for some integer \(m_l\). Indeed \(X_0=\lambda+O(2^{-J})\). No \(E_a\) lies within \(F\) of \(w_0\), by Section 3. The earlier terms of the series for \(\lambda\), including \(28/8\), thus give multiples of \(2^u\) and the rest a geometric tail. In particular we retain the integer residues
\[
 b_i=2^u m_l [z^{h_0}]g_{R_i}(z)\pmod3,\qquad 0\le i\le s .
\]
The digits used for high scales contribute \(o(1)\) here.

At this scale we can add a bounded \(t_0\) to the phase at exponent \(E_l\), and if \(h_0\ge2\) a bounded \(t_1\) at exponent \(E_l-J\), to any required fixed accuracy. First choose the shifts for the selected directions.

* If \(h_0=1\), there are at most two different residues \(b_i\), since
\([z]g_{R_i}=[z]D+2^{-s}-2^{-i}\) and powers of 2 are \(1\) or \(-1\) modulo 3 after clearing powers of 2. A common shift \(t_0\) puts both in the active intervals with fractional part \(1/2\).
* If \(h_0\ge2\), take \(t_1=3m\) with \(0\le m<2^s\), and choose \(t_0\) so that \(t_0+([z]D+2^{-s})t_1=Q_l\bmod3+1+2^{-s-2}-b_0\), where \(Q_l\bmod3\) denotes its representative in \(\{0,1,2\}\). The resulting phases are
\[
 b_i+t_0+([z]D+2^{-s})t_1-3m/2^i .
\]
Direction \(i=0\) is active. For \(i=1,\ldots,s\) choose bit \(i-1\) of \(m\) in that order. It moves the new phase by \(3/2\) modulo 3, leaving earlier ones unchanged. Two such alternatives cannot both lie in the forbidden interval of length 1. All phases are at distance at least \(2^{-s-2}\) from integers.

Here and below take bounded representatives for the shifts. To implement them round each \(t_h\) to the nearest multiple of \(B2^{-K}\), with a fixed large \(K\), and add that rounded number times \(2^{-(E_l-hJ)}\) to \(X_1\). Use only \(h=0\), and \(h=1\) where allowed. Every modified exponent is greater than \(J+F\). It is separated by more than \(F\) from every other exponent \(E_b-h'J\) in use, including those for high scales, for large \(J\). This follows from requirement 1 of Section 3 after subtraction, since the smaller triangular number in a potential collision is at most \((H+1)J\). When the multipliers agree, the triangular gaps alone suffice. Thus at a different, larger exponent the change vanishes modulo \(B\), and at a smaller exponent the aggregate error is \(O(2^{-F})\) by summing over distinct integers. Choose \(K\) first to preserve the low-scale margins, then \(F>K\) large enough for all error bounds here and in (2). The resulting \(X_2\) keeps all selected phases active and a fixed positive distance from integers at every scale from \(l_*\) through \(J-1\). Formula (2) still holds at high scales with error allowance \(B2^{-d_l}/5\). All changes in \(X\) to date beyond rounding \(X_0\) sum to \(O(2^{-J-F})\), within the specified bound on \(W\) with room to spare.

## 5. Suppressing unwanted paths

For each unselected \(R\) with \(D_R<C\), reserve a distinct scale \(b=J-L\), where the finitely many integers \(L\) are large constants, greater than \(2H+10\). These are high scales once \(J\) is large. At its reserved scale we will put the unwanted direction strictly inside the forbidden phase interval, keeping all selected ones active.

The polynomials \(g_{R_i}\) are linearly independent over the reals. Divide by \(D\) and successively inspect the unique remaining pole at \(-2^1,-2^2,\ldots,-2^s\), then the constant. We claim there is a real linear functional on the coefficient vectors taking each \(g_{R_i}\) to an active phase at \(b\) and \(g_R\) to an inactive phase, all strictly away from integers. When \(g_R\) is outside their span this follows by independence. Otherwise write \(g_R=\sum_i\alpha_i g_{R_i}\), with \(\sum\alpha_i=1\) by constant terms. If some \(\alpha_i\) is nonintegral, choose an integer \(m\) such that \(3m\alpha_i\) modulo 3 lies in \([1,2]\). Indeed a nonzero fractional part or its negative is in \((0,1/2]\), and one may take the first multiple to reach \(1/3\) if needed. Prescribe a common active value \(y\) to all selected polynomials, adding \(3m\) to the \(i\)-th. With \(y\) near \(Q_b+1/2-3m\alpha_i\bmod3\), the unwanted value is strictly inside the inactive interval, and the selected ones can avoid all endpoints and integers. If all coefficients are integers, at least one is negative since the unwanted polynomial is distinct from every selected one. Then \(\sum|\alpha_i|\ge3\). Prescribe values within \(1/2\) of \(Q_b+2\), displaced in the direction of the signs of \(\alpha_i\) to increase their weighted sum by \(3/2\). This can use the closed range of displacements \([-1/2,1/2]\). The unwanted phase is \(Q_b+1/2\bmod3\). A small perturbation avoids integers. The claim follows.

We can implement this functional as an additive change at the reserved scale. For each \(0\le h\le H\) let \(t_h\) be its coefficient on \([z^h]\), rounded to a multiple of \(B2^{-L}\). Add to \(X_2\)
\[
 \sum_{h=0}^H t_h 2^{-E_b+hJ}.
\]
At the reserved scale only the matching exponents matter modulo \(B\) up to \(o(1)\), since mismatches are separated by at least \(J\). The terms at a lower scale \(b-i,\ i>0\), have exponents in the changes to the phases of the form
\[
 (h-h'-i)J+iL+i(i-1)/2,\qquad 0\le h,h'\le H.
\]
For \(1\le i\le H\) these are at least \(L\) or tend to \(-\infty\). For \(i>H\) the maximum tends uniformly to \(-\infty\), since \(E_{b-i}\) decreases with \(i\). At a higher scale \(b+i\le J-1\) the exponents are
\[
 (h-h'+i)J-iL+i(i+1)/2 .
\]
The only additional case is \(h'=h+i\), with \(1\le i\le H\), giving at most \(-L+1\). Thus the perturbation at every other scale is \(O(2^{-L})+o(1)\) modulo \(3\cdot 2^{s+1}\).

In applying this argument the functionals can be fixed in advance for all three residues of \(Q_b\), using bounded representatives. Choose \(A\) in Section 4 large enough that the initial high-scale phases close to zero cause errors much smaller than their margins at a reserved scale. Choose the distinct \(L\)'s large enough to make both the rounding errors and the sum of the cross-effects negligible compared with all margins, including the small but fixed \(B2^{-M}\). The modifications of \(X\) are \(o(2^{-J})\) since \(b=J-O(1)\). This specifies the needed order of the constants independently of the eventual \(J\).

At \(J-1\), \(Q_{J-1}\equiv2\bmod3\), so the selected phases are small and positive modulo \(3\cdot 2^{s+1}\) by (2). All conclusions on phases persist on an interval of \(W\) of length at least \(\eta/T_{J-1}\) for sufficiently small fixed \(\eta>0\), by the uniform margins and \(T_l\le T_{J-1}\).

We now verify the conversion to values. At \(l_*-1\), for every direction under consideration,
\[
 T_{l_*-1}WR=Q_{l_*-1}+1+O(2^{-F})+o(1),
\]
strictly above \(Q_{l_*-1}+1\), since \(WR>\lambda\). At \(l_*\) the quotient by \(P_{l_*}\) therefore samples the first one of the initial pair. The location is far enough from the left block boundary because \(E_{l_*}>J+F\), \(WR-\lambda\) is bounded below by a positive constant times \(2^{-J}\), and \(F\) is sufficiently large. It is also far from the right one. Thus the local rule of Section 1 gives the pattern \(0,1,1\) with zeros at \(Q_{l_*}\bmod3\) throughout a neighborhood of radius 10. At each successive selected scale, the preceding floor is active and surrounded by this pattern, so the preceding sampled pair is known, including the zero before it. The preceding fractional part is bounded away from 0 and 1, so the new location is far inside its block. Section 1 propagates the pattern up to \(J-1\).


For unselected directions arrange additionally that their phases from \(l_*\) to \(J-1\) stay away from integers. This costs no extra conditions on \(J\). At low scales, before rounding, perturb the free common shift \(t_0\) slightly to avoid integers in all finitely many directions, keeping all selected phases strictly active. There are only finitely many shift patterns to consider, because the retained coefficients times \(2^u m_l\) depend modulo 3 only on \(m_l\bmod3\). At reserved scales one can likewise perturb the coefficient on the constant term. All margins can thus be fixed before choosing the accuracies. At other high scales (2) applies to every direction. Reduce \(\eta\) if needed.

Hence an unselected direction has the same local pattern up to and including its first inactive scale, which occurs no later than its reserved scale. Its floor then has value offset zero. At every subsequent scale up to and including \(J\) that zero forces a whole zero sample block, and the next location is far inside the block. This gives a neighborhood of radius 10 of zeros at \(J\). The placement lemma is proved.

## 6. The top levels

For \(0\le i\le s,\ i\le t\le s\), put
\[
 Y_{i,t}=W T_{J+i}R_t,\quad M_i=Y_{i,i},\quad
 M_i=(P_{J+i}+1)M_{i-1}\ (i\ge1).
\]
Also use \(Y_{-1,t}=WT_{J-1}R_t\). The variables are real. We will select \(W\) within the interval of the placement lemma. The goal at step \(i\) is
\[
 v_{J+i}(\lfloor M_i\rfloor)=i+1 .
\]
At each step we keep every \(Y_{i,t}\) with \(t>i\) active with fractional part bounded away from 0 and 1. The actual offset near its floor then follows the \(0,1,1\) pattern with the prescribed phase. All positive lower bounds on interval lengths or distances in these steps can depend on \(s\), but stay fixed as \(J\) grows.

Here are the local facts underlying the construction.

1. At any stage, directions already deviating from the selected paths yield zero offset throughout a neighborhood of radius 10 of their real locations. At \(J\) this is the placement lemma. At the next stage both preceding samples are zero by induction. Indeed the direction remains unselected for every denominator or crosses the cutoff of Section 2. A displacement of at most 12 before division displaces the real quotient by at most \(12/P_{J+i}\), and flooring adds less than 1. This proves the claim by induction.
2. At \(Y_{i,t}\) with \(t>i\), all denominators with positive offset give zero by the same path argument. The zero-offset denominator samples at \(Y_{i-1,t}\). If the latter is active, has the prescribed local pattern and has fractional part bounded away from both ends, the rule of Section 1 propagates that pattern through a neighborhood of radius 10 of \(Y_{i,t}\). To use the preceding gap and pair we need only displacements of at most \(4P_{J+i}\), hence less than 6 after division and rounding in the child directions. At \(i=0\) use the first strip and the placement lemma. This argument applies also to \(M_0\).
3. At \(M_i\), \(i\ge1\), the denominators \(P_{J+i},P_{J+i}+1\) sample respectively at the floors of \(Y_{i-1,i},M_{i-1}\). For the first, the preceding phase conditions give offset 1. For the second, the preceding goal gives offset \(i\). Larger actual denominators give offset zero by fact 1 or the cutoff. In particular as \(W\) ranges over an interval on which these conditions hold, every integer \(j\) in the corresponding real \(M_i\) interval satisfies
\[
 h_{J+i}(j)=
 \begin{cases}
 1&v_{J+i}(j)=0,\\
 i&v_{J+i}(j)=1,\\
 0&v_{J+i}(j)\ge2 .
 \end{cases} \tag{3}
\]
Indeed for each integer take the parameter giving \(M_i=j\). This use of a real interval avoids any assumption about rounding a long chain of quotients.

For \(i\ge2\), (3) produces a period of four successive \(h\)'s \(1,i,0,0\) up to rotation, after a bounded transient. After two steps the last two entries lie in \(\{0,1,i\}\). The cycle of pairs is \(00,01,1i,i0\), and the other pairs \(0i,10,11,i1,ii\) feed into it by the sum rule. Thus \(v=i+1\) occurs every four steps in the interior. For \(i=1\) the rule produces \(1,1,0\) up to rotation. Its phase needs extra attention below.

### Base and first period

On the starting interval the real variable \(M_0\) ranges over a length tending to infinity, at least a fixed positive multiple of \(P_J\). The exact differences satisfy
\[
 Y_{i,t+1}-Y_{i,t}=Y_{i-1,t}/2^{t-i+1}\quad(t\ge i).
 \tag{4}
\]
For \(i=0\), the numbers \(Y_{-1,t}\) are small positive modulo \(3\cdot 2^{s+1}\) by the placement lemma. Thus for all \(t\), \(Y_{0,t}-M_0\) is congruent to a number in \([0,1/10]\) modulo 3.

Take \(M_0=A_0+\theta_0\) for consecutive choices of integers \(A_0\equiv Q_J+1\equiv1\bmod3\) and \(\theta_0\in[1/3,1/2]\). Here \(Q_J\equiv0\bmod3\). Fact 2 gives the base goal and all required active phases.

Put \(P=P_{J+1}\). The residue of the first period in (3) is independent of the choice of \(A_0\). Indeed
\[
 A_0=P D_0+H_0,\qquad D_0\equiv0\bmod3,\quad
 0<H_0<P/10,\qquad H_0\equiv1\bmod3 ,
\]
since \(M_0/P=Y_{-1,0}/2\) and the latter has small positive residue, bounded away from zero. The two denominators \(P,P+1\) sample their first ones of a pair starting at
\[
 j_0=P(A_0+D_0),\qquad j_1=(P+1)A_0=j_0+H_0,
\]
respectively. For the first denominator the sampled index at \(M_1\) is \(A_0+D_0\), since \(\theta_0\in[1/3,1/2]\). Both indices are \(1\bmod3\), preceded by the known zero. For at least two steps before \(j_0\) both samples are zero. Larger denominators have zero sample throughout the needed interval by fact 1 and the cutoff, since the displacement from \(M_1\) is less than \(2P\). Hence \(h_{J+1}\) repeats \(1,0,0\) from \(j_0\) to \(j_1-1\), ending in 1. From \(j_1\), both samples are 1 through the full interval of \(M_1\) being used. Thus \(v_{J+1}=2\) there at the integers congruent to \(j_1+1\bmod3\), with the same residue for all these choices of \(A_0\).

### Maintaining all later phases

We give the precise induction to prevent a possible incompatibility between the period of (3) and the phases still needed. At the end of a step \(i-1\) we have a progression of integers \(A_{i-1}\) of length tending to infinity and spacing 3 if \(i-1=0,1\) or 12 otherwise. For each integer we can use all
\[
 M_{i-1}=A_{i-1}+\theta,\qquad \theta\in I
\]
for a common closed interval \(I\subset(0,1)\) of length bounded below. All earlier goals and phase conditions hold on these choices. The base case was just obtained.

Let \(i\ge1\). Take a single integer from near the start of this progression, with room to increase it by a bounded number of steps, and initially take \(\theta\) at the midpoint of \(I\). For \(1\le m\le s-i\) let
\[
 \Delta_m=Y_{i,i+m}-M_i
 =\sum_{h=i}^{i+m-1}Y_{i-1,h}/2^{h-i+1}
\]
at this reference choice. Increasing \(A_{i-1}\) by a bounded integer \(u\) changes this difference by
\[
 u(1-2^{-m})+o(1), \tag{5}
\]
uniformly over our finite choices, since \(Y_{i-1,h}/M_{i-1}=R_h/R_{i-1}=1+O(2^{-J})\). A further change of \(\theta\) by \(\gamma\) changes it by at most \(2|\gamma|\).

Choose a target residue for \(\lfloor M_i\rfloor\) modulo 3 and a target interval for its fractional part. For \(i=1\) use the fixed residue of \(j_1+1\) above and the initial fractional interval \([1/4,3/4]\). Skip the preliminary two-translate selection and begin the binary choices at \(m=1\).

Only for \(i\ge2\), use the fact that period four allows every residue modulo 3 in a long interval, regardless of the entering phase. In this case first ensure \(M_i+\Delta_m\) is active for \(m=1,2\) when present. On the circle of length 3 each condition excludes one interval of length 1, leaving total length at least 1 after both conditions. A residue and a fractional interval can be chosen with fixed positive margin from all integer endpoints involved. For example remove small neighborhoods of integers for the main phase and these two translates, then choose a longest remaining allowed component. Its length is bounded below because the number of cuts is bounded.

For the remaining \(m\), in increasing order, add either 0 or \(3\cdot2^{m-1}\) to the shift \(u\) of \(A_{i-1}\), starting at \(u=0\). For \(i=1\) begin at \(m=1\). Otherwise begin at \(m=3\). All shifts respect the progression spacing. In the ideal part of (5) each new choice has no effect modulo 3 at earlier \(m\)'s and gives alternatives separated by \(3/2\) at the new one. At least one alternative is active at any given point. We can keep an interval of length bounded below, with the new phase separated from integers. Indeed remove neighborhoods of all integers of both translates, of radius at most \(1/100\) of the current interval length, and keep a longest remaining component with a working alternative. On an interval of length at most 1 there are only a bounded number of such cuts. Repeat finitely many times. This argument uses only \(s\), so every retained margin and length can be bounded below independently of \(J\).

Fix the resulting \(A_{i-1}\) and restrict \(\theta\) to a sufficiently small fixed interval about its reference midpoint. The errors in (5) then preserve all the chosen strict margins for large \(J\). As \(\theta\) varies, \(M_i=(P_{J+i}+1)(A_{i-1}+\theta)\) ranges over an interval of length tending to infinity. In its middle, (3) gives a progression on which the new goal holds. For \(i=1\) its residue modulo 3 was already determined. For \(i\ge2\) intersect the period-four progression with the chosen residue modulo 3. This leaves a progression of spacing 12 and length tending to infinity. For each of its integers we may vary the fractional part through the chosen common interval, keeping all preceding and current requirements. Fact 2 supplies the local patterns needed for the next step. This closes the induction, also when there are no further phases to impose.

At \(i=s\) we obtain \(a(\lfloor M_s\rfloor)=2^{J+s}+s+1\). The indices are positive and \(J\) is arbitrarily large. For any fixed binary modulus choose \(r\) to be the desired positive representative, using the modulus itself for residue zero, and take \(J+s\) at least its binary exponent. This proves the theorem.

## Scope

The argument constructs large representatives of each fixed residue. The \(J\) needed for a prescribed \(r\) may be extremely large relative to \(r\). No first-visit estimate or exact hit at \(r\) is inferred. No assertion is made about the two uniform adjacent-rise tests in [the proposed split](https://github.com/lefttosolve2/open-math-agents/pull/262882), including the failed early test at 10.
