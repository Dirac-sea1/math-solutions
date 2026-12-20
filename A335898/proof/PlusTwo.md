# Exact rises from one to two above every power of two

The original recurrence is due to Altug Alkan following Andrew R. Booker, with Lean statement by @eltociear. The proof uses the plateau construction of [connoranderson](https://github.com/connoranderson/open-math-agents/blob/d0edab4d6eb766f35bce69c079e1b9c4d3e4cf8f/reductions/oeis-a335898.R1.H1.R1.lean) and the first-strip viewpoint. An earlier [finite overlap construction](https://github.com/PythonProgrammer77/open-math-agents/commit/58bad4144a3f24d8150320c23a6f207d28db74fc) is documented on the public desk. The argument below treats arbitrary height by lifting intervals.

**Claim.** For every \(k\ge0\) there is an adjacent rise \(2^k+1,2^k+2\). In particular R1.H2 holds whenever the nonzero residue in it equals \(2^k+2\), by the R1 index bound on an exact hit.

Use the notation and the proof of the first strip in [Section 1](DyadicOffsets.md). Put \(M_l=Q_l+1\), with \(M_2=29\) and \(M_l=P_l M_{l-1}+1,\ P_l=2^l\). Call an index at level \(l\) good if it is the first or second 1 in a run beginning immediately after a 0 in the offsets \(v_l=a-P_l\). We require just the preceding 0 and the ones up to that index. At level 2 the indices \(29,30,32,33\) are good by direct computation.

**Propagation.** At level \(l\ge3\), let \(x\) lie in \([Q_l,Q_l+M_{l-1})\). If \(\lfloor x/P_l\rfloor\) is good at level \(l-1\) and the run's preceding zero has index congruent to \(Q_{l-1}\bmod3\), then \(x\) is good whenever \(x\not\equiv Q_l\bmod3\), with preceding zero congruent to \(Q_l\bmod3\). In what follows we include this congruence in the meaning of good. Indeed the preceding zero block forces a reset, and the blocks of ones give the local period \(0,1,1\) beginning at \(P_l\) times the first index of the run. This starting position is congruent to \(P_l M_{l-1}=Q_l\bmod3\). All samples used from the run are at indices at least \(M_{l-1}\) in the applications. If the run starts there, use the reset at \(Q_l\). The same argument gives goodness at all positions off that zero phase in \([Q_l,Q_l+2P_l)\), since \(M_{l-1}\ge2P_l\) and the initial two ones follow \(Q_{l-1}\).

**Two simultaneous phases.** Fix \(p=8w,\ w\ge2\). In every integer interval \([b,b+3p)\) and for every forbidden class \(c\bmod3\), some subinterval of length \(2w=p/4\) has both floors by \(p\) and \(p+1\) outside that class. To see this choose one of the three starts \(b,b+3w,b+6w\), say \(d\), such that
\[
 0\le d\bmod p\le p-2w,\qquad
 2\le d\bmod(p+1)\le p+1-2w.
\]
For the first test the bad residues make a cyclic interval of \(2w-1\) positions and the minimum circular separation of the three starts is \(2w\). For the second test the bad interval has \(2w+1\) positions and the separation is \(2w+1\). Each test excludes at most one start. At the three subintervals of length \(2w\) starting at \(d+jp,\ j=0,1,2\), both floors are constant on each subinterval and advance by one from one subinterval to the next. The second remainder loses \(j\), which explains the lower bound 2. Each floor excludes one of the three subintervals. They fit in the given interval because \(6w+2p+2w=3p\).

**Windows.** Let \(p=2^k,\ k\ge4\). At levels \(l\le k-1\) with \(M_l\ge p/2\) we seek an integer interval of length \(p/4\) inside
\[
 [(p+1)M_l+p/8,\ (p+2)M_l)
\]
on which \(\lfloor t/p\rfloor,\lfloor t/(p+1)\rfloor\) are both good at level \(l\).

At level 2 the condition holds only for \(p=16,32\). For these use the longer intervals \((p+1)29+[19,27)\) and \((p+1)29+[8,24)\), respectively. The two floors are \(32,30\) and \(30,29\), respectively.

If \(l\ge3,\ M_{l-1}<p/2\le M_l\), put \(m=M_l\) and write \(t=(p+1)m+u\). Both floors lie in \([Q_l,Q_l+2P_l)\) throughout the indicated range of \(t\). Indeed \(m=P_l M_{l-1}+1\le P_l p/2\), so the larger floor is strictly below \(m+2m/p\le Q_l+1+P_l\). For \(p/2\le m\le13p/8\) take \(p/8\le u<3p/8\). The smaller floor equals \(m\), the larger is \(m\) or \(m+1\). For \(13p/8<m\le27p/8\) take \(11p/8\le u<13p/8\). The smaller floor equals \(m+1\) and the larger is \(m+3\) or \(m+4\). All are good. If \(m>27p/8\), the allowed interval has length at least \(3p\) so the two-phase argument applies with \(c=Q_l\).

Otherwise lift a window from level \(l-1\) by multiplying both endpoints by \(P_l\). Its new length is at least \(3p\), since \(P_l\ge16\) for \(l\ge4\) and the base windows at \(l=2\) had length \(p/2\). The lower bound is preserved because \((P_l-1)p/8\ge p+1\) for \(l\ge4\). At \(l=3\) the explicit lower offsets 19 and 8 give the bound directly. The new upper endpoint is at most \((p+2)Q_l\). Both floors therefore lie in \([Q_l,Q_l+M_{l-1})\), using \(p\ge2P_l\). After dividing them by \(P_l\) and taking floors we get the two already good indices at the previous level by integer division in either order. The two-phase argument now gives the required next window by propagation. This proves the induction.

**Conclusion.** At \(l=k-1\) the condition \(M_l\ge p/2\) holds. The resulting window has at least four consecutive indices. At \(p=8\) use \([261,265)\) directly, where the two floors are among \(29,30,32,33\). On these windows each denominator \(p\) or \(p+1\) samples \(p/2+1\). Every larger actual denominator samples \(p/2\), since \(t<(p+2)M_{k-1}\) and Section 1 bounds the quotient below by \(L_{k-1}\). All actual denominators are at least \(p\). Thus four terms of \(h_k\) follow the binary rule of [OffsetCore.binary_hit](OffsetCore.lean). After the first two, a pulse occurs exactly when the two preceding entries are not both pulses. There must be consecutive pulses among the four, forcing \(p+2\) at the next index. At the second pulse the term is \(p+1\), since it cannot exceed \(p+1\) while giving a pulse and the first pulse already contributes one above baseline. The offset of the sample just before the window is nonnegative by the plateau bounds. For \(p=1,2,4\) use the rises starting at indices \(6,10,35\).

This proves an exact infinite family. The general target and even the specific scaled-boundary alignment of the conditional PR are stronger requirements.
