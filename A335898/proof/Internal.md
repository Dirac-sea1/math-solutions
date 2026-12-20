# Repeated plateaus away from the powers of two

For the [registered A335898](../README.md), each \(3\cdot2^k\), \(k\ge0\), is followed at some occurrence by \(3\cdot2^k-1\). The argument supplies both exact values and the corresponding R1.H2 inequalities wherever those residues are admissible. This is a partial result.

Use the dyadic bounds proved in [Plateau.lean](Plateau.lean), based on connoranderson's plateau extension, and the prefix bound in [Barrier.lean](Barrier.lean). Write \(p=2^i,\ i\ge2\) and let \(L_p,M_p\) in this note denote the plateau indices indexed by **height**. Then \(a(n)\le p\) for \(n<M_p\), \(a(n)\ge p\) for \(L_p\le n<M_{2p}\), \(2L_p+1\le M_p\), \(L_{2p}=2pL_p+2\) and \(M_{2p}=2pM_p+1\). The checked code indexes instead by \(i-2\).

Suppose \(p\le v\le2p,\ 1\le d<v,\ L_p<u\le l<r\le M_{2p}\) and
\[
 2vu+2\le 2pr,\qquad 2vl+2\le2dr.
\]
Assume all terms before \(r\) are at most \(v\), those on \([u,r)\) at least \(d\), and those on \([l,r)\) equal to \(v\). Then the same hypotheses hold with
\[
 (p',v',d',u',l',r')=(2p,2v,2d,2vu+2,2vl+2,2vr+1).
\]
The numerical inequalities follow by multiplication, using \(L_{2p}\le2vu\) and \(r'\le M_{4p}\).

For the upper bound before \(u'\), indices below \(M_{2p}\) are already covered by the dyadic upper bound. At the remaining indices, the preceding two denominators are at least \(2p\), since \(M_{2p}-2\ge L_{2p}\). The indices being divided are below \(2pr\), so both quotients are below \(r\), proving the upper bound.

Proceed forward from \(u'\) through \(r'-1\). By induction both denominators are at most \(2v\), so the quotients are at least \(u\), and at least \(l\) once the new index reaches \(l'\). For a parent index \(j\) the following lower bounds ensure \(j/a(j)<r\) before rounding.

| Parent range | Lower bound on \(a(j)\) | Strict upper bound on \(j\) |
|---|---:|---:|
| \(u'-2\le j<u'\) | \(2p\) | \(2pr\) |
| \(u'\le j<l'\) | \(2d\) | \(2dr\) |
| \(l'\le j<r'-1\) | \(2v\) | \(2vr\) |

The first row is dyadic and the other two use induction. Adding the sampled values proves all required bounds. In particular both \(r'-2\) and \(r'-1\) lie on the new plateau, since \(l'\le2dr\) and \(d<v\). At the next step their quotients are \(r-1\) and \(r\), so \(a(r')=v+a(r)\). The difference from the plateau is preserved exactly.

Start at \(p=4,\ v=6,\ d=5,\ u=35,\ l=42,\ r=55\). The two inequalities are \(422\le440,\ 506\le550\), and all sequence hypotheses plus \(a(55)=5\) are checked directly in [Internal.lean](Internal.lean). Thus every doubling keeps a drop by one. For height 3 use indices 8 and 9. No first-passage monotonicity or conditional rise lift is used.
