# Embedding the all-start property into R1.H2

## 1. A change of row

Use the local assertion (d,u,S) of
[GrowingClockLift](GrowingClockLift.md). Suppose

    0<a<d,        v>=u,       d-a<=9(v-u),       a+9v<=10^u.

Then (a,v,S) is also a local assertion.

Indeed let q be the
least nonnegative integer of digit sum d-a. In w places all sums
from 0 to 9w occur. Thus 0<q<10^(v-u), and every 0<=p<q satisfies
s(p)<d-a. For the latter claim note that s(p+1)<=s(p)+1, so a sum
at least d-a before q would imply equality there or earlier.

Write U=10^u. From any permitted initial position y<a+9v<=U, follow
the local rule y -> y+a+s(y) up to the first crossing of qU. Each
preceding step has length at most d-1+9u < U, since d+9u<=a+9v.
The crossing gives a position qU+z with 0<=z<d+9u. Furthermore
a+y doubles modulo three at each step, and at that position it is
congruent to d+z. This supplies the entrance condition. The next
steps while in the cell are exactly those of (d,u,S) in coordinate
z. Thus S occurs before the full parent exit.

In particular if d>9 and d+9u+8<=10^u, take a=9 and

    v=u+ceil((d-9)/9).

This gives the conclusion in vick33's R1.H2 simultaneously for
every target in S, with h=1. In its quantifiers the equality
t+t'+s(t')+2=9(1+v) implies t<9+9v. Together with t nonzero
modulo three this is the required entrance condition. The remaining
size tests hold by 9+9v<=10^u and v>=1. No input occurrence of a
translate by nine is used. This is a sufficient route only.

## 2. Application to the 31 lifted targets

Use the notation of (2) of GrowingClockLift with b=10^k, fixed
G,n,h,R and A=G(10^(h+R)-10^h). Put

    u=10^ceil(0.99k),    K=h+R,     w=2K-1,    c=floor(4.5(h-u)).

For each g choose d_g as the largest integer satisfying

    d_g<=gb-9(k+1)-55,           d_g=c modulo nine.

This choice is made **after** h. Since it loses at most eight more
units, d_g is in (3) of [LocalClock](LocalClock.md), and throughout
the stated range of n the inequalities n<=epsilon d_g and 2d_g<10^u
hold for k sufficiently large. Put

    D_g=A-9R+d_g-c.

Thus D_g is a positive multiple of nine. The lifted assertion has
row D_g and exponent w for the whole group A+S_g. This proves the
R1.H2 conclusion immediately with witnesses D_g/9 and w for that
group. Indeed D_g+9w<10^w by the size bounds of GrowingClockLift,
and every reflected start in R1.H2 is permitted.

In fact all 31 values now admit **one** R1.H2 pair. Use

    a=9,        v=w+ceil((A+9b)/9).

For all g, 9<D_g<=A+9b and D_g-9<=9(v-w). Also
9+9v<=A+9b+9w+17<10^w for sufficiently large k by
A<G·10^K<=10^(n+K), n<=K/2 and w=2K-1. The embedding from
Section 1 applies to each group separately for this same (a,v).
This proves the claim with witnesses 1,v. Each permissible start
has all 31 jumps, possibly at different times.

## 3. First occurrences for the lifted targets

For m in A+S_g use a=1 and v_g=w+ceil((D_g-1)/9). The embedding
still applies since 1+9v_g<=D_g+9w+8<10^w. The first crossing
of 10^v_g by the true orbit has offset below 9v_g with 1 plus
that offset nonzero modulo three. Thus m occurs at a total less
than 2·10^v_g. Since D_g<=A+gb<=m,

    v_g<=m/9+2K,                K<=log10(2m).

Conversely any total with digit sum m has at least ceil(m/9) places.
Up to the first occurrence all jumps are at most 9(v_g+1) by the
upper bound on the total. With n_m denoting the first index in
A065075, m>1, we obtain

    2+(10^(ceil(m/9)-1)-1)/(9(v_g+1)) <= n_m <= 2·10^v_g+1,

and in particular log10 n_m=m/9+O(log m) uniformly on the listed
lifted family. No statement about arbitrary tails is inferred.
