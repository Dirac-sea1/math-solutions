# A transfer with unequal leading and subtractive coefficients

## 1. Statement

Use decimal digit sum s. A local assertion (d,u,E) means that
from **every** integer start 0<=y<d+9u with d+y nonzero modulo
three, the path y -> y+d+s(y) has every member of E as a jump
at a position below U=10^u. Different targets may use different
positions.

Fix a digit partition as in [PartitionDigits](PartitionDigits.md).
Its indices are j=0,...,r with r>=1, positive coefficients c_j
coprime to ten, signs sigma_j, and rational shifts t_j. Require
sigma_r=1. The positive and negative lists of labels (t_j+l)/c_j,
1<=l<=c_j, agree as multisets. In particular

    sum_j sigma_j c_j=0,       S=sum_j sigma_j is even.

The order of the lower clocks is arbitrary. There are positive
integers C,n0 and a positive real lambda, depending only on this
fixed pattern, with the following property. For a local assertion
(d,u,E), take positive integer parameters

    2d<10^u,        max(u,n0)<=n<=lambda d,      1<=G<=10^n,
    Cn<=h<=2Cn,
    h+10j n<=R_j<=h+(10j+1)n                     (1<=j<=r).

Put

    H=10^h,        N_j=10^R_j,        H_0=H,        H_j=N_j H_(j-1),
    K=h+sum_(j=1)^r R_j,         M=H_r=10^K,         w=2K-1,
    A=G sum_(j=0)^r sigma_j c_j H_j.                         (1)

Then **(d',w,A+E) is a local assertion** for the positive row d'
specified below, with d'=A+d+O(K) and d'+9w<10^w. Here A+E
denotes the set of sums A+e for e in E. All implied constants may
depend on the fixed pattern. By the actual prefix entrance lemma
in [ExitCriterion](ExitCriterion.lean) every one of these targets
occurs on the original A065075 orbit.

For example, for all sufficiently large k put b=10^k and take

    lambda b/4<=n<=lambda b/3.

Then for each allowed choice of G,h,R_j, the original sequence
attains A plus **all 31** values in [ClockCoverage](ClockCoverage.md)
at k. The pattern (c_0,c_1,c_2,c_3)=(1,1,1,3) with the first
three signs negative gives

    G(3H_3-H_2-H_1-H_0)+s0                                  (2)

for every one of those 31 summands s0. No single subtractive
coefficient equals the leading coefficient. Further explicit
patterns have leading coefficient 21 or 231 and several distinct
subtractive coefficients. All are covered by the same theorem.
The prior [two-clock lift](GrowingClockLift.md) used a single
coefficient at two places.

Section 6 gives one pair of R1.H2 witnesses for all 31 at once
and a bound for their first occurrence indices. The proof still
requires large gaps and a digit partition. It does not give an
exact hit for arbitrary eligible integers.

## 2. Constants and digit adjustment

Use T,rho from [PartitionSigns](PartitionSigns.md) and set

    a=r+2+max_j c_j,       L=100a,        epsilon=10^(-L),
    B=1000a(T+L+1),        J=10^B,        C=10^5 a³(T+L+1),
    lambda=rho/(10^4 a² C),             m=h-u-B.

Take n0>=B sufficiently large in terms of the pattern. All
estimates below are uniform for the parameters in Section 1.
Let e be the least nonnegative integer with 10^e>=GU/d. Put

    V=10^(B+e),        alpha=GU/(10^e d),      c=floor(4.5((1+S)m+B)),
    D=d-c,             P=sum_(j<r, sigma_j=-1) R_(j+1),
    d'=A-9P-9(B+e)S/2+D.                                    (3)

In particular 0.1<=alpha<=1, e<=2n and V<=10^(3n), since
2d<U<=10^n and G<=10^n. Integrality follows from the parity of S.
A is a multiple of nine by (1) and sum_j sigma_j c_j=0.

We will use the following consequence of PartitionSigns. Suppose
F_0,...,F_r are continuous on [0.1,0.9]·10^m, all secant slopes
of F_j lie within rho of c_j alpha, and

    0<=F_j<10^(m+(10a+10)n).

There is an interior X=l+j0/J with integral l and 1<=j0<J, last
digit of j0 equal to one, such that every F_j(X) has distance
greater than 10^(-2L) from the integers and

    s(l)+s(j0)+sum_j sigma_j s(floor F_j(X))=c.               (4)

First choose an interval of length epsilon·10^m on which all
upper quotients above m places are fixed. Each argument has
slope at most a so there are at most a(a+2) cuts to avoid.
If v full integer places remain to be chosen, track

    signed score fixed so far + 4.5((1+S)v+B)-c.

The signed score uses X with sign + and each F_j with sign sigma_j.
At v=m the absolute value is below 200a² n by the size bound.
While v>=T, take the block size t<=T supplied by PartitionSigns.
Divide all arguments by 10^(v-t), changing the variable X by the
same factor. The slopes keep their bounds and the interval now
has length epsilon·10^t. Choose the subinterval of length epsilon
on which the next t digits have the desired signed deviation
from their mean, and restore the scale. The error changes with
either prescribed sign by an amount of absolute value between
one and 4.5aT. Choose toward zero, arbitrarily in a tie. There
are at least (m-T)/T>200a² n steps. The final error has absolute
value at most 4.5aT.

Once v<T, restrict the retained interval to length epsilon. On
an interior subinterval of length 10^(-2L) all arguments avoid
integers by more than 10^(-2L), and their floors are constant.
Indeed each slope is between 0.09 and a, so removing neighborhoods
of that radius from the ranges excludes at most two intervals per
argument, of total length at most 50·10^(-2L) per argument. The
remaining integer digits contribute a deviation of at most 4.5aT.
Thus the required s(j0) is within 9aT of 4.5B. Choose the first
3L fractional digits in an aligned decimal interval contained in
this last subinterval. Fix the final digit equal to one. The fixed
contribution is between 1 and 27L+1, so the remaining B-3L-1
places realize the required sum, proving (4).

## 3. Signed carry coordinates

Start a path x(i) at any 0<=x(0)<d'+9w with d'+x(0) nonzero
modulo three, using the rule x -> x+d'+s(x). Write

    Z(i)=x(i)-iA,          ell(i)=floor(Z(i)/H),     v(i)=Z(i) mod H.

For large n,

    GM/2<=A<(c_r+1/2)GM,       K<=3aCn,
    0<d'<d'+9w<(c_r+1)GM<10^w.

In fact the sum of all H_j below M is at most 2M/N_r, d<10^n,
and (3) changes A+d by O(K). Every point through index N_r is
available since a proposed first exit in that range would have

    x(i)<=(N_r+1)(c_r+1)GM<10^w

because M/N_r>=H and G<=10^n. For steps in this range put
delta(i)=Z(i+1)-Z(i). By (3), using s(x(i))<=9w and |S|<=a,

    |delta(i)-d|<=200aCn,       |delta(i)/d-1|<=rho/(10a).

For example |c|<=10a Cn+1, 9P<=9K and 9(B+e)|S|/2<=14an.
In particular d/2<=delta(i)<=2d<H/10. Thus ell increases by
zero or one per step.

At each integer time define gamma_0=ell and, for j=0,...,r-1,

    z_j=sigma_j c_j Gi+gamma_j,
    gamma_(j+1)=floor(z_j/N_(j+1)),
    w_j=z_j-gamma_(j+1) N_(j+1).

Here Gi denotes the product G·i throughout. These are Euclidean
quotients also for negative z_j. Let q_j=w_j for a positive sign
and q_j=N_(j+1)-1-w_j for a negative sign. At the top put
q_r=c_r Gi+gamma_r. Expanding (1) successively yields

    x(i)=q_r M+sum_(j<r) w_j H_j+v(i),
    s(x(i))=9P+sum_(j=0)^r sigma_j s(q_j)+s(v(i)).            (5)

In particular q_r=floor(x(i)/M)>=0. With kappa_j equal to one
for a negative sign and zero otherwise, for all j including r,

    q_j=c_j Gi+sigma_j gamma_j-kappa_j   modulo V.             (6)

This uses V dividing every N_j.

## 4. Making all congruences hold together

We construct a single time interval on this path. The aim is to
have all gamma_j constant and, for one residue z0 modulo V,

    sigma_j gamma_j-kappa_j = c_j z0+t_j   modulo V           (7)

for every j. Rationals in (7) use the modular convention of
PartitionDigits. This part of the proof is independent of which
permitted x(0) was chosen.

Every gamma_j is monotone in time, with step of absolute value
at most one. Indeed this holds for gamma_0. Given that bound
for gamma_j, z_j is monotone in the direction of sigma_j with
step of absolute value at most aG+1<N_(j+1). This proves the
induction, allowing the direction to change between levels.
For any two indices i and i+t one has

    |gamma_j(i+t)-gamma_j(i)|<=t/2+1.

For j=0 use 2d/H<1/2. For j>=1 use (aG+1)/N_j<1/2.
Consequently each z_j changes in absolute value by at least
t/2-1 over t steps, and at most (aG+1)t.

On 0<=i<=N_r the quotient gamma_r takes at most aG+3 values,
by the last upper bound for z_(r-1). Set Q=aG+3. Fix a
consecutive interval I_r of at least N_r/(4Q) indices where
gamma_r is constant. This determines z0 in (7) since c_r is
coprime to V. No freedom at the top is needed.

Descending from j=r-1 to j=1, suppose gamma_(j+1),...,gamma_r
are fixed on a consecutive interval I_(j+1) of at least
N_(j+1)/(4Q) indices. On it z_(j-1) has range longer than
(V+4) N_j because

    N_(j+1)/N_j>=10^(9n),         Q<=10^(2n),       V<=10^(3n).

There are thus more than V entire N_j-cells between its endpoints
in either direction. Choose one for which the quotient gamma_j
has the residue required by (7). The maximum step Q ensures
at least N_j/(4Q) consecutive samples in this cell, since
N_j/Q tends to infinity. Use them as I_j. All higher choices
remain valid.

On I_1 the length of the linearly interpolated Z image exceeds
(V+4)H, by the lower bound d/2 on the steps and N_1/H>=10^(10n).
Choose an integer ell so that [ell H,(ell+1)H] lies strictly
inside this image and (7) holds for gamma_0=ell. This completes
the nested choices. Only samples in the interior of this last
cell will be needed.

## 5. Transferring the inner trajectory

For X in [0.1,0.9]·10^m define a unique real time i(X) by linear
interpolation and

    Z(i(X))=ell H+JU X.

The variable part ranges from H/10 through 9H/10. The neighboring
integer times have the same ell by the bound 2d<H/10. All the
gamma_j are fixed there. Interpolate the q_j between these samples
and put F_j(X)=q_j(i(X))/V. The true equalities for q_j prior to
reducing in (6) show that each q_j has slope c_j G in time on
this interval. Thus the piecewise slopes of F_j in X are

    c_j G JU/(V delta(i))=c_j alpha d/delta(i),

within rho of c_j alpha. Every secant satisfies the same bound.
The functions are nonnegative and at most (N_r+1)(c_r+1)G/V,
which is less than 10^(m+(10a+10)n) since R_r<=h+(10r+1)n,
m>=h-2n, G<=10^n. Use the X from (4) and put

    v*=JU l+j0 U.

Take the last integer sample strictly before i(X) and all samples
with v in [v*,v*+U) during this crossing. They lie in the chosen
cell and the same time interval, by the H/10 margins, U<H/100
and 2d<U. There is at least one sample in that U-cell. All the
indicated times are within 1+2U/d of i(X). Thus each q_j/V
changes from F_j(X) by at most

    a G(1+2U/d)/V <= a(d/U+2)/J < 10^(-2L).

The quotients above V therefore remain fixed. At every indicated
integer sample the remainders modulo V are precisely those of
c_j(Gi+z0)+t_j by (6) and (7). Hence (2) of PartitionDigits gives

    sum_j sigma_j s(q_j)
      = sum_j sigma_j s(floor F_j(X)) + 9(B+e)S/2.             (8)

For v=v*+y in the chosen cell, s(v)=s(l)+s(j0)+s(y).
Substituting (8) into (5) and using (3) and (4) gives the exact
jump

    d'+s(x(i))=A+d+s(y).                                    (9)

At the preceding sample, v in [v*-U,v*), the jump is
A+d-1+s(y_prev) with y_prev measured from v*-U, since the
last digit of j0 is one. In particular the entrance y into the
chosen U-cell is below d+9u after subtracting A from that step
in the Z coordinate. Here d'+x(i) doubles modulo three along
the outer trajectory. Since A is divisible by nine, (9) shows
that d+y is nonzero modulo three. Until leaving the
cell the evolution of y is exactly y -> y+d+s(y) by (9).
The inner assertion therefore supplies each required jump.
A witness need only start inside the cell. This proves the
assertion of Section 1.

## 6. The 31 targets, the registered reduction and first indices

Let b=10^k, u=10^ceil(0.99k) and for each g=1,...,9 put

    d_g=gb-9(k+1)-55.

Write E_g for the eligible gb+t with 21<=t<=25 and, when g=1,
also b+13. By [LocalClock](LocalClock.md) the assertion (d_g,u,E_g)
holds for k>=100. Since u=o(b), d_g>=b/2 and 2d_g<10^u for
large k, all nine groups meet Section 1 for the same n in
[lambda b/4,lambda b/3]. Denote the resulting rows by d'_g.
The choice of e in (3) may differ between groups, but w and A
do not. Put

    Dmax=max_g d'_g,       v=w+ceil((Dmax-9)/9).

The size estimates give 9<d'_g, d'_g-9<=9(v-w) and
9+9v<=Dmax+9w+8<10^w for sufficiently large k.
The change-of-row lemma of [LiftedH2](LiftedH2.md) applies
simultaneously with parent row 9 and exponent v. Thus **one**
pair 1,v satisfies the conclusion of vick33's R1.H2 for the
entire set of 31 lifted values without using the premise about
a translate by nine. This is only a subfamily of R1.H2.

For an individual target m0 in A+E_g use row 1 and exponent
v_g=w+ceil((d'_g-1)/9) in the same embedding. At the first
actual crossing of 10^v_g the overshoot is below 9v_g and one
plus this offset is nonzero modulo three. Thus a jump m0 occurs
at a total below 2·10^v_g. As d'_g=A+d_g+O(K), we have
v_g<=m0/9+O(K) and K<=log10(2m0). The lower digit bound and
index comparison of Section 3 of LiftedH2 give the uniform
estimate for the first A065075 index n_(m0) of that target,

    log10 n_(m0)=m0/9+O(log m0).

## 7. What the extension adds and what it misses

The pattern (2) gives values **outside the entire conditional
two-clock lift of GrowingClockLift**, regardless of which of its
allowed inner assertions one uses. In fact take any integer
0<=s0<10^n and m0=G(3H_3-H_2-H_1-H_0)+s0. Thus

    2G·10^K<m0<10^(K+n+1),       4h<=K<=4h+63n,     h>=1000n.

We rule out even the larger set of representations

    m0=F(10^p-10^q)+z,        p>=2q,     q>=1,
    1<=F<=10^(q/100),        0<=z<=10^(q/100).               (10)

Indeed GrowingClockLift requires q>=1000 times its input scale
parameter n', F<=10^n' and the inner jump z is below 10^n'
since its input has 2d<10^u, u<=n' and n' sufficiently large.

If (10) holds, m0>=0.9·10^p, so p<=K+n+1 and
q<2.1h. Thus F,z<10^(h/10) and F·10^q<10^(2.2h).
Also F·10^p>=m0 gives p>K-h/10>log10 H_2 by R_3>=h+30n.
Reduce (10) modulo H_2. It gives

    F·10^q=G(H_1+H_0)+z-s0                                  (11)

as an integer equality, since both sides are positive and
less than H_2. Here H_2>=10^(3h) and G H_1<=10^(2h+12n).
The right side exceeds H_1, forcing q>h+n since F<10^(h/10).
Now both F·10^q and G H_1 are divisible by 10^(h+n+1), but

    0<G H_0+z-s0<10^(h+n+1).

This contradicts (11). It proves separation from that specific
two-clock theorem, without any assertion about all other ways
of attaining the same values.

There is a severe restriction even if the inner result is
improved. The set of outputs of the theorem, **over all these
patterns and all allowed local assertions**, has natural density
zero. Indeed for any nonempty input every inner jump is at most
d+9u<10^n, since 2d<10^u, u<=n and n is large. The output is
therefore below 10^(h/2) modulo 10^h, and is at least 10^h.
For bounded h only bounded outputs occur, since C>=10^5 a³
bounds r and all c_j as well as n and then (1) bounds all
exponents and G. The shifts do not change (1). For h>=h0,
the fraction of integers up to X obeying one of these restrictions
is at most

    4 sum_(h>=h0) 10^(-h/2)

by counting residues for each 10^h<=X. This tends to zero as
h0 increases. In particular removing the equality of two
coefficients in this way still leaves arbitrary tails and
general exact coverage open. This density bound concerns only
the output of this method.
