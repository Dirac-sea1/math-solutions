# Transferring a local assertion with a growing decimal exponent

## 1. Statement and application

A local assertion (d,u,S) means that for every integer start
0<=y<d+9u with d+y nonzero modulo three, the trajectory

    y -> y+d+s(y)

gives every element of S as a jump at some position below 10^u.
Here d and u are positive integers and s denotes decimal digit sum.

There are absolute positive integers B,C,n0 and an absolute real
epsilon>0 such that the following holds. Given a local assertion, put
U=10^u. Take integers

    2d<U,           max(u,n0)<=n<=epsilon d,          1<=G<=10^n,
    Cn<=h<=2Cn,     h+3n+B+4<=R<=h+4n+B+4,           K=h+R.

Write H=10^h, N=10^R, M=HN and A=G(M-H). Then

    (A-9R+d-floor(4.5(h-u)), 2K-1, A+S)                        (1)

is a local assertion. All its targets occur on the original A065075
trajectory by the [prefix entrance lemma](ExitCriterion.lean).
The resulting row and exponent can themselves be used as inputs
of a further transfer for large n.

In particular, put b=10^k. For every sufficiently large k there is a
single interval of n proportional to b, for instance

    epsilon b/4 <= n <= epsilon b/3,

on which **every** allowed h,R and G above gives the following
original sequence values:

    G(10^(h+R)-10^h) + s0,                                    (2)

for every s0 among the 31 values of [ClockCoverage](ClockCoverage.md)
at exponent k. Indeed [LocalClock](LocalClock.md) supplies local
assertions with u=10^ceil(0.99k)=o(b) and d>=b/2, d<=9b.
Thus 2d<U and the parameter conditions all hold for large k.
In (2) the high coefficient may have a number of decimal places
proportional to the whole inner target, not just its digit count.
Both that coefficient and the final summand are unbounded.

A matching subtraction G·10^h is still required.
This is a restriction on the shape of the target. It has not been
shown that an arbitrary eligible number can be represented in this
form with a suitable local assertion.

## 2. A digit adjustment with fixed margins

Use T and rho from [ClockSigns](ClockSigns.md), reducing rho if
needed so 0<rho<=0.01. Put

    B=100(T+100),       J=10^B,       C=1000(T+1),
    epsilon=rho/(1000 C),        m=h-u-B.

Take n0 large enough in terms of B,C. On the real interval
[0.1,0.9]·10^m let F and Q be continuous with all secant slopes
within rho of the same alpha in [0.1,1]. Suppose

    0<=F,Q<10^(m+6n+2B+6).

There is an interior X=L+j/J with L an integer, 1<=j<J, j not
divisible by ten, such that the distances of F(X),Q(X) to the
nearest integer both exceed 10^(-34) and

    s(L)+s(j)+s(floor F(X))-s(floor Q(X))=floor(4.5(h-u)).    (3)

Take
an interval of length 10^(-30)·10^m with the two clock quotients
above m places fixed. Each clock varies by less than 10^m over
the full domain. Their signed high score has absolute value at
most 9(6n+2B+6). If w full places remain, track

    signed score fixed so far + 4.5(w+B)-floor(4.5(h-u)).

It starts with absolute value less than 60n for large n. While
w>=T use the block size t<=T from ClockSigns. Rescaling X and
the two clocks by 10^(w-t) preserves the secant bounds, so the
next t digits have a joint signed score minus 4.5t of either
desired sign, of absolute value between one and 14T. Retain the
corresponding subinterval of relative length 10^(-30) at the
new scale. Choose the sign toward zero. At least (m-T)/T>60n
steps are possible, so the error is eventually at most 14T
and stays within this range.

As in the cited adjustment, once w<T one may take an interior
subinterval of length 10^(-34) on which X,F,Q avoid the integers
by more than 10^(-34). Indeed restrict first to length 10^(-30)
and use monotonicity and the lower slope bound 0.09. All remaining
integer digits are fixed there. The required s(j) is now within
28T of 4.5B. Fix the first 40 fractional digits in an aligned
interval contained in the last subinterval, and the last digit
equal to one. The remaining B-41 places attain every integer
needed for (3), since the fixed contribution is between 1 and
361 and B=100(T+100).

## 3. Common normalized clocks

Let D=d-floor(4.5(h-u)), d'=A-9R+D and start any eligible orbit
at 0<=x(0)<d'+9(2K-1), using step d'+s(x). Subtract i A from
position x(i) to obtain Z(i). While x(i)<10^(2K-1), its increment
delta(i) satisfies

    delta(i)=D-9R+s(x(i)),      |delta(i)-d|<=200 C n.

In fact K=2h+O(n+B), R<=h+4n+B+4, and the score is between
0 and 9(2K-1). Thus |delta/d-1|<=rho/5. In particular the
increments of Z lie between d/2 and 2d. Also d<10^u<=10^n,
so the initial x(0) and every jump are below GM since
d+18K<GH for large n. As (N+1)GM<M²/10 by G<=10^n and
H>=10^(Cn), every point through index N is available, even
when checking a proposed first exit. The new row is positive
and the entrance bound is less than the outer block length.

Write l(i)=floor(Z(i)/H), v(i)=Z(i)-l(i)H. Then l(0)<GN
and l increases by zero or one. For 1<=i<N put

    r=floor((Gi-l(i)-1)/N),       p=Gi-r-1,      q=Gi-l(i)-1-rN.

We have 0<=q<N, 0<=p<(G+2)N and -G<=r<G. The last lower
bound follows from l(i)<=GN-1+i and G>=1. The index r is
nondecreasing. From direct substitution and complementation,

    x(i)=pM+(N-1-q)H+v(i),        p-q=l(i)+r(N-1),
    d'+s(x(i))=A+D+s(p)-s(q)+s(v(i)).                          (4)

Choose the smallest integer e>=0 with 10^e>=GU/d, and put

    V=J·10^e,              alpha=GU/(10^e d).

Then 0.1<=alpha<=1 and e<=2n by U<=10^n, G<=10^n and d>=1.
In particular V<=10^(2n+B). The same power V controls both the
available alignment and the stability needed for copying a block.

There are at most 2G constant pieces for r, so one piece contains
at least N/(2G+2) consecutive indices. Interpolate Z and p linearly
on it. By N>=10^(h+3n+B+4), the length of its Z image is at least

    Nd/(8G+8) >= N/(16·10^n) > 10 V H.

Here the factor eight allows for the two ends of the interval.
Choose l such that [lH,(l+1)H] is strictly inside this image and
l+r(N-1)=V z with z an integer of either sign. For X in Section 2
define i(X) by

    Z(i(X))=lH+JU X.

The variable part ranges from H/10 through 9H/10. The neighboring
integer samples have the same l because 2d<H/10. Thus with

    F(X)=p(i(X))/V,            Q(X)=F(X)-z

both coordinates are nonnegative and below (G+2)N/V. This is less
than 10^(m+6n+2B+6) since R<=h+4n+B+4, G<=10^n and u<=n.
On each linear piece both slopes are alpha d/delta(i), within
rho of alpha by Section 3. The secant condition follows, so the
selection (3) applies.

## 4. Copying the inner block

At the chosen time i(X) the low coordinate attains

    v*=JU L+jU.

Consider the last integer sample strictly before this time and all
integer samples whose v is in [v*,v*+U) during this crossing. They
lie in the chosen piece with fixed r and fixed l, by the H/10
margins and the bound 2d<U. Each is within 1+2U/d of i(X).
Consequently p/V and q/V change by at most

    G(1+2U/d)/V <= (d/U+2)/J < 10^(-34).

The upper quotients therefore remain fixed by (3). As p-q=Vz,
the low portions of p and q modulo V are identical, hence

    s(p)-s(q) = s(floor F(X))-s(floor Q(X))

at all these samples. For v=v*+y with 0<=y<U the remaining
term in (4) is s(L)+s(j)+s(y). This gives d'+s(x)=A+d+s(y).
At the preceding sample, which is in the previous U-cell, the
corresponding value is A+d-1+s(y_prev), since the final digit
of j is positive.

It follows that the first y in the selected cell is below d+9u,
by subtracting A from that preceding jump and starting strictly
below v*. Such a y exists by the increment bound. Its phase
d+y is nonzero modulo three, since d'+x doubles modulo three,
A is a multiple of nine and digit sums preserve the residue.
As long as y<U the update after subtracting A is exactly
y -> y+d+s(y). Thus the inner assertion provides every jump in
(1) on the outer trajectory, as claimed. The terminal step of a
witness may leave its cell, which is harmless.

Finally, d' grows at least as fast as 10^K/2, and d'<G·10^K
for large n. Thus 2d'<10^(2K-1) and 2K-1 is eventually below
epsilon d'. This proves the asserted possibility of iteration.
The clock argument relies on the prescribed scale separation.
It does not permit independently chosen coefficients on the two
terms of A or unrestricted low summands.
