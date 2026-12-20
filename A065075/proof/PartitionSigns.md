# Two signs in the presence of balanced slopes

Fix integers c_0,...,c_r>=1 coprime to ten, and signs sigma_j
in {1,-1}, with sum_j sigma_j c_j=0. This lemma extends
[ClockSigns](ClockSigns.md) for the high digits in
[PartitionLift](PartitionLift.md). Put

    a=r+2+max_j c_j,         L=100a,      epsilon=10^(-L),
    d_t(x)=s(floor(x) mod 10^t),      D_t(x)=d_t(x)-4.5t,

with least nonnegative remainder even for negative x.

## 1. Statement

There are an integer T>=1 and a real rho in (0,0.01] depending
only on the fixed pattern. For each alpha in [0.1,1] there is
t in [1,T] such that on any interval I of length epsilon·10^t
the following holds. Let F_j be continuous with all secant slopes
within rho of c_j alpha. There is a closed subinterval of length
epsilon in the interior of I where X and every F_j(X) have fixed
integer parts and

    D_t(X)+sum_j sigma_j D_t(F_j(X)) >= 1.                   (1)

There is also such a subinterval with the expression <= -1.

As in ClockSigns it suffices for each fixed alpha to treat the
affine case at some t, with the additional margin that all the
arguments stay farther than eta=10^(-L/2) from any integer on
both subintervals. Indeed a sufficiently small perturbation of
alpha and of the allowed secants then changes the functions by
less than eta after matching the affine functions at the left
endpoint. Take both perturbations less than eta·10^(-t)/(10a).
Continuous extension to the endpoints is allowed by the slope
bound. Use a finite subcover of [0.1,1], the maximum of the t
and the minimum of the tolerances.

## 2. Rational alpha

Write alpha=p/q in lowest positive terms. Fix h such that
q·10^(-h)<epsilon/10. For all sufficiently large t let n=t-h
and fit X=x0+qv+f, with x0 an integer, v=0,...,10^n-1 and
0<=f<=1, in the interior of I. The fractions of the arguments
modulo one do not depend on v. Each slope in f is between 0.1
and a. Removing integer neighborhoods of radius 2 eta for every
argument costs at most 40a(a+3) eta in length, and removes at
most a(a+3) intervals. A closed f-interval of length epsilon
with the required margin remains. There the floors are affine
in v with integer slopes and weights

    u=(q,c_0 p,...,c_r p),        tau=(1,sigma_0,...,sigma_r).

Add multiples of 10^t to the offsets to make them nonnegative
without changing the digit tests.

We give the change needed in [AffineDigits](AffineDigits.md).
For any nonnegative offsets A_i, write

    u_i=d_i w_i,   d_i=2^(a_i) 5^(b_i),   gcd(w_i,10)=1,
    D=max_i max(a_i,b_i),      P=sum_i w_i.

When replacing v by v+1 without an outgoing carry from a block,
the signed score difference is

    q-9 E(v),    E(v)=sum_i tau_i sum_(j=1)^(u_i) v10(A_i+u_i v+j),

where v10 counts trailing decimal zeros. If d_i does not divide
A_i+j, the valuation is unchanged by changing v by a multiple of
10^(D+1). Otherwise put B_ij(v)=(A_i+j)/d_i+w_i v. There are
w_i such labels of type i, each with one root class modulo 10^l
at every depth l. The partitions of the P labels by root classes
refine with l. Among P adjacent intervals of length D+3 starting
at l=1 there is [l,l+D+3] with no refinement, since there can
be at most P-1 strict refinements.

Write w(c) for the part of c coprime to ten. The total signed
number of labels is w(q)+w(p) sum_j sigma_j c_j=w(q)>0.
Some class has nonzero signed count. Choose a common root v0
of its labels modulo 10^(l+D+3), and compare

    v1=v0+10^(l+D),          v2=v0+10^(l+D+1).

For a label of the class the orders at both 2 and 5 of B_ij
increase from l+D to l+D+1. Multiplication by d_i adds the
same min(a_i,b_i) to both decimal valuations. Any other retained
label has one order below l at v0, hence after multiplying by
d_i the decimal valuation is below l+D and unchanged by either
shift. The excluded labels give no change either. The E values
differ by the signed count of the class. This calculation remains
valid after any common nonnegative translation by a multiple of
10^(l+D+3).

Thus for some fixed m depending only on u there are two inputs
among v1,v1+1,v2,v2+1 after such a translation with different
signed scores on m places but identical outgoing quotients in
all arguments. Indeed the 10^m consecutive inputs split into
at most 1+sum_i u_i pieces with fixed outgoing quotients. Use
a longest piece, choosing m so that its length exceeds ten times
the largest possible 10^(l+D+3), with v0 taken as a least
nonnegative residue. At least one unit difference is nonzero.

Let v be uniform on n decimal places. At successive full m-place
groups from the low end, given the incoming carries choose one
such pair deterministically. Mark the group if its input is one of
the pair, revealing only the mark in that case and the whole input
otherwise. Reveal the remaining short group in full. The two marked
choices give identical outgoing carries, so all future choices of
pairs are determined by the revealed history. Conditional on it
marked choices are independent and fair. Their number is at least
c n with probability tending to one for some c>0, since each group
has the same conditional marking probability 2/10^m.

The signed score on n bottom places has mean
4.5 n sum_i tau_i+O(1) and variance O(n) uniformly in all offsets.
Each affine residue is uniform on a coset modulo d_i for n>=D,
with all digits above the bottom D independent uniform in that
residue. The variance bound for the sum follows by Cauchy-Schwarz.
It applies also to the variance of the conditional mean. Choose a
history with at least c n marks and conditional mean within c n/4
of 4.5 n sum_i tau_i. Choosing the larger, respectively smaller,
score at every mark displaces that mean by at least c n/2 in either
direction. The top h digits and the change of center cost only
O_a(h). For large t these choices give both signs with the required
margin.

## 3. Irrational alpha

For uniform continuous X in I all arguments W=X,F_j(X) are uniform
on intervals of length between 0.1 epsilon·10^t and a epsilon·10^t.
The estimates in Section 3 of ClockSigns yield

    E D_t(W)=O_a(1),       E D_t(W)^4<=10^5 t²,
    Var(D_t(X))>=7t

for sufficiently large t. In the fourth moment and variance arguments
discard the top L+6 places, so each retained word has probability
at most twice its uniform probability and whole periods occupy more
than 0.999 of the X interval. Each mixed covariance with X is o(t),
uniformly in the offsets, by Section 3.2 there. The slopes c_j alpha
are irrational. The bound for widely separated digit indices uses
constants depending on a, and on each fixed diagonal the rotation
has slope c_j alpha·10^l for some integer l.

Let V denote the left side of (1). The variance of all terms
other than D_t(X) in combination is nonnegative. Thus
Var(V)>=6t for large t, E V=O_a(1), E V^4<=10^5 a^4 t². Hölder
gives

    E |V| >= (E V²)^(3/2)/(E V^4)^(1/2) >= 0.04 sqrt(t)/a².

Each sign has mean contribution at least 0.01 sqrt(t)/a² even
after dropping contributions below one, for large t. Hence each
sign has probability at least 10^(-10)/a^6 of contributing at
least one by Cauchy-Schwarz and the fourth moment bound.

The probability of a distance at most 2 eta from any integer in
any argument is at most 8a eta for large t by their interval laws.
The epsilon neighborhoods of the two ends of I also have vanishing
probability. The lower bounds above exceed these losses. Intervals
of length epsilon centered at the retained points stay inside I
with the required margins by a epsilon<eta. This proves the affine
assertion and the lemma.
