# An exact use of the shared actual entrance near a decimal power

## 1. The result

Let k>=100 and M=10^k. The sequence A065075 contains **every**
number in the following list:

* gM+t for 1<=g<=9 and 21<=t<=25, omitting the multiples of three,
* M+13.

This gives 31 prescribed values per exponent. The
argument is a computer-assisted proof. It uses the true trajectory
x_0=1, x_(i+1)=x_i+s(x_i), where s denotes decimal digit sum. Its
jumps are precisely the A065075 terms starting at index 2, by
vick33's R1 and [ExitCriterion](ExitCriterion.lean).

The point of the proof is how it handles **actual exposure**. At a
large set of caps, the one genuine exit e is available in a whole
progression of rows. Its phase and all of its digits can be unknown.
We subtract gM times the number of steps and choose a small adjustment
to the row after seeing e. Even if e is next to a long string of
nines, it suffices to analyze at most nine of its low digits. No
equidistribution, singleton exit, or independently chosen occurrence
at every row with a prescribed suffix is assumed.

This is an exact subcase of the original conjecture. It is not
R1.H2, a proof for arbitrary tails, or an assertion about the
exponents below 100 which are not covered by earlier work.

## 2. The actual common input

Use the sets S(d,w), T0(d,w) and R(d,w) of
[PhaseBudget](PhaseBudget.md) with cutoff C=100M. Write

    P=M/10,        w0=ceil(2P/9),       A=gM+P.

We need the following quantitative instance of the shifted-cut
argument. Section 3 proves it with an explicit threshold.

    R(D-1,w0) < 1310 M exp(-0.15 k)                            (1)

whenever

    gM-9(k+1)-54 <= D <= gM+54.                               (2)

Consider all integers B=1 modulo nine in

    [gM+M/4, gM+3M/4].

There are more than 11M/200 of them. At each, put l=(B-1)/9
and let e be the actual first-crossing offset at 2·10^l. It
belongs to S(1,l). The preceding block is usable since the
predecessor of its first crossing has at most l digits and its
jump is at most 9l<C. In particular e<B<(g+1)M and 2+e is a
unit modulo nine by the phase rule for true totals.

For each D in (2) with D=2 modulo nine, set d=D-1 and w=(B-d)/9.
Then w>=w0, d>=1 and B+9<C. The first bound follows from
B-d>=M/4-53>=2P+9. The last-child inclusion puts e in S(d,w).
If it is in T0(d,w), it occurs as a genuine first entrance at
prefix score D in a block of length 10^w. Otherwise, this cap costs at least one
unit of R(d,w)-R(d,w+1), because

    R(d,w+1) <= |T0(d,w)| <= |S(d,w)|=R(d,w).

One can also read these facts directly. The exit of the last child
is the exit of its parent. The exits of child zero are exits at the
same row with smaller exponent. They determine the rest of the
parent and are genuine starting points in child one.

For fixed D, different B give different w, so the number of failures
is at most R(d,w0)-1 by telescoping. There are at most k+14 choices
of D. The total number of caps with any failed transfer is less than

    1310(k+14) M exp(-0.15 k) < M/20.                         (3)

For the last inequality the factor is decreasing from k=100, where
exp(15)>3000000 by the finite exponential series through order 30.
Consequently **more than M/200 caps** supply a common genuine e for
all the rows D in (2) with D=2 modulo nine. We fix one such cap
and one such e. Different rows may use different actual prefixes.

## 3. A rank bound at every exponent k>=100

We use a repunit as the residue cut and an elementary digit tail. In the
notation above let

    d=D-1,       W=10^(2k+2)=100 M²,       c=floor(13k/2),
    d_*=A-c,     A=(10g+1)P.

For every D in (2) we have 0<d_*-d<=9(w0-2k-2). In fact d_*-d
is between P-6.5k-53 and P+2.5k+65, while 9w0>=2P and P>100k.
Thus within the parent of exponent w0 and row d one may fix a
subblock of length W with prefix sum d_* by choosing a positive
address of digit sum d_*-d in the w0-2k-2 available places.
Every incoming offset below C is before this subblock since C<W.
The parent jumps are at most d+9w0<2A<W. Every path therefore
enters the selected subblock, with relative offset below 2A.
Its exit determines the remaining parent trajectory.

Select one subblock path for each distinct subblock exit reached
and let R be their number. These paths have disjoint sets of jump
starts since meeting would force a common exit. Inside the
subblock the step from x is

    x' = x + A + Delta(x),          Delta(x)=s(x)-c,
    -7k <= Delta(x) <= 12k.

The upper bound uses 9(2k+2)-c<=12k. The total number N of
their steps satisfies

    N >= R (W-2A)/(A+12k) >= 0.99 R W/A.

For example 2A/W<0.001 and 12k/A<0.001 since 1<M<=A<10M.
We bound the same sum of Delta over these N starts in two ways.

For a uniform word on n decimal digits the probability that the
digit sum is below or above its mean 4.5n by at least a positive
H, in either specified direction, is at most

    exp(-H²/(16.5 n)).                                        (4)

Indeed a single centered digit X is symmetric with second moment
8.25. For j>=1 its 2j-th moment is at most 20.25^(j-1)·8.25,
at most (2j-1)!!·8.25^j since 20.25<=3·8.25. The exponential
power series therefore gives E exp(uX)<=exp(8.25 u²/2) for all
real u. Multiply for independent digits, use Markov's inequality
and minimize over u of the appropriate sign.

Write rho=exp(-0.15 k). Fewer than W rho positions have
Delta(x)<k/4, since (4) applies with n=2k+2 and H=2.25k,
and 2.25² k²/(33(k+1))>0.15k. At every start we have
Delta(x)>=-6.5k. Thus

    sum Delta(x) >= (k/4) N - 7k W rho.                        (5)

For the upper bound let r=ceil(2 log10 k)+1 and take the repunit
T=(10^r-1)/9. We have

    12k<T<P,         r+5<=0.11k.

The first pair follows from k²<=T<10^(2 log10 k+2)<P.
For the second use r+5<=2 log10 k+7, with the bound valid at
100 and increasing slack thereafter. For each integer 0<=a<T,

    a+s(a)-T <= r+5.                                          (6)

To see this, take the first digit where a differs from T, reading
from the most significant end in r places. That digit is zero.
If j digits follow it, s(a)<=r-1+8j and T-a>=(10^j-1)/9+1.
Now 8j-(10^j-1)/9<=7 for all j>=0, by direct comparison at
j=0,1,2 and decrease thereafter.

Put v(x)=(x-T) mod A, taking the least nonnegative residue. Write

    Delta(x) = v(x')-v(x)+A b(x),      b(x) in {-1,0,1}.

If b(x)=1 then x=uA+a with 0<=u<W/A, T-12k<=a<T and
a+Delta(x)>=T. As a<P and A=(10g+1)P, we obtain by (6)

    s((10g+1)u) >= c-r-5.

The integer (10g+1)u is below W/P=10^(k+3), so at most two
digits precede its bottom k+1 places. Those bottom digits have
sum exceeding or equal to their mean plus

    c-r-5-18-4.5(k+1) >= 2k-23.5-0.11k >= 1.65k.

By (4) with n=k+1 this excludes all but a fraction rho of the
bottom words since 1.65² k²/(16.5(k+1))>0.15k. Each word
determines u modulo 10^(k+1), since 10g+1 is coprime to ten.
Also W/A>=10^(k+1), so there are at most 2(W/A)rho choices
of u in total. Each allows at most 12k positive corrections
by disjointness of the starts. The v differences telescope
separately along each path. Therefore

    sum Delta(x) <= R A + 24k W rho.                           (7)

By (5), (7), the lower bound on N and A²/W<1, we obtain

    R (0.99/4 - 1/k) <= 31 A rho.

The parent rank is at most R, and 31/(0.99/4-1/100)<131.
This proves (1), since A<10M.

## 4. Elimination of the unknown entrance

Write the one genuine e chosen in Section 2 as

    e=hM+u,        0<=h<=g,        0<=u<M,
    p=2+e modulo nine.

For each integer b in [-54,54] with g+b=p modulo nine choose

    D=gM+b-s(e).

It meets (2) since e<10^(k+1), and D=2 modulo nine. At its
actual occurrence of e we use the local iteration

    y_0=e,       y_(i+1)=y_i+D+s(y_i).

Every jump below 10^w is a genuine A065075 term at that occurrence.
In particular we will only use i<4600000 with y_i<(g+1+4600000g)M
by the formula below. This is within the width, since w>=w0>k+10.

Let r be any of 4,...,9 and set H=10^r, a divisor of M.
Write u=Hq+v, 0<=v<H. Starting at z_0=v form the signed increments

    b_i=b+s(h+i g)-s(h)+s(z_i)-s(v),     z_(i+1)=z_i+b_i.        (8)

Stop before any step starting outside [0,H). At every tested start
one has

    y_i=(h+i g)M+Hq+z_i,          D+s(y_i)=gM+b_i.              (9)

This follows by induction from s(e)=s(h)+s(q)+s(v), since all
concatenations are valid while z_i is in range. The formula for
the next y follows by adding the indicated jump. No assumption on
the next z is needed if b_i is already the desired t.

In particular, if (8) succeeds with b_i=t then the target is
attained for **every** u in that residue class modulo H at the given
h and p, whenever that phase and the common input property hold.
The actual row D may depend on u through s(e). This cancellation
is why the unchecked digits of u between positions r and k-1
do not need to be specified. A prescribed initial digit sum
alone would not give the same assertion.

## 5. Finite check

For each g=1,...,9 use the eligible offsets t in [21,25], adding
13 at g=1. For every h=0,...,g and unit p modulo nine the following
covers **all** u. It tests only the recurrence (8), with integers of
at most nine digits for z and a signed increment at each step.
Start at each of the 10000 residues v modulo 10000.

    check(r,v,targets):
        H = 10^r
        for b in 0,1,-1,2,-2,...,54,-54 with g+b=p mod 9:
            z = v
            for i = 0,...,N(r)-1:
                if z is outside [0,H): break
                gap = b+s(h+i g)-s(h)+s(z)-s(v)
                delete gap from targets if present
                if no targets remain: return success
                z = z+gap
        if r=9: report each remaining failure
        else: check(r+1,v+jH,copy of remaining targets) for j=0,...,9

Here N(r) is 180 through r=6, then 80000, 480000 and 4600000.
The ten extensions partition exactly the old residue class. A new
test may take a different b because Section 2 supplies all the
candidate rows. A failure at a smaller depth or for a particular b
is not a nonoccurrence assertion. The tests at depth nine leave
no failure.

The C17 [scan](../verification/shared_clock.c) and its
[checked summary](../verification/shared_clock.csv) run the extra
offset 13 separately. The table gives the latest zero-based witness
indices for each t, with a dash for a multiple of three.

| g | 21 | 22 | 23 | 24 | 25 |
|---|---:|---:|---:|---:|---:|
| 1 | 568598 | 568569 | - | 579697 | 99957 |
| 2 | 49493 | - | 89739 | 248997 | - |
| 3 | - | 153329 | 193333 | - | 293332 |
| 4 | 84248 | 74842 | - | 92221 | 99473 |
| 5 | 171995 | - | 739198 | 177992 | - |
| 6 | - | 96661 | 83332 | - | 199999 |
| 7 | 65283 | 57113 | - | 114285 | 169699 |
| 8 | 66235 | - | 86870 | 124990 | - |
| 9 | - | 74433 | 75443 | - | 97540 |

For M+13 the latest index is 47567. These are bounds on the
number of local steps, not on the absolute sequence indices.

A second [scan](../verification/reverse_clock.c) uses the reflected
coordinate v'=H-1-v and z'=H-1-z. Its update is

    z' -> z'+s(z')-b-s(v')+s(h)-s(h+i g).

It stops if z' leaves the interval and tests for change -t. This
uses the complement identity in r places. It uses different orders
of b and time limits, and a separate count by weighting each solved
r-place class by 10^(9-r). For every offset in the list at each g
the weight is exactly 6(g+1)10^9, including all phases and high
digits. The checks and integer bounds are in
[VERIFICATION](../VERIFICATION.md).

## 6. Remaining exposure issue

The result gives actual hits from any phase and any initial offset
below (g+1)M because the passage to (8) makes the intervening digits
constant. It does not require finding one of the specially positioned
entrances of HiddenDigits. In (8), however, both the coefficient g
and the reachable high part h are bounded. For unrestricted m, using
a small power M instead would allow g and h to be arbitrarily large.
Their digit changes at h+i g and the new carries cannot be taken from
this finite table. No unrestricted implication is claimed.
