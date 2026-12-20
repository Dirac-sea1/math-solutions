# A common local certificate with exponent smaller than the target

## 1. Statement

Use k>=100, M=10^k, g=1,...,9, and let S_g consist of the
eligible gM+t in [gM+21,gM+25] together with M+13 when g=1.
Here eligible means not divisible by three. Choose a power of ten P
with

    M^0.99<=P<=M/10.                                         (1)

Let d,v be positive integers with

    d<=gM-9(k+1)-55,           gM+8P<=d+9v<=20M.              (2)

For every integer start 0<=z<d+9v with d+z nonzero modulo three,
the local trajectory

    x_0=z,            x_(i+1)=x_i+d+s(x_i)

realizes **all** values of S_g as jumps at some positions x_i<10^v,
where s is decimal digit sum. Each target may use a different i.
There is no condition on a prehistory of z. We apply the finite
calculation in [ClockCoverage](ClockCoverage.md) to one common
entrance found *within this very trajectory*.

In particular one can take P=10^ceil(0.99k), v=P and every

    gM-P<=d<=gM-9(k+1)-55.                                   (3)

Here v=o(M). The freedom to choose d over this interval and the small
exponent will be useful for longer clocks. The earlier argument on
the original orbit needed only one common entrance somewhere.

## 2. Ranks inside one fixed trajectory

Fix d,v,z as above. Regard [0,10^v) as one parent. At every exponent
w with 10^w>=C=100M, take all the aligned subblocks of length 10^w
contained in the parent. The row at the subblock of index n is

    D=d+s(n).

Before the parent exit, every jump is at most d+9v<=20M.
Thus each of these subblocks is entered at an offset below C,
including the one at index zero, and its exit offset is also below
C. The local rule there is y -> y+D+s(y). Let S(D,w) be the set of
these distinct exit offsets and R(D,w) its size. Rows not represented
have empty sets. Every parent subblock of exponent w+1 has children
of the ordered rows D,...,D+9 with all entries usable. It follows that

    S(D,w+1) is contained in S(D+9,w),
    R(D,w+1)<=|T0(D,w)|<=R(D,w),

where T0 denotes the child-zero exits of those parent subblocks. In
fact the last child supplies the first inclusion and the child-zero
exit determines the remaining children. No nonemptiness condition on
other rows is needed. Each member of T0(D,w) is an actual starting
offset in a subblock of row D+1 on this same path.

Use the caps

    gM+2.5P<=B<=gM+7.5P,            B=d modulo nine.            (4)

There are more than 0.55P of them. For l=(B-d)/9 we have
0<l<v and 10^l>=C. At the first crossing of 10^l let e be the
offset. It is in S(d,l) and e<B<(g+1)M. Modulo three, d+x_i
doubles at each step. Hence d+1+e is nonzero modulo three.

Consider rows

    gM-9(k+1)-54<=D<=gM+54,           D=d+1 modulo nine.

Let a=D-1>=d, w=(B-a)/9 and w0=ceil(2P/9). Then w0<=w<=l
because B-a>=2.5P-53>=2P+9. The last-child inclusion gives
e in S(a,w). Thus a failure of e to be in T0(a,w) costs one
unit in the drop R(a,w)-R(a,w+1). Summing as in ClockCoverage
over the different widths at fixed a and then over rows, the
number of caps with any failure is at most the sum of R(a,w0)
over at most k+14 rows. This time the sum can telescope down
to zero rather than one.

## 3. The starting rank with the smaller P

We claim

    R(a,w0)<1310 M exp(-0.15k).

Use Section 3 of ClockCoverage at the present P. To make the change
explicit write P=10^p, A=gM+P=(g·10^(k-p)+1)P and W=100M².
All of the following size conditions in that proof still hold:

    P>100k,        0<A-floor(13k/2)-a<=9(w0-2k-2),
    a+9w0<2A,      M<A<10M,       W/A>=10^(k+1).

These use (1), a between gM-9(k+1)-55 and gM+53, and
2P<=9w0<2P+9. The repunit cut T there is below P, since
T<100k²<10^ceil(0.99k). Hence one can use the same internal
subblock with row A-floor(13k/2), count disjoint paths and
apply (4)-(7) of that proof, with the following replacement
in the positive correction count.

Write J=g·10^(k-p)+1, coprime to ten since p<=k-1. At a positive
wrap with x=uA+b and 0<=b<T, s(uJ)>=floor(13k/2)-0.11k.
Now uJ<W/P=10^(2k+2-p). At most k+1-p<=0.01k+1 digits precede
its bottom k+1 positions. Thus the lower score exceeds or equals
its mean plus

    6.5k-1-0.11k-9(0.01k+1)-4.5(k+1)
        =1.8k-14.5 >= 1.65k.

As before each bottom word determines u modulo 10^(k+1).
This recovers the same tail bound, with all remaining estimates
unchanged. In particular the rank estimate is uniform in the
choice of the initial trajectory.

There are consequently fewer than 0.5P failed caps. Indeed

    1310(k+14)(M/P) exp(-0.15k)
       <=1310(k+14) exp((0.01 log 10-0.15) k)<0.5.

The right side is decreasing for k>=100, and at 100 one uses
exp(15)>3000000. Here log denotes the natural logarithm.

## 4. Realizing the exact jumps

At more than 0.05P of the caps in (4), all indicated rows of the
fixed trajectory therefore have e as a starting offset. Write
e=hM+u, with 0<=h<=g and 0<=u<M. Use p equal to d+1+e modulo
nine in Sections 4-5 of ClockCoverage. Every b chosen there gives

    D=gM+b-s(e)=d+1 modulo nine

and meets the stated row bounds. Its entire calculation is valid
since w0>k+10. The finite test gives all the indicated targets.
In the original parent the jump is d+s(x_i) by concatenation.
This proves the claim for every initial z.

## 5. Consequences on the registered reduction and first occurrences

For each g take v=P and d the largest multiple of nine at most
gM-9(k+1)-55. This lies in (3). Let h=d/9 and use exponent v in
place of the second witness in R1.H2. We have h>0,
1<(10^h-1)10^v and 9(h+v)<=10^v. Each reflected entrance t
in that statement is below 9(h+v) and is nonzero modulo three.
The present local assertion therefore proves the conclusion
required there for every member of S_g, without using occurrence
of its translate by nine. Alternatively, the single choice
h=1, v=ceil(10M/9) works for **all 31** by (2).

There is also an index estimate without a large starting prefix.
Take d=1, v=ceil((gM+8P)/9). At the first actual crossing of 10^v
the overshoot z is below 9v and 1+z is a unit modulo nine.
Thus the original sequence hits each member m of S_g at a total
less than 2·10^v. Conversely any positive total of score m
has at least ceil(m/9) digits. For the index n_m of the first
occurrence this gives

    log10 n_m = m/9 + O(M^0.99),

by using P=10^ceil(0.99k). Indeed the totals increase by at least
one and all earlier jumps before that occurrence are at most
9(v+1) since all totals then have at most v+1 digits.
The index convention adds two to the zero-based running-total
index. This statement about A230289 applies only to the listed
families. No arbitrary target is settled here.
