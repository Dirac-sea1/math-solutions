# A uniform double-logarithmic gap within every allowed residue

## 1. Claim

Let m have k>=100 decimal digits and let r be any residue modulo nine not divisible by three. Define

    l=ceil(log10(2k+1)).

There are actual A065075 terms in residue r in each of the two intervals

    [m-400l,m),         (m,m+400l].

The [Lean proof](UniformGaps.lean) also makes both outer endpoints strict.

In particular the gap estimate O(log log m) has **no exceptional m**. It is separate from the [relative density result](Density.md), which concerns exact values on average. This estimate still permits individual missing values.

## 2. One parameter for a common actual entrance

Use [FirstChild](FirstChild.md), Section 1, at X=10^(k+1) with d0=9. The size assumptions there hold: k0=6(k+1), the initial sum of ranks is at most X(X+1)/2+9X k0<X², and the interval [k0,X^4] has length greater than (2X+1)(X²+1). All prefix block widths are at least C=X^6.

There is one integer e<X+9X^4 for which we can use every D=1 modulo nine with

    |D-m|<=100k

as the prefix digit sum following this actual exit. Indeed d=D-1 is a positive multiple of nine at most X. For each D use

    y_0(D)=e,      y_(j+1)(D)=y_j(D)+D+s(y_j(D)),

where s is decimal digit sum. All jumps through index 2k are actual A065075 terms. In fact at a proposed first exit from [0,C) these coordinates are still less than

    X+9X^4+(2k+1)(X+63k) < C,

since s(y)<=54(k+1)<=63k before exit. The starting phase is 1+e modulo nine and is nonzero modulo three. The successive phases double modulo nine. Hence choose a **single** n in [k,k+5] giving residue r for every permitted D.

For 0<=j<=n put

    A_j=e+j m,     T=500k²,      b=3l+4,     Q=10^b.

For every permitted D,

    |y_j(D)-A_j|<=j(100k+63k)<T.

The interval [A_j-T,A_j+T] for j>=1 is positive and contains at most one multiple of Q, since Q>=10^4(2k+1)^3. In fact

    4n T < Q.                                                  (1)

## 3. The possible carries

For 1<=j<=n call j a boundary index if its interval contains a multiple L_j Q. Then L_j is positive. Put delta_j=v10(L_j), the number of trailing decimal zeros. At nonboundary indices put delta_j=0. Below a boundary the digit sum above b places is s(L_j-1). At or above it the corresponding digit sum is s(L_j). The difference of the former and latter is 9 delta_j-1. At a nonboundary index the high digit sum is fixed. Therefore for any two permitted D the variation of s(y_j(D)) is at most

    9b+1+9 delta_j,         delta_j<=7k.                        (2)

For the last bound use L_j Q<=X+9X^4+2k X+T<C.

Suppose n is a boundary index. We claim that **at most one** earlier j>=1 has delta_j>=delta_n+4l. Otherwise take two such indices i<j<n. They must both be boundary indices. Since A_j lies on an affine line, (1) gives

    (j-i)L_n=(j-n)L_i+(n-i)L_j.

Indeed after multiplication by Q the difference has absolute value at most 4nT, and is divisible by Q. The right side of the identity is divisible by 10^(delta_n+4l). Choose a prime p in {2,5} for which the p-adic valuation of L_n is exactly delta_n. Then p^(4l) divides j-i. This is impossible because 0<j-i<=2k<10^l<2^(4l). The argument needs this prime choice, since decimal trailing-zero counts are not additive on products. Consequently

    sum_(1<=j<n) delta_j <= n(delta_n+4l)+7k.                   (3)

This estimate allows a single much longer earlier carry. Taking n at least k makes its effect on the average bounded.

## 4. Selecting D on the correct side of the boundary

Let M=m+200l or m-200l as desired. In the absence of a boundary at n, write a for the fixed high digit sum there and choose D=M-a rounded **up** to the next integer congruent to 1 modulo nine, including D=M-a when it already qualifies. Then

    0 <= D+s(y_n(D))-M <= 8+9b.

When a boundary is present, put

    a_minus=s(L_n-1),     a_plus=s(L_n).

Take D_minus and D_plus to be the same upward roundings, now applied to

    M-a_minus-100l,         M-a_plus+100l

respectively. All choices in this section are permitted because the high scores are at most 63k and 300l+8<=37k for k>=100. The latter follows for example from l<=k/10 in this range, by the growth of powers of ten. We have

    D_plus-D_minus >= 9 delta_n -1 +200l-8.

In particular

    y_n(D_plus)-y_n(D_minus)
      >= n(D_plus-D_minus) - n(9b+1) - 9 sum_(1<=j<n) delta_j
      >= n(200l-10-9b-36l)-63k > 0,

using (2), (3), n>=k and b=3l+4. Here the contribution at j=0 is the same on both paths.

Thus either y_n(D_minus)<L_n Q or y_n(D_plus)>=L_n Q. In the former case use D_minus and in the latter D_plus. The assumed high sum in its definition is correct. In all cases we have an actual jump J_n satisfying

    |J_n-M|<=100l+8+9b < 200l.

This puts it on the requested side of m within 400l, in residue r by the common choice of n. The proof uses different actual occurrences for different choices of D. It does not assume any freedom to change D after entering a fixed block.
