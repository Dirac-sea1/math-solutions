# Almost every eligible value occurs in A065075

## 1. Result and mathematical scope

Let A(X) count the distinct positive integers at most X that occur in A065075. The claim of this note is

    A(X) = (2/3) X + o(X)                         as X tends to infinity.

Equivalently the number of positive integers up to X, nonzero modulo three and missing from the sequence, is o(X). This leaves open even the existence of a single exception. In particular the full conjecture and the unbounded R1.H2 are not established.

Write s for decimal digit sum. We use the running-total interpretation and unit phase of vick33's R1, [ReachableRanks](ReachableRanks.md) for common actual exit offsets, and the digit calculation of [ScoreSwitches](ScoreSwitches.md). The proof fixes the number J of available steps **before** taking X large. The final bound can then be made arbitrarily small by increasing J. No uniform lower estimate in J on the number of available digit blocks is needed.

## 2. Reusing a common actual offset

Fix a positive integer J, which may be taken arbitrarily large. Let X be a sufficiently large integer with k decimal digits. Use the partition in Sections 3 to 5 of ReachableRanks, with cutoff C=X^6. In every successful interval [a,z] of prefix sums, use the progression d=0 modulo nine, omitting intervals that lack such a d. We have a common nonnegative integer e<C, possibly different for each interval. For every such d the original orbit first enters a block of prefix sum

    D=d+1

at offset e, as the exit of child 1 into child 2 in Section 4 of that proof. The block width is 10^(k_d)>=C. In fact e<d+9k_d<=X+9X^4. Thus the local iteration

    y_0=e,     y_(j+1)=y_j+D+s(y_j)                             (1)

provides actual jumps D+s(y_j) through j=J. Indeed the starting bound plus (J+1)(X+1+54k) is below C for large X. Since s(y)<=54k for y<C, this applies also at a first proposed crossing. The jumps begin in phase D+e=1+e modulo nine, a unit, and double modulo nine by concatenation and (1).

Consider target integers m in the corresponding interval

    [a+100k+2,z].

The total loss over the partition, counting the singletons and unused short pieces too, is O(k²). Cover these intervals from inside by complete aligned decimal intervals of length 10^t for t=floor(k/2). We lose only O(k 10^t)=o(X) additional integers at the ends. Work with m uniform in any one such complete interval, keeping e and the prefix progression fixed. All estimates of proportions below are uniform over these choices for fixed J.

For each such m we may use every integer c satisfying

    0<=c<=100k,           c=m-1 (mod 9),                        (2)

by setting D=m-c, d=D-1 in [a,z]. A hit at time j in (1) requires s(y_j)=c. If m is nonzero modulo three, compatible times are exactly the single class modulo six given by

    2^j (1+e) = m (mod 9).                                     (3)

Several different choices of c can use different occurrences on the original orbit. Only existence is needed.

## 3. The lower and upper parts of the local coordinates

Choose

    b=ceil(3 log10 k),   Q=10^b,
    r_j=(e+j m) mod Q,   H_j=s(floor((e+j m)/Q)),     0<=j<=J.

Discard m if r_j lies within 200J k of either end 0 or Q for some 1<=j<=J. This has probability o_J(1): m modulo Q is uniform, so r_j is uniform on one class modulo gcd(j,Q)<=J. There is no guard needed at j=0.

For each c in (2) let v_j(c)=y_j mod Q. Expanding (1) gives

    y_j = e+j m -j c + sum_(h<j) s(y_h).

The perturbation from e+j m has magnitude at most 100J k, by (2) and the previous digit bound. Thus there is no carry or borrow across Q, and we obtain the exact formulas

    v_0(c)=r_0,        s(y_j)=H_j+s(v_j(c)),
    v_j(c)=r_j-j c+sum_(h<j) (H_h+s(v_h(c)))     for 1<=j<=J. (4)

In fact (4) is valid on the entire integer interval 0<=c<=100k, if we run the same arithmetic recurrence with D=m-c. The proof of the size bounds did not require the phase or an actual prefix, since m>=a+100k+2. The interpretation as actual jumps is only used in (2).

At a time n satisfying (3), the hit test becomes

    H_n = F_n(c),       F_n(c)=c-s(v_n(c)).                     (5)

The function F_n uses only the residues r_j and scores H_j for j<n, along with r_n. For every c in (2), F_n(c) is congruent to H_n modulo nine: this follows from (3), the phase of D+s(y_n), and (4).

## 4. An elementary image-size estimate

The following bound will be used **conditionally**, with no randomness in the data of (4). Define

    q=ceil(100 log10(J+10)).

Let I be an interval of consecutive integers in [0,100k] of length R, with R between two positive constant multiples of sqrt(k). The constants may depend on J. For large k and any n<=J, the values of F_n on the members of I in any one class modulo nine include at least

    R / (120(252q+1))                                         (6)

distinct integers.

Here is a proof. Take a subinterval of length 10^p where p=floor(log10 R). Then b<=14p and p>=2q for large k. Initially all quotients floor(v_j/10^(14p)) for 0<=j<=n are constant, since v_j<Q. Repeatedly split such parent intervals of length 10^p with these constant quotients, while p>=2q, into consecutive children of length 10^w, w=floor(p/2).

On a parent the variation of each s(v_j(c)) is at most 126p. By (4), for each 1<=j<=n there is a constant A_j such that

    |v_j(c)-(A_j-j c)| <= 126p j.

For example take the preceding digit sums at the first point of the parent. The whole range of v_j has diameter at most j(10^p+126p)<10^(14w), using p>=2q. There is at most one boundary at a multiple of 10^(14w) across which its quotient can change. If a child has two different quotients, it must meet the real interval of radius 126p around (A_j-boundary)/j, or have points on both sides of this interval. At most four children are involved since 252p<10^w. Discard such children for all j. The case j=0 is constant.

Also mark the first 126p+1 integers of **every** child for removal. Two unmarked integers in different children in this parent differ by more than 126p, so their F_n values cannot agree. Recurse using the full lengths of the remaining children and omit all marked integers at the end. At this level, discarded and marked integers together take a fraction at most

    4J 10^(w-p) + (126p+1) 10^(-w)

of the total starting length. Summing even over all integers p>=2q gives less than 1/100. For instance group p=2w,2w+1 and bound the sum by

    sum_(w>=q) (8J+504w+254) 10^(-w) < 1/100.

At a final parent, q<=p<2q, equality of F_n at two arguments requires their distance to be at most 252q. Values in distinct surviving final parents cannot agree by their first split. At least 10^p_initial/12 integers in the prescribed class survive, since that class began with at least 10^p_initial/9-1. Dividing by 252q+1 and using 10^p_initial>R/10 gives (6).

## 5. Repeated conditional trials

Apply [ScoreSwitches](ScoreSwitches.md) with this t,b,J and e to the uniform choice of m. Its reveal fixes the residues r_j, the guard and m modulo nine. The fraction lost to bad reveals or bad guards is o_J(1). If m is divisible by three it contributes nothing to the count of eligible misses. Otherwise (3) is determined.

For each 1<=n<=J with 10 not dividing n there are T_n>=gamma_J(t-b) independent fair bits left in the group for n. Reveal the groups in increasing order, including groups not satisfying (3). At any compatible n, condition on the original reveal and every earlier group. The previous scores H_j, j<n, are now fixed. Equations (4) and (5) therefore give a known function F_n. Meanwhile

    H_n = A + 9 Z,           Z binomial(T_n,1/2)

for a fixed nonnegative integer A. All the bits of later groups leave H_n and F_n unchanged. In particular success or failure of each earlier trial is already determined when making this conditional estimate.

Put T=T_n and mu=A+9T/2. We have A>=0 and A+9T<=63k, since all choices are possible and e+Jm<10^(7k). Take the integer interval

    I=[ceil(mu), ceil(mu)+floor(sqrt T)-1].

It lies within [0,100k] for large k and has length comparable to sqrt(k) for fixed J. On it all F_n values differ from mu by at most 2 sqrt T for large k, since s(v_n)<=9b=o_J(sqrt T). On the class in (2) these values have the required residue modulo nine. Thus each of the distinct values counted in (6) has probability at least c0/sqrt T of being H_n, for some absolute c0>0.

For clarity, this last binomial bound follows from variance T/4 and Chebyshev's inequality: at least 3/4 of the mass lies within sqrt T of T/2. The largest atom, at a central integer, has mass at least 1/(5 sqrt T) for large T. All atoms within sqrt T of the center are comparable to it by an absolute factor, since consecutive outward ratios there are at least 1-6/sqrt T and at most sqrt T+1 ratios are used. The values needed here correspond to |Z-T/2|<=2 sqrt T/9.

It follows that every such trial, whatever the surviving history, has conditional probability at least c1/q of hitting m for some absolute c1>0. Each success is an actual occurrence by Sections 2 and 3. The candidate c that gives the equality need not be fixed before this group is revealed. This does not change a previous trial, which tested existence over its entire set of candidates.

Among 1,...,J each class modulo six contains at least J/10 eligible trial indices for large J, since removing multiples of ten removes at most one index per thirty integers in an even class and none in an odd class. Successive conditioning gives the upper bound

    o_J(1) + (1-c1/q)^floor(J/10)

on the fraction of all m in the aligned interval that are eligible and missing. In the first term J is fixed and k tends to infinity. The second term tends to zero as J tends to infinity because q=O(log J). The estimate is uniform in e and the interval. Summing it over the disjoint aligned intervals of Section 2, taking a limsup as X tends to infinity and then taking J arbitrarily large gives o(X) eligible misses.

Finally no multiple of three occurs, by doubling of the running totals modulo three and the initial term 1. This proves the stated density. This measure of the exceptional set does not force it to be empty.
