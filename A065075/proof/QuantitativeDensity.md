# A quantitative bound on possible exceptions in short intervals

## 1. Result

Let k be large, X=10^k and s the decimal digit sum. Let I be any aligned decimal interval of length 10^t contained in [10^(k-1),10^k), where

    (log10 k)^3 <= t <= k.

For some absolute eta>0, the number of integers in I not divisible by three and missing from A065075 is at most

    10^t exp(-t^eta).

For definiteness eta=1/24000 works for all sufficiently large k. The large threshold is not intended as a practical search bound. This estimate is uniform over the fixed high digits. By partitioning into aligned intervals, every interval in this decade of length H>=10^(2(log10 k)^3+4) has at most

    H exp(-c (log H)^eta)

such possible misses for an absolute c>0. Indeed take t=floor((log10 H)/2) and include the two incomplete end intervals at their full cost. Here and in asymptotic conclusions log without a base denotes the natural logarithm.

In particular the distinct-value count through Y is

    (2/3)Y + O(Y exp(-c' (log Y)^eta))

with an absolute c'>0. One can for example treat the part below sqrt(Y) trivially and apply the aligned estimate in each remaining decade with t about half its digit length, counting the cut intervals separately.

This note uses [FirstChild](FirstChild.md), [ScoreSwitches](ScoreSwitches.md) and [Density](Density.md). It makes the number of trials grow with t. The conclusion does not settle the universal question, since the bound permits individual misses.

## 2. Keeping the switch size logarithmic in the number of trials

Let J be a large positive integer. Use only trial indices

    n=u p,      1<=u<=6,    p prime,     sqrt J<p<=J/6.

They are at most J and none is divisible by ten. We will need at least c0 J/log J of them in every residue class modulo six, with absolute c0>0. Indeed each prime p in the indicated range gives a choice of u for each class, by invertibility modulo six. There are at least a constant times J/log J such primes. For an elementary verification take A=floor(J/12) and use

    4^A/(2A+1) <= binomial(2A,A) <= (2A)^(pi(2A)),

where pi counts primes. The exponent of any prime in the binomial coefficient is the sum over its powers of the differences floor(2A/q)-2 floor(A/q), each at most one. Thus its total prime-power contribution is at most 2A. The first bound uses the central maximum of the binomial coefficients. Taking logarithms and subtracting at most sqrt J small primes proves the estimate.

Fix one such n. We show that the switches of Sections 2 to 4 of ScoreSwitches can use

    h=ceil(log10 J),      D=4h,      r0=10h,       g=1100h

digit places, with D and r0 in the notation of that proof. Clearly D bounds each prime order, and 10^r0>100(J+1)^5. We only need to stabilize the part containing **one** selected label.

First, among the w_n active labels of n there are at least n/12 whose roots at depth r0 coincide with no other active root of equal imbalance delta_j, for j<=n. To check the count, if any such coincidence with a smaller slope exists use the common rational A/B of Section 3 there. The numerator test coprime to w_n leaves at least phi(w_n) labels: at primes not dividing B exactly one class is forbidden, while at primes dividing B none is forbidden. The allowed l give a complete residue system modulo w_n. Here phi counts units. The number w_n is p or 3p, with phi(w_n)>=w_n/2 and w_n>=n/5. If there are no coincidences all labels work.

Second, the number of pairs of coincident labels at depth r0 between n and any j<n is at most gcd(w_n,w_j). Write an active label of n as its first possible l plus d_n a, so a ranges over [0,w_n). Its root is a fixed residue minus a/w_n modulo 10^r0, and likewise for j. Comparing two coincident pairs shows the two differences in their indices, divided by w_n and w_j respectively, are equal: after clearing the denominators the numerator has magnitude less than 2J²<10^r0. Hence the first indices of all pairs occupy one class modulo w_n/gcd(w_n,w_j). Each first index allows at most one partner. The sum of these bounds over j<n is at most

    sum_(j<n, j>=1) gcd(w_n,j) <= n·tau(w_n) <= 4n,

where tau is the number of divisors. For the middle inequality sum the upper bound given by all divisors of w_n that divide j, counting a divisor d with weight d.

Consequently some label that passes the first test meets at most 48 other labels at r0. Its own part can shrink strictly at most 48 times as depth increases. Among 49 consecutive depth intervals of length 4D+5 starting at r0 with shared endpoints there is one on which that part remains unchanged. This is all Section 4 of ScoreSwitches uses: the other labels need only lie outside that part at its first depth. The last depth is at most 10h+49(16h+5)<=1039h. Thus the translation into one common quotient interval has ample room with g=1100h. This proves the claimed switch size.

## 3. Counting the types and remaining fair bits

Here m is uniform in I, and the common e is obtained from FirstChild with upper range X, using the prefix sums d=9,18,... . As in Density, the post-exit prefix sums are D'=d+1. We use every c with 0<=c<=100k, c=m-1 modulo nine, by setting D'=m-c. All lie in the permitted range. The arithmetic (1) of Density also makes sense at intermediate c without the residue condition. Since e<X+9X^4 and J<=k, all coordinates through step J stay below X^6 by the first-exit bound of that proof.

Choose

    J=floor(t^(1/12000)),         b=J+ceil(3 log10 k),      Q=10^b.

Thus b=O(t^(1/3)), b<t/2 for large k. The guard of Density, Section 3, fails on a fraction at most

    J(400J k+2+J)/Q = O(10^(-J)),

by counting the residues of e+j m modulo Q. In the remaining cases all its local formulas and phases hold with this b and J.

Use the reveal process in Section 5 of ScoreSwitches, with the trial indices of Section 2 above. We may choose each list of eight options by a deterministic rule depending only on n and the quantities

    E mod 10^g,       c_j=floor(omega+j theta),       1<=j<=J,

where 0<=omega,theta<1 are the fractional parts of e and m divided by the place value at the bottom of that block. This follows from (1) of ScoreSwitches. Reducing E modulo 10^g does not change the local digits or the equality of the outgoing quotients. The number of lists of c_j is polynomial in J. Indeed at most J(J+1)/2 lines omega+j theta=i, i=1,...,j, cut the unit square into at most (1+J(J+1)/2)^2 regions. Adding each new line makes at most one more piece than its number of intersections with older lines. Points on the lines give the floors from a small increase of omega, so require no additional types.

For large J, 10^g<=J^1200. There are thus at most J^1206 types of the eight ordered score vectors in each part. Partition the places from b through t-1 among trial indices as before. There are at least t/(4Jg) complete g-place blocks in each part. Their independent marks have probability 8/10^g. Thus the expected count in each part is at least t/J^1203. The probability of falling below half the mean for a sum of independent indicators of mean A is at most exp(-(1/2-1/exp(1))A), by applying Markov's inequality to the exponential of the negative sum. A most frequent type among the marks then has at least t/(2J^2409) occurrences except on this lower-tail event.

As in ScoreSwitches, group that type in fours and retain either of the two special configurations. Conditional on the previous reveal the success probability in each four is 2/8^4 independently. The same lower-tail estimate, now conditional, proves that all trial indices have at least

    T_n >= t/J^2500

independent fair bits each, except on a combined fraction at most exp(-J) for large J. Here a union bound costs at most 2J terms, and t>=J^12000. No lower bound in the original fixed-J statement is being assumed at growing J. The same conditional conclusion on the earlier scores holds: the n-th group changes H_n by nine per bit, with H_0,...,H_(n-1) fixed before that group.

## 4. An initial subdivision for the larger guard

Use the hit test H_n=F_n(c) and definitions (4) and (5) of Density. Fix a compatible trial, condition on everything revealed before it and put T=T_n. Its score H_n has the form A+9Z with Z binomial(T,1/2). Set mu=A+9T/2. As in Density take the integers beginning at ceil(mu) of total length R=floor(sqrt T). These are in [0,100k]. Set

    p=floor(log10 R),      q=ceil(100 log10(J+10)),     w=floor(p/2).

For large J we have p>=2q, J b=o(10^p), and J·10^w=o(10^p). Indeed 10^p is at least a constant times t^(1/2)/J^1250 and b=O(t^(1/3)). In particular b=o(sqrt T).

The initial inequality b<=14p of Density need not hold now. We give the required replacement, keeping the rest of its argument unchanged. On the first 10^p integers of the interval, each v_j for j<=n has variation at most j(10^p+9b), by (4) there. For 1<=j<=n it is within 9bj of a fixed affine function of slope -j. At j=0 it is constant. Each range has diameter less than 10^(14w) since p>=2q. Partition into children of length 10^w.

As in Section 4 of Density, for each j there can be just one relevant boundary at a multiple of 10^(14w). Children across which its quotient is not constant lie in or meet an interval of radius 9b about the affine crossing, with at most one child length added at each end. Thus discarding all bad children for all j loses at most J(18b+4·10^w)=o(10^p) integers. Among the remaining children, keep those in the more frequent of the at most two quotient classes of **v_n**. They retain at least (1/2-o(1))10^p integers. All the v_n in those children now have scores varying by at most 126w, even between different children. Delete the first 126w+1 places of each kept child at the end of the construction. The loss is o(10^p) since w tends to infinity, and this separates the F_n images across those children.

Within each kept child apply the ordinary subdivision of Density, Section 4, at depth w. The variation condition there holds for all its v_j. Even if w<2q one can take that child directly as a final parent, since w>=q. The combined later losses are at most 10^p/100 and multiplicity at a final parent at most 252q+1. Each kept child began with at least its length divided by nine less one in the prescribed class. Thus for large J at least 10^p/50 arguments of that class survive all deletions. This supplies at least

    R/(500(252q+1))

distinct possible values of F_n.

## 5. Completion

Every value just counted has the correct residue and lies within 2 sqrt T of mu since 9b=o(sqrt T). The binomial bound in Section 5 of Density therefore gives a conditional success probability of at least c1/q for an absolute c1>0. The guard and reveal depend only on information available before the trials, so no independence from a later conditioning event is required. There are at least c0 J/log J compatible trials for each eligible m residue. The overall proportion of eligible misses among all targets in I is at most

    O(10^(-J)) + exp(-J) + exp(-c2 J/(log J)^2)

for an absolute c2>0. This is at most exp(-t^(1/24000)) for sufficiently large t. Each success supplies a genuine term of the original sequence, as in Density. This proves the stated quantitative result.
