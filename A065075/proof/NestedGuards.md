# Relative density on intervals just longer than the digit count

## 1. Statement

Write k for the number of decimal digits of a target, and let I be any aligned decimal interval of length 10^t in [10^(k-1),10^k). Put

    w=t-ceil(log10 k).

For all sufficiently large w the proportion of all integers in I which are nonzero modulo three and missing from A065075 is at most

    exp(-c w^(1/24000))

with some absolute c>0. There is no further lower bound on t in terms of k.

In particular take any sequence of intervals of H consecutive integers inside k-digit decades, with H/k tending to infinity. The fraction of eligible integers attained tends to one uniformly in the location. To see this, take t=floor(log10(sqrt(Hk))) and cover by aligned intervals of length 10^t, paying at most 2·10^t for the two ends. Then w tends to infinity and the end cost is O(sqrt(k/H)) times H. The eligible fraction of the whole interval tends to 2/3.

This improves the short-interval range in [QuantitativeDensity](QuantitativeDensity.md). It uses its switch estimates and the exact hit formulas of [Density](Density.md) with [FirstChild](FirstChild.md). In the new range the unprogrammed lower part of the trial may have many more digits than the total number of available independent choices. We successively localize a smaller range of candidate prefix sums. No conclusion that an individual m is attained follows from the proportion estimate.

## 2. Initial guard with some digits left free

For m uniform in I set

    b=ceil(log10 k)+floor(w/2),    f=t-b,    Q=10^b,
    p=floor(b/2),                 J=floor(f^(1/12000)).

Thus f=ceil(w/2), b>=f-1, and b<=k/2+O(log k). Use the fixed common exit e<X+9X^4 with X=10^k as in QuantitativeDensity. For every integer c in [0,100k] use the arithmetic iteration

    y_0=e,       y_(j+1)=y_j+(m-c)+s(y_j).

The size bounds through J hold for all these c, and at c=m-1 modulo nine these are actual local jumps. Define r_j=(e+j m) mod Q and H_j=s(floor((e+j m)/Q)).

Reveal all digits below position b **except** the lowest p. Remove any such cell of 10^p inputs if the guard

    200Jk < r_j < Q-200Jk,        1<=j<=J,

would fail anywhere in the cell. This depends only on the positions below b. The discarded fraction is O(J²(k+10^p)/Q) since at each slope the distance to a boundary changes by at most J·10^p within a cell, and the residue is uniform on a class modulo gcd(j,Q). This is O(J² 10^(-w/4)). In each remaining cell the full quotients floor((e+j m)/Q) are independent of those p digits once the higher digits are specified. Indeed as the low input traverses a cell, crossing the boundary would bring an integer input within J of it. The same holds for all carries at positions above b.

Now do the high-digit reveal of Sections 2 and 3 of QuantitativeDensity on the f places above b that are free in I. No step of that reveal uses the still unknown bottom p digits. Exactly the same size bounds hold with f as the number of free places in the definition of J. Outside an additional fraction at most exp(-J), each selected group n=u·p0 with 1<=u<=6 and p0 a prime in (sqrt J,J/6], has

    T_n>=f/J^2500

independent fair bits, with T_n<=f. The remaining p low digits and all the groups of fair bits are independent conditional on the retained history. The groups do not change the residue of m modulo nine, though the p low digits may do so.

As before,

    v_j(c)=y_j mod Q=r_j-j c+sum_(i<j) [H_i+s(v_i(c))].          (1)

This is an integer equality on the whole candidate range. For n satisfying the compatible phase condition 2^n(1+e)=m modulo nine, the test for hitting m is

    H_n=F_n(c),        F_n(c)=c-s(v_n(c)),       c=m-1 mod 9.   (2)

The two sides are automatically congruent modulo nine for these choices.

## 3. A guard for one conditional trial

Fix any one selected n, and condition on the preceding high-digit groups. Do this for the probability estimate **without** conditioning on preceding trial failures. Leave the lowest p digits random for the moment. Now all earlier H_i are fixed and

    H_n=A+9Z,       Z binomial(T,1/2),       T=T_n.

Let mu=A+9T/2 and R=floor(sqrt T). We have 0<=mu<=63k. Write

    U=J+ceil(10 log10(f+2)).

Thus U=O(J), R is at least a constant times f^(19/48), and R<=sqrt f<=10^(U/10).

We bound the probability, over the remaining low digits, that a short interval of candidates cannot be localized. Maintain integers B,P, with P=floor(B/2), starting at B=b and P=p. At a stage, condition on all low places except the bottom P. Require fixed upper quotients floor(v_j(c)/10^B), 0<=j<=n, throughout the current cell and candidate interval. Denote the digit sums of these quotients by g_j. The candidate interval is

    ceil(mu)+g_n <= c < ceil(mu)+g_n + 9B + R.                 (3)

Initially all g_j are zero, so the condition holds. All these intervals are in [0,100k] for large w since g_n<=9(b-B), b<=k/2+O(log k) and R<=sqrt k.

As long as B>10U, take

    B'=U+ceil(4 log10 B),          P'=floor(B'/2).

For large w we have B'<=P. Let x range over the remaining P-digit inputs. The r_j in (1) are affine with slope j in x because the initial guard cell is unchanged. Let L=ceil(mu)+g_n be the left endpoint of (3). For 1<=j<=n approximate (1) by replacing c by L and every s(v_i(c)) by g_i. This gives one exact affine function of x with slope j. The error is bounded simultaneously throughout (3) by

    E=J(18B+R).

Refine to cells of 10^(P') inputs. Discard a cell if some such affine function comes within E of a multiple of 10^(B') on that cell. The fraction discarded conditionally is at most

    O(J² (10^(P')+B+R)/10^(B'))  <=  O(J² 10^(-U/2)/B²).    (4)

Indeed one may enlarge E by J·10^(P') and count single inputs in a residue neighborhood, since x runs over a full number of periods of length 10^(B'). Each affine residue is uniform on a class modulo gcd(j,10^(B')). The final inequality uses 10^(B')>=10^U B^4 and R<=10^(U/10).

On each remaining cell the quotients floor(v_j(c)/10^(B')) are fixed for the entire current interval, by the affine error bound and the guard. The case j=0 needs no test since v_0 is constant. With g'_j the new digit sums we have

    0<=g'_n-g_n<=9(B-B').

Therefore the new interval (3) with B',g'_n lies inside the old one, even though its location is adjusted using the newly fixed digits. This completes the induction.

Each retained cell is a whole interval of the specified number of inputs, so conditioning at the next step again leaves the new bottom digits uniform. Summing (4) costs O(J² 10^(-U/2)), uniformly in b, since the depths B strictly decrease and the sum of reciprocal squares is bounded. At the final B<=10U all the upper scores on (3) remain fixed.

## 4. Distinct possibilities in the last interval

Take the first R candidates of the final (3). The variation above B places of each v_j is zero there. Thus all F_n values are within 2 sqrt T of mu since 9B<=90U=o(R). There are at least

    R/(500(252q+1)),      q=ceil(100 log10(J+10)),

distinct F_n values on candidates satisfying the required class in (2). To check this, repeat Section 4 of QuantitativeDensity. With p0=floor(log10 R), split the first 10^p0 candidates into children of length 10^floor(p0/2). Equation (1) makes each v_j lie within 9Bj of an affine function of slope -j now, since the upper digit sums g_i are fixed. The proof there needs only p0>=2q, J B=o(10^p0) and J·10^floor(p0/2)=o(10^p0). These follow from R bounded below by a constant times f^(19/48), B=O(J) and J<=f^(1/12000). The high quotients may be large but their common digit sums do not affect the variation or the collision count. Thus its initial split, followed by Section 4 of Density, gives the indicated count.

For each compatible n this supplies the same conditional probability at least c1/q of an exact hit as in QuantitativeDensity, since the required residue is automatic and the central binomial probabilities are bounded below by an absolute constant times 1/sqrt T.

## 5. The order of conditioning

The low-digit calculations in Section 3 give a bound for each selected n **before** testing failures of earlier trials. They apply for every preceding tuple of high-digit choices. Sum over these choices and over n<=J. The unconditional probability of any failure of these additional guards, given the original successful reveal of Section 2, is O(J³ 10^(-U/2)). No independence between failures of guards for different n is needed.

For the actual sequence of trials, reveal all the low digits first and then the groups of high bits in increasing order. At the start of each compatible trial the success or failure of its own guard is determined, as is F_n. If the guard is bad, exclude the case from the event of surviving with good guards. Otherwise the current group's bits are still independent fair choices, and the conditional probability of remaining without a hit at this trial is at most 1-c1/q. Earlier failures do not involve these bits. This argument never conditions on future guards.

For each eligible residue there are at least c0 J/log J compatible trial indices. The total proportion of eligible misses among the original targets is thus at most

    O(J² 10^(-w/4)) + exp(-J) + O(J³ 10^(-U/2))
        + exp(-c2 J/(log J)^2).

Since J=floor(ceil(w/2)^(1/12000)), this proves the claim. The iterated guard allows the number of low digits to be arbitrarily large compared with the supply of high bits. It does not remove the requirement that w tend to infinity.
