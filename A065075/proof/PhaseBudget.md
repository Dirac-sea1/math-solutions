# A necessary restriction on actual crossings if one value is missing

## 1. The test

Write s for decimal digit sum, x_0=1 and x_(i+1)=x_i+s(x_i). Put

    F(y)=min {i : x_i>=y}.

The phases of the **actual** running totals satisfy x_i=2^i modulo nine. In particular a count of crossings in a given phase can be read either from the indices or from the values. The identities for x and its occurrence as a running total are from vick33's R1 and are also used in [ExitCriterion](ExitCriterion.lean).

Fix a particular eligible integer m. Choose a positive integer q satisfying

    C=10^q,        m>=9q+2,        C>=m+9q+11.

For each integer j in the range

    m+9q <= 1+9j <= C-10,                                       (1)

inspect the actual first crossing of 2·10^j. Define

    e_j = x_(F(2·10^j)) - 2·10^j.

**If m is missing**, the following bounds are necessary. For every 0<=a<=9q with 2+a=m modulo nine,

    #{j in (1) : s(e_j)=a} <= m-2-a+9q.                         (2)

In particular

    #{j in (1) : 2^(F(2·10^j))=m (mod 9)}
        <= (q+1)(m+9q-2).                                      (3)

A violation of even one bound proves occurrence of **that particular m**. The proof below actually gives a sharper bound using finite exit ranks. A near miss in the original value does not enter this test.

For example take q=floor((m-2)/9) for sufficiently large m. Then a single failure of coverage would force only O(m²) occurrences of its phase among exponentially many exponents j. This is a restriction on sparse observations at powers of ten. The six-period cycle at consecutive times does not by itself show the requisite lower bound at these observations.

## 2. A common bound counting all the low-prefix crossings

For d>=1, w>=q with B=d+9w<C use S(d,w) as in [ReachableRanks](ReachableRanks.md). Choose a positive prefix P with s(P)=d and use it only if the first crossing of P·10^w has offset below C. Then the crossing is inside the block, and its exit, at (P+1)·10^w, has offset e<B. The set S consists of these exit offsets over all usable prefixes, and R(d,w) is its cardinality. At least one such prefix exists under this bound by the [prefix argument](../PROOF.md). For d+9(w+1)<C, let T0(d,w) be the subset consisting of actual exits of child zero of the usable parents of sum d and exponent w+1.

Recall two facts with these row-specific bounds:

    S(d,w+1) subset S(d+9,w),
    R(d,w+1) <= |T0(d,w)| <= R(d,w).                            (4)

Indeed the parent and its last child have the same exit. Its first child has the same entry, and its exit determines the rest of the parent path, since the remaining prefix sums are fixed. Each child is entered with offset below C by the jump bound. Also every e in T0(d,w) occurs as the actual offset in child one with prefix sum d+1, so d+1+s(e) is attained. These facts need only the fixed cutoff C, not simultaneous rank equalities or an upper bound on rows outside the calculation.

For every B in [m+9q,C-10] define

    U_B = union of S(d,(B-d)/9)
          over 1<=d<=m-1-9q with d=B modulo nine.

The sets for a fixed B are nested by (4). Call a pair (B,e) relevant if e belongs to U_B and B+1+e=m modulo nine. This counts distinct pairs, regardless of how many actual prefixes give each one.

**Claim.** If m is missing then for each 0<=a<=9q the number of relevant pairs with s(e)=a is at most

    R(m-1-a,q)-1 <= m-2-a+9q.                                  (5)

In fact take such a pair, represented by some d in the union. Put

    d*=m-1-a,        w*=(B-d*)/9.

Then d*>=d and d*=B modulo nine by s(e)=e modulo nine. The index w* is an integer at least q. Repeated last-child inclusion in (4) puts e in S(d*,w*). If it were in T0(d*,w*) then d*+1+s(e)=m would occur. Hence it belongs to the difference

    S(d*,w*) minus T0(d*,w*).

At any fixed B and a the number of these offsets is at most R(d*,w*)-R(d*,w*+1), by (4). The next rank is defined since B+9<C. With a fixed, distinct B give distinct w*. Sum the nonnegative decreases over the whole row from q through the last such w*. This gives at most R(d*,q)-1, since the row remains nonempty. The last inequality in (5) follows from the exit bound. If the row has no relevant pair the same bound holds by nonemptiness at q.

The rank R(d*,q) can also be bounded from above by the cardinality of the full exit image on inputs t<C with d*+t nonzero modulo three, regardless of their attainability. This gives a version of the upper bound using a finite table at a single, generally much smaller, exponent. The counted (B,e) must still be actual reachable data.

Summing (5) bounds the number of all relevant pairs by

    P=(9q+1)(m-2) + 9q(9q+1)/2.                                (6)

## 3. The power-of-ten observations

In (1) take d=1 and prefix 1. The first crossing of 10^j has offset below C since the preceding total has digit sum at most 9j. Thus e_j belongs to S(1,j), and 0<=e_j<1+9j<C. The chosen B=1+9j are distinct. The residue of the crossed total is 2+e_j modulo nine. If that residue is m modulo nine, then its pair is relevant. Equation (5) gives (2), and summing over at most q+1 possible a proves (3).

## 4. Rectangles of consecutive boundary addresses

A missing m restricts many other observations at the same time. Let u>=1 satisfy 9(u+q)+1<=m. Consider all j with

    m+9q <= 1+9j,         9(j+u)<= C-10.                        (7)

For each such j inspect every boundary z·10^j with 2<=z<=10^u. If m is missing, there are at most

    u P

exponents j in (7) for which **even one** of the crossed totals x_(F(z·10^j)) has residue m modulo nine.

Indeed the preceding prefix z-1 has sum d in [1,9u]. At entry into that preceding block the predecessor has at most j+u digits, so the entry is usable. The exit cap B=d+9j lies in the required range, d<=m-1-9q, and the residue of the crossed total is d+1+e=B+1+e modulo nine. Thus a crossing in the specified residue gives a relevant pair. Each pair can be counted for at most u different j, since B-9j belongs to [1,9u]. Apply (6).

For q=u=floor((m-1)/18) and m sufficiently large, a miss forces all but O(m³) exponents of (7) to omit the target phase simultaneously at the entire displayed grid of exponentially many consecutive boundary addresses. At fixed u the same argument applies to a shorter list. A lower bound contradicting these necessary restrictions has not yet been obtained.


## 5. Later starting ranks and a check with a nonsingleton image

Fix a in Section 2 and restrict to the pairs there with B>=d*+9g, for some g>=q satisfying d*+9g<C. The same telescoping starts at g instead of q. With E(d,g,t) the exit of the local path from t, the resulting maximum is

    R(d*,g)-1 <= #{E(d*,g,t) : 0<=t<C, 3 does not divide d*+t}-1.      (8)

The domain bound uses 10^g>=C. The phase restriction follows since an actual point P·10^g+t is nonzero modulo three. The full image in (8) need not be a singleton.

For the already known example m=113, use q=3, g=4, a=12 and d*=100. The full image in (8) is

    {12,20,21,33,53,68,81,92,102,119}.

Among 1<=j<=109 satisfying m+9g<=1+9j<=990, the following 14 actual first crossings of 2·10^j have s(e_j)=12:

    (17,93)   (22,147)  (25,84)   (28,147)  (46,174)  (55,354)  (70,147)
    (72,66)   (83,345)  (92,426)  (97,255)  (102,822) (104,39)  (107,246).

Thus the conditional maximum 9 is exceeded even though some offsets repeat. This is a finite diagnostic of the criterion. It does not enlarge the known initial range. See the [replay](../verification/check_phase_budget.py), including the unpruned transfer recurrence for powers of ten. At length one the offset map sends 0 to d-1 and t>0 to t-1. At each larger length it composes the ten maps with prefix sums d through d+9. The crossing at 1 has offset zero, and the map from the crossing at 10^(j-1) to that at 10^j uses the nine children with sums 1 through 9 and length 10^(j-1). The first of the next ten children with prefix 1 gives the crossing at 2·10^j. Even skipped small blocks are handled by the length-one rule. For the table through exponent 109 all stored input and output offsets lie in [0,981], since a new crossing has offset less than its cap, bounded here by 982, and a skipped block decreases the offset.
