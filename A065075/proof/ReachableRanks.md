# Many complete progressions from sets of actual exits

## 1. Statement

Write s for decimal digit sum, x_0=1, x_(i+1)=x_i+s(x_i). The jumps are the A065075 terms starting at index 2, with index 1 giving the same value 1. We use the running-total interpretation and the unit-phase relation from vick33's R1, and the elementary block and prefix arguments of the [earlier record](../PROOF.md).

**Theorem.** For every sufficiently large integer X, there are O(log X) disjoint integer intervals in [1,X], omitting in total only O((log X)^2) integers, with the following property. On each interval there is a residue modulo nine, nonzero modulo three, for which **every** integer in that residue occurs in A065075.

In particular, if A(X) counts distinct attained values at most X, then

    A(X) >= X/9 - O((log X)^2).

The choice of residue may depend on the interval and on X. This is a positive lower density assertion. It does not assert that any particular admissible residue works throughout, or that any prescribed admissible m is attained.

The proof does not require an exit map to become constant on all possible inputs. We count exits that the original orbit really realizes. The large variation allowed in the number of low digits is important.

## 2. Reachable exits and their sizes

Fix an integer X sufficiently large. Use

    C=X^6,     k0=ceil(log10 C),      Kmax=X^4.

Thus 10^k>=C for k>=k0 and X+9Kmax<C. All block lengths below have exponent k in [k0,Kmax]. Prefix digit sums d are in [1,X].

For each positive integer P with s(P)=d, consider the first orbit point at or above P·10^k. Its offset t from this boundary is nonnegative. Use the prefix only if

    t<C.

Then the point is in the block. Inside, the offset evolves by y -> y+d+s(y). At the first crossing of the block end (P+1)·10^k the exit offset e satisfies

    0<=e<d+9k<C.

This follows from the jump bound at the last point before the end. The set S(d,k) consists of the distinct e arising this way as P varies, and R(d,k)=|S(d,k)|. The trajectory is strictly increasing and unbounded, so the first crossings used here are defined. The [prefix lemma](../PROOF.md) gives some prefix with sum d and entry t<d+9k. In particular

    1<=R(d,k)<=d+9k.

The cutoff C is the same for every d,k. There is no assumption that all decimal prefixes of sum d have small first entries. The existential definition retains only actual usable prefixes.

For a parent block of exponent k+1 let the ten children with exponent k have prefixes 10P+j, j=0,...,9. If the parent is used, then child 0 has the same t<C. Each subsequent child has entry equal to the preceding exit and again below C by the jump bound, provided d+9<=X. More generally the same holds for any parent with d<=X since every child's jump bound is at most d+9+9k<=X+9Kmax<C. Thus no child is skipped. The first crossing of a child end with j<9 is a point of the next child. All its subsequent offsets up to and including the parent exit are determined by that exit offset and the remaining list of digit sums d+j+1,...,d+9, independently of P.

In particular the child 0 exits determine the parent exits, so

    R(d,k+1)<=R(d,k).                                           (1)

For any j with d+j<=X, the set of child j exits of the used parents is a subset of S(d+j,k), and has at least R(d,k+1) distinct elements by the same determinism. For the last child we have actual set inclusion

    S(d,k+1) subset S(d+9,k)          when d+9<=X.             (2)

For j=1, d>=2, apply the child observation to parents of digit sum d-1. The child 1 exits form a set T(d,k) satisfying

    T(d,k) subset S(d,k),           |T(d,k)|>=R(d-1,k+1).      (3)

Every e in T(d,k) is the entry into child 2. Its prefix 10P+2 has digit sum d+1. Thus

    d+1+s(e) is an actual term for every e in T(d,k).           (4)

In particular this integer is nonzero modulo three, since each running total doubles modulo three starting at 1. These facts are used only when both k and k+1 are in range.

## 3. A common interval of exponents

The sum of the X positive integers R(d,k) is nonincreasing with k by (1), and starts at most X(X+1)/2+9X k0, less than X² for large X. There are therefore fewer than X² strict decreases. Partition [k0,Kmax] at the decreases. One of the resulting constant intervals includes

    K,K+1,...,K+2X

for large X, since the full length has order X^4. On these exponents each R(d,k) is separately constant, say R_d. By (3),

    1<=R_1<=R_2<=...<=R_X<=X+9k0<2X.                         (5)

The last bound uses (1), going back to the **smallest** exponent. We do not require the sets themselves to be independent of k.

## 4. A common actual exit when the sizes change little

Let [a,b] be any subinterval of [2,X] with

    R_b < 2 R_(a-1).                                            (6)

Take any residue of the prefix sum d modulo nine for which some d in [a,b] exists. Call the least and greatest such d respectively d0 and d1. For d in this progression choose

    k_d=K+(d1-d)/9.

All k_d and k_d+1 are in the common interval. Equation (2) makes the sets S(d,k_d) nested, increasing with d. In particular all contain S(d0,k_d0), of size at least R_(a-1). For each d at most R_d-R_(d-1) elements of S(d,k_d) are missing from T(d,k_d), by (3). Summing even over all d in [a,b] costs only

    R_b - R_(a-1) < R_(a-1).

Hence some single e belongs to T(d,k_d) for **every** d in the progression. Equation (4) proves that

    d+1+s(e),         d=d0,d0+9,...,d1

are all attained. This works for every chosen prefix residue separately. The resulting output residues need not be distinct, since e may change with the choice. The prefixes and the indices giving the actual terms may also be different.

## 5. Partition and counting

Form successive intervals [a,b] of [2,X] starting at a=2, always taking the largest b>=a satisfying (6). If even b=a fails, set aside the single integer a. In either case continue with the next unused integer. At an omitted singleton the rank has at least doubled from its previous value. After any successful interval not ending at X, the first rank just beyond it has at least doubled from the rank just before it. Thus the number of pieces, including omitted singletons, is O(log X). More explicitly, for pieces starting at a_i, two more pieces, when present, give R_(a_(i+2)-1)>=2R_(a_i-1). Apply (5).

Write H=1+9k0. On each successful interval retain [a+H,b] if nonempty. Since 0<=e<C<=10^k0, we have 1+s(e)<=H. Taking one of the progressions of Section 4, with output residue q, every integer y in the retained interval with y=q modulo nine has

    d=y-1-s(e) in [a,b]

in the chosen prefix residue, so is attained. At most H integers are lost per successful piece. Together with the singletons and 1 the omitted length is O((log X)^2). The retained intervals give at least their lengths divided by nine less one per interval in distinct actual terms. This proves both assertions.

## 6. What remains

The nested sets in (2) represent the same boundary with more trailing nines in the longer-prefix description. That alone would not give a new value at the boundary. It is (3) that recovers a representation without this carry, on enough elements of each set to make the intersection argument work. The result permits arbitrary gaps in the other residue classes. Controlling those classes and the exceptional short pieces is still necessary to prove the full root.
