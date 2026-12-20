# Removing the partition in the actual-exit argument

This note strengthens [ReachableRanks](ReachableRanks.md). Use the same S(d,k), R(d,k), C, k0 and Kmax as in Sections 2 and 3 there. In particular each entry and each exit in those sets comes from the original orbit.

## 1. No loss at the first child

For 1<=d<=X let T0(d,k) be the exit offsets of child 0 of the used parents of digit sum d and exponent k+1. These exits determine the subsequent motion through all the remaining children up to the parent exit. Thus

    R(d,k+1) <= |T0(d,k)| <= |S(d,k)| = R(d,k).

The second inequality holds since the child entry is the same as the parent entry, with the same cutoff. The prefix of child 0 is 10P. Its exit is an actual entry into child 1 with prefix 10P+1, of digit sum d+1. In particular

    R(d,k+1)=R(d,k)  implies  T0(d,k)=S(d,k).                 (1)

There is no need to use child 1 as the source of the exit. Using child 0 makes the prefix sum on the left identical to that on the right of the rank comparison.

On the common interval of exponents K,...,K+2X of ReachableRanks, choose any d0 in [1,9] and let d1 be the greatest integer <=X in its class modulo nine. Put

    k_d = K + (d1-d)/9,        d=d0,d0+9,...,d1.

Every e in S(d0,k_d0) belongs to every S(d,k_d) in this progression by the last-child inclusions. By (1), for **each** such d it occurs as the actual initial offset with prefix sum d+1 and width 10^k_d. Different d may use different actual prefixes. In particular

    d+1+s(e) is attained for all these d.                       (2)

The phase d0+1+e is nonzero modulo three, and 1+s(e)<=H=1+9k0. Taking any one progression shows that every integer in one allowed residue in [H+1,X] is attained. Consequently A(X)>=X/9-O(log X) by this argument alone, with A as in [Density](Density.md). The residue can depend on X. More importantly there is a single common offset e on each entire progression of d. There are no exceptional rank-change locations.

## 2. Choosing the exponents more economically

Here is a variant if only a specified set of prefix sums is wanted. Let U>=1000, let F be a nonempty subset of [1,U], and let W be any nonnegative integer. Choose positive integers C,k0,kmax with

    10^k0 >= C > U+9kmax,       kmax>k0.

Use the definitions of Section 2 of ReachableRanks with d<=U and these constants. Call a cap B usable if all d in F with d=B modulo nine satisfy

    k0 <= (B-d)/9 < kmax,         R(d,(B-d)/9)=R(d,(B-d)/9+1).

Inside [U+9k0, 9kmax] the inequalities always hold. By (1) of ReachableRanks the number of nonusable caps in this interval is bounded by

    sum_(d in F) (d+9k0-1).

Indeed a strict decrease of one row at exponent k excludes at most the cap d+9k. If the number of integers in the interval exceeds

    (W+1)(1+sum_(d in F)(d+9k0-1)),

there are W+1 consecutive usable caps by splitting at the excluded positions. For each such B with F containing a matching residue the same nesting and (1) give a common actual e on that part of F, with 0<=e<B. It suffices here to include the matching d values in increasing order, using repeated last-child inclusions across any holes.

For example, if F consists of O(log U) consecutive prefix sums near U, we can take kmax of order U log U, C=20kmax and k0=ceil(log10 C), with a sufficiently large fixed factor in kmax and W fixed. This gives e=O(U log U). With F=[1,U] the same reasoning allows kmax of order U². These orders use only the crude integer bounds on the first ranks.

Neither variant forces a selected output phase in (2), since e may vary with the cap.
