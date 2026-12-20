# Exact central intervals for three affine digit sums

This note supplies the counting argument for the rational case of [ClockSigns](ClockSigns.md). All constants may depend on the three fixed positive integer slopes. The offsets may grow without bound. No distributional assumption is made about an orbit.

## Statement

Let s denote the decimal digit sum. Fix positive integers u_1,u_2,u_3. Put

    c=u_1+u_2-u_3,       e=gcd(c,9),

using a positive gcd also when c<=0. For each n let L=10^n and choose arbitrary nonnegative integers A_1,A_2,A_3. Define

    F_i(v)=(A_i+u_i v) mod L,        0<=v<L,
    Z(v)=s(F_1(v))+s(F_2(v))-s(F_3(v)).

There exist constants eta>0 and n0 such that for every n>=n0 and every choice of the offsets there are three fixed outgoing quotients floor((A_i+u_i v)/L) and one residue modulo e with the following property. Every integer of that residue in

    [4.5n-eta n, 4.5n+eta n]

is Z(v) for some v with those quotients. Having a common residue is necessary after fixing quotients, by reduction modulo nine. When e=1 there is no residue restriction.

## 1. Four local choices

For each i factor

    u_i=d_i w_i,    d_i=2^(a_i) 5^(b_i),    gcd(w_i,10)=1.

Let D bound all a_i,b_i. We claim there is a fixed block size m, depending only on the slopes, for which four distinct inputs x,x+1,y,y+1 in [0,10^m) can be chosen for any offsets. They have the same three outgoing quotients and the gcd of all differences of their scores is e.

For a positive integer t write v10(t) for the number of trailing decimal zeros. Put sigma_1=sigma_2=1, sigma_3=-1. The change of the score in a unit step at x, provided no final quotient changes, is

    c-9 E(x),    E(x)=sum_i sigma_i sum_{j=1}^{u_i} v10(A_i+u_i x+j).

This is the digit sum change under successive additions of one, using s(t)-s(t-1)=1-9 v10(t). Equality of outgoing quotients permits using the full digit sums in the difference.

For i,j with d_i not dividing A_i+j the valuation in that expression is bounded by D and unchanged when x changes by a multiple of 10^(D+1). For each remaining label (i,j) consider the linear expression

    B_ij(x)=(A_i+j)/d_i + w_i x.

At each depth r>=1 there is one residue class of x modulo 10^r on which B_ij vanishes modulo 10^r. There are w_i labels of type i. At a depth r0 with 10^r0>max_i u_i the classes of labels of the same type are distinct, by subtracting their constant terms.

Partition all labels according to these residue classes. The partitions refine with increasing depth. Let P=sum_i w_i. Among P successive depth intervals of length D+3 starting at r0 there is one [r,r+D+3] on which the partition is unchanged, since there are at most P-1 strict refinements. Thus r has a bound depending only on the slopes. The signed sum of the labels is w_1+w_2-w_3, an odd integer. Some part therefore has odd signed sum. It has at most one label of each type, so this sum is 1 or -1.

Pick x0 in [0,10^(r+D+3)) in the class of this part at the deeper end. For the moment put

    x=x0+10^(r+D),          y=x0+10^(r+D+1).

For a label in the part, B_ij(x) and B_ij(y) have exact valuations r+D and r+D+1 at both primes 2 and 5, respectively. Multiplying each by d_i adds the same min(a_i,b_i) to their decimal valuations. For any label outside the part, B_ij(x0) has valuation less than r at at least one of the primes. Thus after multiplying by d_i the decimal valuation is less than r+D, unchanged by either perturbation. The same invariance applies to the excluded labels above. Hence E(y)-E(x)=1 or -1. All statements are unchanged by adding a common nonnegative multiple of 10^(r+D+3) to x and y.

Choose m uniformly large so 10^m/(1+sum_i u_i) exceeds 10 times the largest possible 10^(r+D+3). As x ranges over [0,10^m), the three final quotients split the interval into at most 1+sum_i u_i pieces. A longest piece accommodates all four choices after a common translation as above. The two unit score differences differ by 9 in absolute value and are congruent to c modulo nine. Their gcd is e. All cross differences are divisible by e because the final quotients are fixed and 10^m is congruent to 1 modulo e. This proves the claim.

## 2. Repetition of the four choices

Let V be uniform on [0,10^n) among integers. Process consecutive m-digit blocks from the least significant end, leaving a possible shorter final group. At each block the incoming carries and the corresponding digits of the offsets determine three new nonnegative offsets for the local multiplications. More explicitly, after splitting off a block of length m, an affine expression A+u(v+10^m t) has remaining high expression floor((A+u v)/10^m)+u t. Section 1 applies to these effective offsets without any size restriction.

Use one fixed choice of the four inputs whenever the block is reached. If its actual value is one of them, mark this block and reveal only that fact. Otherwise reveal its whole value. Reveal the final short group in full. In a marked block all four choices give the same outgoing quotients, so the reveal process determines the incoming carries at every later block. In particular it determines the three outgoing quotients of the full n-place additions. Conditional on a given reveal history the choices in all marked blocks are independent and each uniform among its four possibilities. This follows also by counting, since replacing any marked choice by any of its three alternatives leaves the entire history unchanged.

The marks have constant conditional probability 4/10^m given the earlier history. They are independent Bernoulli variables. With probability tending to one at least a fixed positive fraction of the full blocks are marked. Their ordered four-tuples of scores all belong to a fixed finite set since each score lies between -9m and 18m. For some constant gamma>0, with probability tending to one some tuple therefore repeats at least gamma n times.

The unconditional mean of Z is 4.5n+O(1) and its variance is O(n), uniformly in the offsets. In fact each affine residue is uniform on one congruence class modulo d_i for n>=D. As d_i divides 10^D, all digits above the bottom D are independent uniform digits in the individual residue, independent of its lower D digits. The triangle inequality for centered variables in mean square handles the three terms together. Hence the conditional mean of Z given the reveal history lies within epsilon n of 4.5n with probability tending to one for every fixed epsilon>0, by the variance bound and Chebyshev's inequality. All of these probability bounds are uniform in the offsets.

## 3. Filling the interval

For any possible repeated tuple (z_1,z_2,z_3,z_4) of Section 1 let zbar be its average. The sums of l choices from it include every integer congruent to l z_1 modulo e within rho l of l zbar for some fixed rho>0 and all large l. Indeed choose counts of the four terms as equally as possible, giving an initial sum within a bounded distance of l zbar. There is an integer vector with coordinate sum zero and scalar product e with the tuple, by the gcd property. Adding an integer multiple of that vector to the counts realizes every such adjustment by multiples of e and preserves nonnegativity if rho is small enough. By finiteness one rho and one lower bound for l suffice for every tuple.

Choose a reveal history with a repeated tuple of multiplicity l>=gamma n and conditional mean within rho gamma n/4 of 4.5n. Such a history exists for all sufficiently large n by Section 2. For each other tuple choose the four counts as equally as possible over its occurrences. Since the list of tuple types is finite, the total score of these remaining choices differs from their conditional mean by O(1). All unmarked blocks are fixed. The interval from the repeated tuple therefore covers the asserted residue at least throughout [4.5n-eta n,4.5n+eta n] with eta=rho gamma/4, for all sufficiently large n. This proves the statement.

The proof concerns exact scores with the same outgoing quotients. A central limit estimate alone would not supply this conclusion.
