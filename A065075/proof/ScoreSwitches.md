# Varying a later digit score without changing earlier ones

## 1. Statement

Let J be a fixed positive integer, and let e be any nonnegative integer. Let m be uniform in an aligned decimal interval of length 10^t in the nonnegative integers. Fix b<t and write

    H_j = s(floor((e+j m)/10^b)),      0<=j<=J,

where s is decimal digit sum. As t-b tends to infinity the following holds, uniformly in e and the aligned interval.

There is a way to reveal partial information about m such that m modulo 9, m modulo 10^b and all the residues of e+j m modulo 10^b are fixed. Except on reveal histories of probability o_J(1), the remaining digits can be sampled using separate independent fair bits for each

    n in {1,...,J} with 10 not dividing n.

Each such n has at least gamma_J (t-b) bits for some gamma_J>0. Sampling the groups in order of increasing n, just before group n all scores H_j for j<n are already fixed. The score H_n is then a fixed integer plus nine times the number of ones in group n. Groups for later indices have no effect on it. No restriction on the changes to H_j for j>n is required.

This statement concerns affine digit sums attached to a uniform integer. The application to actual trajectories is in [Density](Density.md). We refine the valuation argument from [AffineDigits](AffineDigits.md). The common intercept e and the exclusion of multiples of ten are useful here. For example, e=0 gives H_10=H_1 at b=0.

## 2. What happens inside a block

Suppose all places below decimal position p, p>=b, have been read or have their outgoing carries fixed. On a fresh g-place block, the local digit contributions for input X in [0,10^g) are

    f_j(X) = s((A_j+jX) mod 10^g),        1<=j<=J,
    A_j = floor((e+j(m mod 10^p))/10^p).

In particular

    A_j=E+c_j,          E=floor(e/10^p),       0<=c_j<=j.         (1)

The carries into the next block are determined by floor((A_j+jX)/10^g). If these quotients are the same for all options retained in the current block, they stay fixed despite leaving the choice unrevealed. The unconditional digits of m in its t free places are independent and uniform.

Fix n<=J with 10 not dividing n. We prove that g can be chosen depending only on J such that for every list (1) there are four distinct input pairs

    (x_(a,b'), x_(a,b')+1),       a,b' in {0,1},

where we use a,b' as the two subscripts below, and all eight inputs are distinct. They have the same outgoing quotients for each j<=J. With

    D_j(x)=f_j(x+1)-f_j(x),

we have

    D_j(x_00)+D_j(x_11)-D_j(x_01)-D_j(x_10)
       = 0   for 1<=j<n,     and    -9   for j=n.               (2)

Only this local calculation uses the subscript convention. The parameter b of the statement stays fixed.

For an integer v>0 let v10(v) denote its number of trailing decimal zeros. Without an outgoing quotient change the unit step in X gives

    D_j(x)= j - 9 sum_(l=1)^j v10(A_j+jx+l).                   (3)

This follows by telescoping s(v)-s(v-1)=1-9v10(v).

## 3. Isolating the slope n

Write

    j=d_j w_j,     d_j=2^alpha_j 5^beta_j,     gcd(w_j,10)=1,
    delta_j=alpha_j-beta_j,

and let D>=1 bound all alpha_j,beta_j. Call (j,l), 1<=l<=j<=n, a label. A label with d_j not dividing A_j+l has decimal valuation in (3) less than D and unchanged by adding a multiple of 10^(D+1) to x. Indeed at a prime where divisibility fails the valuation is fixed below the required exponent. Call the other labels active. The active labels for j are the w_j choices l for which

    B_jl(x)=(A_j+l)/d_j + w_j x

is integral. Each defines one root modulo 10^r at any depth r.

Choose r0 with 10^r0>100(J+1)^5. We first show there is an active label of n whose root at depth r0 differs from every other active root with delta_j=delta_n. For a given j the roots at this depth are all distinct by the bound on l.

If there is no coincidence between n and a smaller slope with this delta, any active label of n works. Otherwise a coincidence between (n,l) and (j,l') implies, on multiplying the congruences by the appropriate slopes and subtracting,

    (n-j)E = j(c_n+l)-n(c_j+l')             (mod 10^r0).         (4)

Fix one such coincidence and write q=n-j, U=j(c_n+l)-n(c_j+l'). In lowest terms put U/q=A/B, B positive, allowing 0/1. Then gcd(B,10)=1 since gcd(q,10^r0) divides U and r0 exceeds both prime exponents of q.

Every coincidence of this form gives the **same rational number** A/B. Indeed two congruences qE=U and q'E=U' imply q'U-qU' is divisible by 10^r0, while its magnitude is at most 8J³. In particular any coincident label of n must satisfy

    j(A+B(c_n+l)) = n(A+B(c_j+l')).                            (5)

Choose an active l of n for which A+B(c_n+l) is coprime to w_n. To do so, the w_n choices of l form an arithmetic progression of step d_n coprime to w_n. At every prime dividing w_n but not B avoid the one forbidden residue, using the Chinese remainder theorem. Primes dividing B already do not divide A. This also works for w_n=1.

Equation (5) would force w_n to divide j. Because n is not divisible by ten, at least one of alpha_n,beta_n is zero. Thus delta_j=delta_n implies d_j=d_n·10^v for some v>=0. Since w_n is coprime to d_j, it must divide w_j, which would give j>=n. This contradiction isolates the chosen label from all other labels with the same delta.

## 4. A mixed difference of the valuations

At increasing depths r>=r0 group the active labels by equality of their roots modulo 10^r. The partitions only refine. With at most J(J+1)/2 labels there is an interval of depths

    [r,r+4D+5]

on which the partition is unchanged, with r bounded only in terms of J. This follows by trying J(J+1)/2+1 consecutive intervals with shared endpoints. Let x0 represent the root at the deeper end of the part containing the chosen label of n. Take

    x_(a,b') = x0 + 2^(r+D+beta_n+a) 5^(r+D+alpha_n+b'),
                    a,b' in {0,1}.

For a label in this part, the prime valuations of B_jl at the four arguments equal the respective exponents in this formula. This follows because B_jl(x0) is divisible by 10^(r+4D+5) and w_j is prime to ten. Thus the corresponding valuation in (3) is

    r+D+min(alpha_j+beta_n+a, beta_j+alpha_n+b').

For any integers u,v the 00 plus 11 minus 01 minus 10 difference of min(u+a,v+b') is one if u=v and zero otherwise. The only label contributing one has delta_j=delta_n, hence is the isolated label of n.

For an active label outside this part, B_jl(x0) has valuation less than r at one of the two primes. After multiplying by d_j the smaller valuation is less than r+D and is unchanged by the perturbations. Inactive labels are also unchanged. This proves the required mixed differences of the sums of valuations.

The four arguments give eight distinct integers after including their successors, since the added multiples of 10^(r+D) have distinct factors 1,2,5,10 times a common positive integer. All valuation conclusions are unchanged upon translating all of them by the same nonnegative multiple of 10^(r+4D+5). Their size before translation is below twice this last power if x0 is its least nonnegative representative. On [0,10^g) each outgoing quotient for slope j changes at most j times. Take g so large in terms of J that

    10^g / (1+J(J+1)/2) > 10·10^(r+4D+5)

for every possible r. A longest subinterval with constant quotients for all J slopes now accommodates a translated copy of the eight integers. Formula (3) therefore gives (2).

## 5. Converting differences into independent choices

Allocate a consecutive part of the free places from b to t-1 to each eligible n, with lengths differing by at most one. Use complete g-place blocks inside each part, reading from low places upwards. At a block assigned to n, compute the above options deterministically given the incoming data. If the current X is not one of the eight, reveal it completely. Otherwise reveal only that it is one of the eight and mark the block. Reveal unused places fully. Since all options give identical outgoing quotients the next options are determined by the information already revealed.

The marks have conditional probability 8/10^g each, independently of the history. Thus in each part, with probability tending to one, there are at least a fixed positive multiple of t-b marked blocks. Conditional on this reveal, the marked blocks are independent uniform choices among their respective eight options. This also follows by counting the completions, since none of the available substitutions changes the reveal history.

Classify marked blocks in a part by the eight ordered vectors of local digit scores for all J slopes. There are only finitely many types depending on J, since each entry is at most 9g. One type occurs on a positive fraction of the marked blocks. Group its occurrences in disjoint fours, leaving fewer than four unused. Inside each four assign the pairs in order 00,11,01,10. Retain two configurations. In one, use the successor for the first two pairs and the lower input for the last two. In the other, reverse these choices. The difference between the total scores for the configurations is the mixed difference (2), because the types coincide. The difference in m is zero modulo nine, since two places receive +1 in their block value and two receive -1, with every power of ten congruent to one.

Reveal whether each four has one of these two configurations. If it does not, reveal it fully. Reveal all unused options fully. Conditional on the earlier reveal, each four is retained with probability 2/8^4 independently. With probability tending to one in all the parts, at least gamma_J(t-b) fours per eligible n remain for some gamma_J>0. Both concentration assertions follow for example by the variance of a sum of independent indicators with constant success probability. The retained fours are now independent fair bits. Label the choice giving the larger score at n by one.

Every option of every marked block preserves all outgoing quotients, so no contribution outside the changed blocks varies. In particular a bit for n changes H_n by nine and all earlier scores by zero. Any effects on later scores are allowed. The low residues are fixed, as is m modulo nine. This proves the statement.
