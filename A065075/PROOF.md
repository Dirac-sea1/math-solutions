# A065075 | Block exits and the verified initial interval

Let s be decimal digit sum. The sequence begins with 1. Each subsequent term is the digit sum of the total so far. A total x therefore advances to x+s(x). For the digit-sum identity and block approach see [vick33's reduction](https://github.com/lefttosolve2/open-math-agents/pull/162464). Here H1 and H2 refer to the two hypotheses of that reduction. An eligible number is positive and not divisible by three.

The first calculation gives 1,000,062. Following the genuine trajectories beyond the block boundary then extends coverage to **1,000,101**. No gap in a particular list of witnesses is a proof of nonoccurrence.

## Predecessor exit criterion

Write s for the digit sum. For d positive and k nonnegative, a block with prefix P of digit sum d and k free places has the same jump word as any other such block. Define E(d,k,t) to be the first offset at or beyond the end of this block, measured from its right (excluded) endpoint, on starting at offset t. Allow starts beyond the block. A one-integer block gives E(d,0,0)=d-1 and E(d,0,t+1)=t. Splitting into its ten children gives

    E(d,k+1,.) = E(d+9,k,.) o ... o E(d+1,k,.) o E(d,k,.).

The order matters. A skipped child subtracts its width and does not execute a jump. All equalities follow by taking successive first crossings of adjacent endpoints. If B=d+9k and 0<=t<B, then every output lies in [0,B), by the jump bound. The congruence condition (d+t) mod 3 nonzero propagates to (d+1+E(d,k,t)) mod 3 nonzero since 10^k=1 mod 3 and each jump doubles the current residue.

Suppose 10^k>B and E(d,k,t)=e for all 0<=t<B with (d+t) mod 3 nonzero. Then **all** the following are attained on the original orbit, with the same e:

    d+1+s(e)-9r,   r >= 0,  d-9r >= 1.

## Proof of the criterion

Write d-1=9H+a with 0<=a<9. For r=0,...,H choose a prefix P with the following digits, allowing a leading zero.

    a   [H-r nines]   1   [r nines]

Thus s(P)=d, s(P-1)=d-1, and s(P+1)=d+1-9r. Note P is positive. Let M=10^k>B. The original orbit x(0)=1, x(i+1)=x(i)+s(x(i)) is strictly increasing and unbounded, and always nonzero mod 3 because each step doubles the residue. Take the first crossing of PM, with predecessor x=qM+v, 0<=v<M. If q=P-1 then the jump is at most d-1+9k=B-1. If q<P-1 then q<(a+1)*10^(H+1), so its digit sum is at most a+9(H+1)=d+8. The jump is at most B+8 and the distance to PM is at least M+1. Since M>=10, in either case the crossing offset t is in [0,B). The relation s(P)=d gives (d+t) mod 3 nonzero.

Each jump inside this block is d plus the digit sum of the offset by decimal concatenation. Thus the first actual total at or above (P+1)M is (P+1)M+e, with e<B<M. Its digit sum is d+1-9r+s(e) as claimed. If the total is x(i), the registered term witnessing this value is at i+2 by the recurrence (also vick33, R1.term_eq_digit). This argument needs only a common digit sum of the exits if the exits themselves differ.

Varying r gives the full step-nine interval [a+2+s(e),d+1+s(e)] in the specified residue. Six such intervals can cover a common range. The prefix varies with r. Merely knowing that one offset occurs for one prefix is insufficient. The argument uses the same decimal concatenation principle as vick33's R1 but controls the preceding block before a prescribed carry.

## Finite consequence by exact integer computation

[Data](verification/exits.csv) and [replay](VERIFICATION.md). For k=22 the 32 rows d=1000000,...,1000031 each have a constant exit on the full stated domain. The following six rows suffice for the top endpoints.

| residue mod 9 | d | e | first | last |
|---:|---:|---:|---:|---:|
| 1 | 1000018 | 739178 | 37 | 1000054 |
| 2 | 1000031 | 74948 | 38 | 1000064 |
| 4 | 1000028 | 315586 | 31 | 1000057 |
| 5 | 1000021 | 967896 | 50 | 1000067 |
| 7 | 1000030 | 695009 | 34 | 1000060 |
| 8 | 1000029 | 244984 | 35 | 1000061 |

For the bottom endpoints use the full table. In particular d=1000027,1000001,1000002,1000015,1000000,1000014 give first values 19,29,31,23,34,26 respectively in residues 1,2,4,5,7,8. These intervals overlap the corresponding top rows. Direct iteration from x=1 while x<10000 supplies all smaller eligible values needed (including 25 in residue 7). Thus every nonmultiple of three through 1000062 is certified. The next eligible value outside this union is 1000063. That says nothing about nonoccurrence.

The universal root and H2 remain open in this work. The finite proof does not require H1, does not formally extend its Lean theorem, and does not rely on using a statement hole.

The implication, including the choice of prefix and the link from recursive composition to an actual orbit point, is formalized in [ExitCriterion.lean](proof/ExitCriterion.lean). It uses the more general hypothesis of constant output digit sum. See the [separate verification status](VERIFICATION.md).

## Extending the finite calculation

Use the same prefix P, with D=d+1−9r. The boundary point is exactly (P+1)·10^22+e. Thus y₀=e and yᵢ₊₁=yᵢ+D+s(yᵢ) give further true jumps D+s(yᵢ) for as long as yᵢ<10^22. The table and script use r=(d+1−D)/9, including r=0 for the last 32 paths. Two different prefix choices can give the same D.

The [exit table](verification/exits.csv) gives actual starts
978606 and 967896 at each of the following D, by choosing the
appropriate carries in rows 1000012 and 1000021, respectively.
Use exponent 22. In the following comparison H=100000. The column
of lengths counts positions starting with local index zero. Both
segments agree in all their quotients by H and all their phases for
the indicated length, and the next quotients differ.

| D | Length | Target | Left count | Right count |
|---:|---:|---:|---:|---:|
| 999995 | 514 | 1000063 | 0 | 1 |
| 899951 | 18612 | 900028 | 40 | 0 |
| 999950 | 35993 | 1000033 | 1 | 0 |

At the first target the carry lengths are 2 and 3. The right-hand
hit is at local index 499 with coordinate 499987985. Adding just
this witness to the original union covers every eligible value
through 1000065, since 1000064 was already covered. The next gap
of that union is 1000066.

The [replay](verification/check_matched_paths.py) also takes just
the first 1024 jumps of each no-carry path starting from the 32
original rows. With these paths included, the combined finite evidence
covers all 666734 eligible values through 1000101. Its first uncovered
eligible value is 1000102. These bounds refer to the specified lists
of witnesses only. Neither first gap is a nonoccurrence claim. The
older calculation and its lower endpoint are retained separately.
