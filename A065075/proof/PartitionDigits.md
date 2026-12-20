# Digit sums of several affine clocks

This note gives the arithmetic input for [PartitionLift](PartitionLift.md).
The original three-to-one identity prompted the question of which
other coefficients could work. A separate OpenAI Codex calculation
derived the exact-cover criterion, the long-interval test and the
49-class example. The proofs below give the specific version used
here. The actual orbit alignment is a separate part of the lift.

## 1. Digit partitions

Write s for decimal digit sum. Fix r>=1, positive integers
c_0,...,c_r coprime to ten, signs sigma_j in {1,-1} and rational
numbers t_j with denominators coprime to ten. A digit partition in
this note requires equality of two **multisets of rational numbers**.
Use the following list once for the positive signs and once for the
negative signs.

    (t_j+l)/c_j,             l=1,...,c_j.                    (1)

In particular

    sum_j sigma_j c_j=0,        S=sum_j sigma_j is even,

since every c_j is odd. For V=10^a, a>=1, interpret such rational
numbers modulo V by inverting their denominators. For every integer z,

    sum_j sigma_j s((c_j z+t_j) mod V) = 9a S/2,             (2)

with remainders in [0,V).

To see this, increasing an integer argument n of s(n mod V) by
one changes it by

    1-9 sum_(l=1)^a [10^l divides n+1] - [V divides n+1].

Indeed the final term accounts for the wrap from V-1. Here brackets
denote indicators. When increasing z by one, apply this formula
at all c_j intermediate steps, choosing any integral representative
of t_j modulo V. For each label in (1) the corresponding divisibility
test at every level is that z is congruent to the negative of that
label. All contributions cancel by (1), and the constant terms also
cancel. Thus the signed sum is constant. Average over z modulo V.
Each individual clock permutes the residues since c_j is coprime
to ten, proving (2).

The same proof works if the multisets merely agree modulo V. In
particular a common stride z=z0+Gi, even with G not coprime to ten,
is allowed once (2) has been established.

## 2. Examples

* For any b>=3 coprime to ten, take one positive coefficient b,
  t=0, and b negative coefficients 1 with t_j=-j/b for
  j=0,...,b-1. Their labels are 1-j/b. For b=3 this cancels a
  stride 3G by three strides G. No negative coefficient equals
  the positive one.
* More generally fix an integer A coprime to ten. Suppose the
  classes h_j modulo d_j form an exact cover of the integers,
  with d_j dividing A and 0<=h_j<d_j. This means that every
  integer belongs to exactly one class. Take one positive
  coefficient A with t=0 and negative coefficients A/d_j with
  t_j=-h_j/d_j. The negative labels are (d_j l-h_j)/A for
  l=1,...,A/d_j. Their numerators partition 1,...,A, since the
  reflected classes -h_j are also an exact cover. This is (1).
* For a small unequal example use A=21. Keep the classes 1,2
  modulo three and split the class zero into the seven multiples
  of three modulo 21. Thus two strides 7G and seven strides G
  cancel 21G.
* For A=231=3·7·11 choose all six classes modulo 21 that are
  zero modulo three and nonzero modulo seven, the zero class
  modulo 77, and the twenty classes modulo 33 that are nonzero
  both modulo three and modulo eleven. These families are
  disjoint by the stated congruences. They cover respectively
  66, 3 and 140 residues modulo 231. Complete the partition
  with the 22 unused residues modulo 231. This gives 49 negative
  clocks with coefficients 11 (six), 3 (one), 7 (twenty) and
  1 (twenty-two) for the one positive 231. No single integer
  greater than one divides all the moduli.

For the equal split, (2) also gives the elementary identity

    sum_(j=0)^(b-1) s(floor((p+jV)/b)) = s(p)+9a(b-1)/2

for 0<=p<V. Indeed the b remainders of p+jV modulo b run through
0,...,b-1. Thus the displayed quotients are exactly the residues
of (p-j)/b modulo V in some order. For unequal moduli we use the
affine residues in (2) directly.

## 3. Necessary conditions for the same cancellation method

Let V=10^a as before but now allow arbitrary integer intercepts
t_j and do not assume (1). Define

    M=sum_j c_j,     A0=sum_j sigma_j c_j,
    mu_l(n)=sum of signs of labels whose negatives equal n mod 10^l.

The discrete difference of the left side of (2) at z=n is

    A0-9 sum_(l=1)^a mu_l(n)-mu_a(n).                       (3)

If the expression is constant on the full period and V>M,
then the two multisets must agree modulo V. Indeed take a column
indexed by residues modulo V, with entries mu_a(n), and subtract
its constant mean A0/V to form a column v. The level-l class-sum
operator P_l adds entries in each class modulo 10^l and puts the
sum at all members of that class. Its quadratic form is a sum
of squares. On a constant column the operator

    Q=identity+9 sum_(l=1)^a P_l

acts as multiplication by 1+9 sum_(l=1)^a V/10^l=V. Thus (3)
gives Qv=0. Its quadratic form is positive definite, so v=0.
Some residue has no label because V>M, forcing A0=0. This proves
the claim, with sufficiency from Section 1.

Even a long segment enforces balance at a coarser level. Suppose
(3) vanishes for 10^p consecutive integers, 1<=p<=a. Put

    J=floor((M-1)/9),         w=p-1-J.

If w>=1 then A0=0 and mu_w vanishes everywhere. To see this,
arrange the residues in a tree, from level zero (one node)
through p, splitting each class into ten children. A node is
occupied if it contains any label with either sign, using the
negated labels throughout. The tree of occupied nodes has at most
M leaves and hence at most J nodes with ten occupied children,
by summing the number of children minus one at internal nodes.

At every node n of level l define

    P(n)=-A0/9 + sum_(h=1)^l mu_h(n).

At levels l<p, a node with P(n) nonzero must have ten occupied
children. Otherwise take a tested integer in an empty child.
All higher level terms vanish and (3) equals -9P(n), a contradiction.
The sum of P over all nodes of each level l equals -A0/9, as
-10^l A0/9 + (10^l-1) A0/9 = -A0/9. Hence A0 must vanish, or
there would be at least p>J such nodes. If the first nonzero
class sum mu_l(n) occurs at l<=w, then P(n)=mu_l(n). Over its
descendants k levels farther down the sum of P is

    (10^k+(10^k-1)/9) mu_l(n),

which is nonzero. This gives at least p-l>J such nodes, another
contradiction. This proves the assertion.

Suppose in particular there is just one positive coefficient A
and the labels balance modulo W>2 max_j c_j², where W is a power
of ten. This applies with W=V or W=10^w in the cases just proved.
Let t be its intercept. Its A labels are distinct modulo W.
For a negative coefficient c_i the consecutive labels l,l+1
match positive labels j,j' in [1,A] satisfying

    c_i(j'-j)=A modulo W.

This is equality over the integers by the size of W. Hence c_i
divides A, also true when c_i=1. For d_i=A/c_i, its matched
positive indices must be d_i l-h_i with 0<=h_i<d_i, by their
first and last bounds, and d_i t_i=t-h_i modulo W. As these
indices partition 1,...,A, the classes h_i modulo d_i form an
exact cover. Thus the second construction in Section 2 gives
precisely the possible lists of coefficients coprime to ten
with one positive sign for this long cancellation test.

The necessity argument concerns a full period or consecutive
increments of the common variable z. A sparse stride G, changing
intercepts or a finite set of specially chosen actual entrances
need not supply those tests. These conditions restrict the proposed
copy. They do not exclude any original target.
