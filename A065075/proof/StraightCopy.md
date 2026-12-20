# A limit on removing all subtractive clocks

The [partition lift](PartitionLift.md) can replace one matched
subtraction by several unequal ones. Here we ask about omitting
the subtractive terms altogether in a **literal transfer of a long
local path**. A separate OpenAI Codex calculation checked the
normalization and proposed the localization and starting-score
refinement in Section 3. These are bounds on the copying method.

## 1. Result and an elementary aligned bound

Let d>=1 and G nonzero be integers, H=10^h for an integer h>=0,
and C any integer, possibly negative. For L>=1 let

    Y_(i+1)=Y_i+d+s(Y_i),       X_i=C+iGH+Y_i,
    Y_i>=0,       X_i>=0,       0<=i<L.

The recurrence is required at indices i<L-1. Suppose

    Y_(L-1)-Y_0<H,          s(X_i)-s(Y_i) is constant.          (1)

Then for absolute constants K,E>0,

    L <= K (|G|(d+s(Y_0)+1))^E.                               (2)

If L>=2 then 9 divides G. Indeed digit sums preserve the residue
modulo nine, so (1) implies C+iG is constant modulo nine.

The relevance is that a copy using one outer row D and subtracting
GH from every jump needs exactly the constant difference d+GH-D
in (1). The bound allows choosing the translation, row and initial
value separately for each candidate path.

If 0<=Y_i<H and H divides C, we have the stronger bound

    L<=10^(1+s(|G|)/9)                                        (3)

for L>=2. In this case the scores of C/H+iG are constant. Reverse
their order if needed. Removing v10(|G|) bottom digits, which are
fixed, leaves a progression of nonnegative integers of positive step
g with no trailing decimal zero. Write r=digits(g), a=s(g)/9, an
integer since 9 divides G. No step of this progression can cross
a multiple of M=10^(r+a).

Indeed such a step goes from lM-v to lM+w with 1<=v<=g,
w=g-v and l>=1. The digit sum change is at most

    1-9(r+a)+s(v-1)+s(w) <= 1-9(r+a)+s(g-1)+9(r-1) = -9.

The addition (v-1)+w=g-1 has at most r-1 carries, with no carry
out of the top position, and s(g-1)=s(g)-1. This proves the
claim, so L<=ceil(M/g)<=10^(a+1) and s(g)=s(|G|).
For g=10^r-1 the 10^r points ig, 1<=i<=10^r, all have score
9r by complementation. Thus (3) has the right order for the
arithmetic progression test.

## 2. Arbitrary translations over a nearly constant slope

Let T,rho be the absolute constants of [ClockSigns](ClockSigns.md),
with rho<=0.01. For the moment assume 0<=Y_i<H, and replace the
recurrence by the sole requirement that the increments of Y are
between d(1-rho/2) and d(1+rho/2). We prove

    L<=K0 (|G| d²)^(5T)                                       (4)

for an absolute K0>=1. Split at the possible single change of
floor((C+Y_i)/H). On either piece set

    A_i=floor(X_i/H),        B_i=X_i mod H.

Here A is an arithmetic progression of step G, B increases with
the same steps as Y and the constant is s(A_i)+s(B_i)-s(Y_i).
For negative G reverse time on the piece and replace the pair
(B_i,Y_i) by (H-1-Y_i,H-1-B_i). This preserves the signed
difference by complementation and gives both arguments the original
positive step bounds in reversed order. Thus we may take the
A step to be |G|.

Put

    e=40+ceil(log10 |G|),      f=e+ceil(log10(d/|G|)),
    alpha=(d/|G|)10^(e-f),     N=5(e+2f)+1.

Use X=A_i/10^e as the real coordinate and interpolate the other
two arguments B_i/10^f, Y_i/10^f linearly as functions F,Q of
X. Here f>=40. The X step is in (10^(-41),10^(-40)], and all
secant slopes of F,Q differ from alpha in (0.1,1] by at most
rho/2.

Take the t<=T for this alpha in ClockSigns, R=10^(Nt) and
epsilon=10^(-30). If the X span is at least R, take an interval
of length R/4. Each of X,F,Q crosses at most one multiple of R
there. Hence it contains an interval of length epsilon R on
which the three quotients above Nt integer places are fixed.
Starting from this interval construct two nested selections, one
with all positive and one with all negative signs in ClockSigns.
At j=N-1,...,0 divide all arguments by 10^(jt), changing the
variable X by the same factor. The slopes are preserved and the
current length becomes epsilon·10^t. Apply the lemma and scale
back. This fixes the next t places, all higher digits staying
fixed. The final interval of length epsilon contains a sample in
each selection.

The signed scores on the selected Nt places at these two samples
differ by at least 2N, while their upper scores agree. The bottom
e,f,f positions omitted in normalization can compensate by at
most 9(e+2f)<2N. This contradicts (1). Each of the two pieces
therefore has less than 1+10^41·10^(NT) samples, proving (4)
by e<=41+log10 |G| and f<=42+log10 d.

## 3. Removing the slope and starting-position restrictions

Return to the full hypotheses (1) and put
M=max_(i<L) (d+s(Y_i)). All jumps are bounded by M. Take

    v=ceil(log10(4M(K0(|G|M²)^(5T)+2))),
    b=ceil(2v/rho),       U=10^v,       W=10^(v+b).

If the span of Y is at least 2W, it contains a full aligned
interval [jW,(j+1)W]. The last U-cell of that interval is
[PU,(P+1)U) where P=(j+1)10^b-1 has at least b trailing nines.
It contains at least U/M-2 consecutive samples by the jump bound,
more than K0(|G|M²)^(5T). In that cell put y=Y-PU. The local rule
becomes

    y -> y+d0+s(y),           d0=d+s(P),       9b<=d0<=M.

Consequently the jumps differ from d0 by at most 9v<=rho d0/2.
Also y<U<H by the assumed span. The signed score difference
s(X)-s(y) is constant since s(P) is fixed. Absorb PU and the
starting index into the arbitrary translation in Section 2.
This contradicts (4). Hence L-1<=Y_(L-1)-Y_0<2W, a polynomial
bound in |G|M with absolute constants.

Finally digit sum subadditivity gives

    M<=d+s(Y_0)+9(1+log10(LM)).

Indeed Y_i-Y_0<=LM. Since 9 log10 M<=M/2+O(1), we obtain
M=O(d+s(Y_0)+1+log10 L). Thus for some absolute exponent P0,

    L<=O(1) (|G|(d+s(Y_0)+1))^P0 (1+log10 L)^P0.

The final factor is O(sqrt(L)) for this fixed exponent. This
proves (2).

## 4. Scope for the specified inner family

Consider the inner rows of [LocalClock](LocalClock.md), (3), with
u=10^ceil(0.99k), d of order 10^k and starts below d+9u. A copy
through the whole cell [0,10^u) would need at least

    10^u/(d+9u)-1

samples. Indeed the first point is below d+9u and each jump is
at most d+9u in the cell. If h>=u and log10 |G|=o(u), the
right side of (2) is only 10^o(u). Thus **even one** such whole
cell cannot be copied by a straight shift GH for all sufficiently
large k, whatever the translation. This includes fixed multiples
of nine such as G=9. If log10 |G| is comparable to or larger
than u, this comparison need not apply.

The condition that a full cell be copied is essential to this
last inference. A hit can occur earlier, and different targets
can use different entries or no such transfer. Neither (2) nor
(3) excludes any term from the true orbit. The partition
construction instead uses several separated terms in its shift.
