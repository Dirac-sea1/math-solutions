# Both signs for two clocks of a common real slope

This note supplies a uniform estimate for the [two-clock transfer](GrowingClockLift.md). The estimate controls signs, with no assumption that an individual central lattice value is obtained. Exact attainment is handled separately in the lift.

Use s for decimal digit sum and put

    d_t(x) = s(floor(x) mod 10^t),     D_t(x)=d_t(x)-4.5t.

The remainder is the least nonnegative one, also for a negative argument. Put epsilon=10^(-30).

## 1. Statement

There are an integer T>=1 and a real rho>0, independent of the slope, with the following property. For every alpha in [0.1,1] one can choose t in [1,T] such that for any real interval I of length epsilon·10^t, and any continuous functions F,G on I with every secant slope within rho of alpha, both conclusions below hold.

* There is a closed subinterval of length epsilon in the interior of I with floor(x), floor(F(x)) and floor(G(x)) each fixed, on which

      D_t(x)+D_t(F(x))-D_t(G(x)) >= 1.

* There is also such a subinterval with the signed sum <= -1.

It is enough to prove this for each fixed alpha and affine functions of slope alpha, with a margin: on both subintervals the three arguments stay farther than 10^(-16) from any integer. Indeed, for all slopes in a sufficiently small neighborhood of alpha, fit the affine functions at the left endpoint. A slope difference below 10^(-17)·10^(-t) and an additional secant tolerance of the same size give a total error less than 10^(-16) across I. Take a finite subcover of [0.1,1], bound the finitely many t by T and take the minimum secant tolerance for rho. This also works on open intervals by continuous extension, since the secants are bounded. Decrease rho to at most 0.01.

## 2. Rational slopes

Let alpha=p/q in lowest positive terms and write F(x)=alpha x+A, G(x)=alpha x+B. Take a fixed integer b with q·10^(-b)<epsilon/10. For large t we can fit

    x=l+qv+f,     v=0,...,10^(t-b)-1,     f in [0,1],

strictly inside I with l integral. We may pick a common closed interval of f of length epsilon on which f, alpha(l+f)+A and alpha(l+f)+B avoid all integers by more than 0.001. In fact each of the latter two varies at speed at least 0.1 over a range of length at most one. The forbidden neighborhoods remove at most 0.04 in length for each and have at most two components each, and the endpoint exclusions for f cost 0.002.

The three floors now have fixed offsets and slopes (q,p,p) in v. Add multiples of 10^t to any negative offsets to make them nonnegative without changing any d_t. Apply [AffineDigits](AffineDigits.md) at length t-b. It gives central scores throughout one residue class modulo gcd(q,9) in an interval with radius eta(t-b) for some eta>0, with common outgoing quotients. Thus the upper b digits in each term are fixed. Their contribution and the adjustment from centering at 4.5t instead of 4.5(t-b) are bounded in terms of b. For large enough t the scores include a value on each required side with the claimed margin, for all offsets. The two choices of v give the desired intervals.

## 3. Irrational slopes

Fix an irrational alpha. Let X be continuous uniform on I, and put Y=alpha X+A and Z=alpha X+B. Uniformity below concerns arbitrary offsets A,B and position of I as t tends to infinity. This random choice of X is only a device to locate two subintervals.

### 3.1 Digit moments

For any W=X,Y,Z the interval of W has length between 10^(-31)·10^t and epsilon·10^t. Write

    D_t(W)=sum_{j=1}^t f(W/10^j),    f(v)=floor(10·{v})-4.5,

where braces denote fractional part. The periodic f has mean zero and |f|<=4.5. Partial-period integration gives E D_t(W)=O(1) by summing 9·10^j divided by the interval length.

For all sufficiently large t,

    E[D_t(W)^4] <= 10^5 t²,      Var(D_t(X)) >= 7t.

For the first bound discard the top 35 digits. The remaining digits have probabilities at most twice the corresponding uniform probabilities since the interval contains at least 10^4 periods of the low word, up to incomplete ends. For n independent centered digits, the fourth moment of their sum is at most

    n·4.5^4 + 3n(n-1)·8.25² <= 620 n².

Use (a+b)^4<=8(a^4+b^4) and the bounded contribution of the 35 places. For the variance bound condition on the aligned intervals of length 10^(t-35) in the X range, counting the two possible cut pieces separately. With probability at least 1-2·10^(-4) we are in a complete interval. There the upper digits are fixed and the conditional variance is 8.25(t-35).

### 3.2 Covariances with X

We show Cov(D_t(X),D_t(Y))=o(t), and the same for Z. To see this expand the uncentered mixed moment in pairs of digit indices j,k. When their difference is large, integration on the constant pieces of the slower digit gives

    |E[f(X/10^j) f((alpha X+A)/10^k)]| <= C·10^(-|j-k|).

Indeed there are O(1+length(I)/10^max(j,k)) pieces, with an absolute constant since alpha is in [0.1,1]. An integral of the faster centered digit on each piece is bounded by an absolute constant times 10^min(j,k). Divide by length(I) and use 10^max(j,k)<=length(I)/epsilon. Here C can depend on epsilon. Thus the sum over |j-k|>L is bounded by a constant times t·10^(-L).

For each fixed j-k substitute u=X/10^j. The product becomes f(u) f(theta u+a) for the irrational theta=alpha·10^(j-k). Its average tends to zero as t-j grows, uniformly in the starting point and a. Over consecutive unit intervals of u, at each fractional position the second factor samples an irrational rotation. Its averages tend uniformly to zero. For completeness, there are reduced fractions p/q with arbitrarily large q satisfying |theta-p/q|<1/q², by placing the first N+1 fractional multiples into N equal intervals and reducing the resulting fraction. The reduced denominators cannot stay bounded for irrational theta. On q successive iterates each point is within 1/q on the circle of an equally spaced grid point after a common translation. The discrepancies in the ten constant intervals of f are bounded by an absolute constant in count per interval. Split a long stretch into q-blocks and a remainder, then let q grow. The two incomplete end intervals of u contribute a vanishing average as well.

For bounded |j-k| the sum is consequently o(t), uniformly in offsets, by averaging along each of finitely many diagonals. Let L grow after t tends to infinity. This proves the mixed-moment claim. Subtracting the product of the two bounded means does not affect o(t).

### 3.3 Finding subintervals

Let V=D_t(X)+D_t(Y)-D_t(Z). The preceding estimates give for all sufficiently large t

    E V² >= Var(V) >= 6t,       E V^4 <= 10^7 t²,      E V=O(1).

Indeed the variance of D_t(Y)-D_t(Z) is nonnegative, both cross terms with D_t(X) are o(t), and the fourth-power bound follows by the three-term power mean inequality. Hölder's inequality gives

    E |V| >= (E V²)^(3/2)/(E V^4)^(1/2) > 0.004 sqrt(t).

Hence both positive and negative parts have mean greater than 0.001 sqrt(t) for all large t. After discarding absolute values below one each part still has mean at least 0.0005 sqrt(t). By Cauchy-Schwarz and the fourth moment bound each required side has probability greater than 10^(-11), since 0.0005²/sqrt(10^7)>10^(-11).

The probability that any of X,Y,Z is within 10^(-15) of an integer is at most 12·10^(-15) for large t by their uniform interval laws. The two epsilon neighborhoods of the ends of I have vanishing probability. Thus each side has a point outside these exceptional sets. An interval of length epsilon centered at it retains the same floors with the required margin, since the slopes are at most one. This proves the affine case for irrational alpha, completing Section 1.
