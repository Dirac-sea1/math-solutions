# A382055 at base 42

The least positive integer $m$ for which the base-42 digits of $m(m+1)$ are precisely 1 through 40 is

~~~text
m        = 46113341807998386308985972720559
m(m+1)   = 2126440292701291883493395326485046473755541372004339501873993040

 1  2  3  4  5  6  7  8  9 10
15 30 35 37 21 11 27 20 38 13
31 32 25 22 12 19 40 29 17 16
36 14 33 24 34 39 18 28 23 26
~~~

This is a finite result for [OEIS A382055](https://oeis.org/A382055). The [illustrated proof](Pronic42.pdf) outlines both calculations. The [Lean file](Pronic42.lean) verifies the witness, a lower bound on any solution, a necessary opening, the congruence classes and the identities used to update products. The exclusion of all smaller possibilities uses two independently implemented C searches. See [the records](results/answer42.json) and [the Lean audit](results/Pronic42.log).

## Reproduction

Use Python 3.10 or later in this directory. For a fresh computation use a 64-bit C11 compiler that supports unsigned 128-bit arithmetic and 32-bit unsigned int.

~~~sh
python verify42.py
python verify42.py --test smoke --cc clang --build scratch
python verify42.py --test both --cc clang --build scratch
~~~

The default checks the product with arbitrary-precision integers, verifies the prefix ranks, reads the saved transcripts and checks every reported hit. It also tests all 234,357 integers in the winning cell directly in Python, without the congruence or suffix filters. This is a local check of the last cell only. The smoke test builds both programs and covers the last 32 groups containing the witness. The full test repeats both exclusions in their entirety, comparing normalized transcripts to the saved ones. Use a dedicated scratch directory. Each search uses a single thread, and a full reproduction can take several hours. The separate options are `--test forward` and `--test reverse`. The driver also accepts `--sysroot`.

## Coverage

Let $f(m)=m(m+1)$ and write $M$ for the root above. Since $f$ increases strictly, the first ten digits of any smaller solution must be 1 through 10 in that order. This opening is lexicographically least, and $f(M)$ has it. Taking the entire sorted digit string gives the lower bound $m\ge46113341807998380595668487183446$. Also $f(m)\equiv820\equiv0\pmod{41}$, so $m\bmod41$ is either 0 or 40.

Choose five more digits in order, without replacement, from 11 through 40. Call the resulting 15-place prefix a parent. Each parent has $25\cdot24=600$ possible 17-place prefixes, called cells. A cell with prefix $p$ covers the product interval $[pK,(p+1)K)$ where $K=42^{23}$. In lexicographic order the one-based rank of the winning parent is 2,649,956 and that of its cell is 1,589,973,014. To see the ranks, start at zero and for each digit multiply by the number of unused digits, add the index of the chosen digit in the sorted remaining list and remove it. Add one after the last digit.

| Traversal | Parents | Cells | Positions before congruence tests |
| --- | ---: | ---: | ---: |
| Increasing, trimmed | 2,649,956 | 1,589,973,014 | 263,622,724,977,825 |
| Decreasing, full cells | 2,649,956 | 1,589,973,600 | 372,620,719,752,064 |

The increasing scan checks every compatible root in the first successful cell, including both residue classes. The decreasing scan covers 586 additional cells, plus the previously trimmed edges of all cells. It finds the same integer and no other hit in that larger region.

## Increasing search

For a parent with product lower bound $L$, Python computes the first root $a=\lfloor(\lfloor\sqrt{4L-3}\rfloor+1)/2\rfloor$ and $r=f(a)-L$. Thus $0\le r<2a$. Set $A=2a+1$. At displacement $h$ the product relative to the parent is $r+h(A+h)$.

For appended digits $x,y$, put $t=42x+y$. The following two product digits are in 11 through 40. Even ignoring distinctness, their two-digit value is between 473 and 1720 inclusive. The interval therefore has safe lower and exclusive upper boundaries $C=(1764t+c)42^{21}$ with $c=473,1721$, respectively. For each boundary [search42.c](search42.c) finds the least $h$ meeting it. It verifies

$$
 0\le r+h(A+h)-C < A+2h-1 .
$$

For each of the two admissible classes take the least root of that class in the interval, then step by 41. Put $Q=42^5=130691232$. Since $Q\equiv1\pmod{41}$, the inverse of 41 modulo $Q$ is $Q-(Q-1)/41$. Index the step sequence by $j=m/41\bmod Q$ using that inverse. Enumerate the full period in advance and retain the 12,273,718 positions for which the five low product digits are distinct and in 11 through 40. Scan the appropriate slice, splitting at wraparound. Reject digits shared with the prefix, then test the remaining eighteen digits in six triples.

The total number of root positions in the two classes is 12,859,645,123,522. The index skips positions with invalid low digits, so most do not require explicit multiplication.

## Independent decreasing search

The Python generator uses subtree sizes to visit a prescribed range of parents in reverse. Split the zero-based parent ranks into $[0,1140048)$ and $[1140048,2649956)$. The split is exact and the second generator does not rely on the first generator's list. At the inclusive upper end $U$ of each parent, put $a=\lfloor(\lfloor\sqrt{4U+1}\rfloor-1)/2\rfloor$, $A=2a+1$ and $e=U-f(a)$. At downward displacement $h$ the distance below $U$ is $e+h(A-h)$.

For the pair $x,y$ put $n=1763-42x-y$. Locate the first $h$ reaching $nK$ and $(n+1)K$ in this distance. The program [replay42.c](replay42.c) uses division of $K$ by $A$, with quotient 234356 throughout the run. It checks the gap at each boundary against the previous step size $A-2h+1$. Each untrimmed cell spans 234356 or 234357 roots. The scan also verifies that the last included and first excluded roots straddle the correct cell edge.

Build a new low-digit index by appending all 42 possible digits $x$ at every position $j$, beginning with zero low places. For a partial root $b$ this uses

$$
 f(b+x42^j)=f(b)+42^j\left((2b+1)x+x^2 42^j\right).
$$

Reject only a forbidden or repeated low digit. All lifts are retained, including those sharing a factor with the base. Group the five-place survivors by their residue modulo 41 and their numerical range. On writing $m=uQ+v$ with $0\le v<Q$, the congruence becomes $u+v\equiv0,-1\pmod{41}$. The next five product digits are

$$
 \left(\left\lfloor\frac{v(v+1)}Q\right\rfloor+(2v+1)u\right)\bmod Q.
$$

After the first ten low digits and the 17-place prefix have been checked, the code tests the other thirteen digits from low to high. It reconstructs the ten low digits again for a surviving root. In all, 3,003,118,366 positions reached the thirteen-digit test.

## Integer arithmetic

The drivers compute the parent endpoints with exact Python integers. In C, $2^{106}\le A<2^{108}$ and $42^{25}/2^{106}<2^{29}$. The 23-digit cell width in product space is below $2^{125}$. The larger intermediate products for locating boundaries use unsigned arithmetic modulo $2^{128}$, followed by a check on a small exact difference.

In the increasing scan, $42^{21}$ is divisible by $2^{12}$. The trial quotient is the floor of $(C/4096-\lfloor r/4096\rfloor)/\lfloor A/4096\rfloor$. It differs from $(C-r)/A$ before flooring by less than $(1+2^{29})/2^{94}$. The trial displacement is therefore below $2^{30}$. The error after multiplying back is bounded in absolute value by $2A+2^{60}$, below $2^{110}$. This makes the sign unambiguous modulo $2^{128}$. The code corrects the trial and checks the final gap. For high triples, shifting numerator and denominator equally gives the true quotient or one more, since the quotient is below $42^3$ and every shifted denominator exceeds $10^{14}$. Exact multiplication corrects an overestimate.

For the decreasing scan write $K=cA+b$. The trial $h=nc+\lfloor(nb+A-e)/A\rfloor$ gives a linear gap in $[1,A]$ before subtracting $h^2$. Both $nb+A-e$ and the gap fit in 128 bits. If needed, advance by one and recheck the gap with the updated square. The displacement is below $2^{30}$, so the quadratic correction is smaller than one step. All width and gap checks are explicit. The count of unsigned 64-bit positions is below $2^{49}$ in each traversal.

This computation concerns a single term. No priority or official OEIS acceptance is claimed. Analysis, implementation and exposition by OpenAI Codex (GPT-6).
