# Decimal squares with no digit below six

For [OEIS A379603](https://oeis.org/A379603), let $a(d)$ be the greatest $d$-digit integer whose square uses only 6, 7, 8 and 9. Two independent exhaustive searches verify

$$
a(2n+1)=10\left(100^n-\frac{5\cdot10^n+1}{3}\right)+6
\quad\text{for } 5\le n\le62 .
$$

This covers **all 58 odd lengths from 11 through 125**. The table [values.tsv](values.tsv) gives every maximum, its square and its distance below the next power of ten. Read [DecimalSquares.pdf](DecimalSquares.pdf) for a concise proof of the finite computation. The result leaves the general odd-length conjecture open.

The [Lean theorems](DecimalWindows.lean) check the arithmetic reduction, the five possible quotients in the first method, and the bounds behind both prefix tests. The finite enumerations use C11 and are outside the Lean proof. See [the axiom audit](DecimalWindows.log).

## A uniform gap, with no upper limit on the length

Write $W=n+2$, $M=10^{2n+1}$, $S=10^W$ and $x_0=M-(S-16)/6$. For **every** $n\ge 5$, the only integer whose square uses nothing but digits 6 through 9 in the following interval of roots is $x_0$.

$
M-\frac S2 \ \le x \le \ x_0+\frac{11S}{2000}.
$

For instance at 11 digits the proposed value is 99,998,333,336. No improvement by 55,000 or less is possible. Finding the maximum still requires ruling out values farther to the right.

[DecimalGap.lean](DecimalGap.lean) checks this directly, without the C programs. The theorem `shape` proves the length and formula, `qualified` proves the square's digits, and `gap` proves uniqueness in the displayed interval. See the [axiom audit](DecimalGap.log).

For a proof, put $y=M-x$, $q=\lfloor y^2/M\rfloor$, $A=2y-q-1$ and $D=(S-1)/3-A$. The upper $d=2n+1$ digits of $x^2$ are the nine's complement of $A$. Since $A<S$, the two numbers $A,D$ use only digits 0 through 3. Write $r=2y/S$ and $g=y^2/M=250r^2$. The first $d$ fractional digits of $g$ must be in 6 through 9, padded with zeros. The relations $6y+3D=S+3q+2$ and $q\le250$ yield $0.322332\le r\le0.333360$ in the interval, so $q\le27$.

- If $D<100$ then $D\le33$ and $q=27$. Thus $6y=S+83-3D$. Testing the sixteen two-place words against $S\equiv4000\pmod{6000}$ and the last three digits of $y^2$ gives only $D=33$. This means $x=x_0$. Its square has the runs of digits $9,6,9,7,6,8,9,6$ of lengths $n-1,n,2,n-2,1,n,1,1$, respectively.
- If $S/100\le D<11S/1000$, then $D\le31S/3000$ by its digits. This forces $26.0\le g<26.2$. For $D\ge11S/1000$ one gets $25.974\le g<25.976$. Each interval forces a forbidden digit.
- Otherwise $100\le D<S/100$. Choose the power of ten $T$ with $T\le D<10T$ and put $Z=S/(100T)$, $s=S-6y$. We have $3D<10T$ and $2.17T\le s<10T$. Hence

$
\frac{53}{45}<Z\left(\frac{250}{9}-g\right)=\frac{5s}{18T}\left(1+\frac{6y}{S}\right)<\frac{50}{9}.
$

Write $Z=9u+1$. Then $22.2<Zg-250u<26.6$. The units and tenths digits cannot both be 6 or higher. Both lie among the prescribed fractional digits of $g$, which gives the contradiction.

## Reproduction

Run these commands from this directory with Python 3.10 or later.

```sh
python verify.py
python verify.py --test both --cc clang --build scratch
```

The first command checks exact decimal products, the table of leading pairs, stored transcripts, both positive controls and a comparison of the complete hit lists. The file `SHA256SUMS` lists the hashes of the other files in this directory. The second recompiles [overlap.c](overlap.c) and [mirror.c](mirror.c), repeats both exclusions from scratch, and requires identical transcripts after newline normalization. The optional `--sysroot` argument is useful with a portable Clang toolchain. Use a dedicated scratch directory. Both programs are single-threaded. A full run takes several minutes, with the larger program using about 210 MiB of fixed tables. Use a 64-bit compiler with unsigned 128-bit arithmetic and 32-bit unsigned int.

Both standalone Lean files were checked with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Run `lake env lean /absolute/path/to/DecimalWindows.lean` in a matching Mathlib project. Repeat with `DecimalGap.lean` to check the uniform theorem.

## Proof of finite coverage

Let $W=n+2$, $d=2W-3$, $M=10^d$ and $S=10^W$. A candidate $x$ at least as large as the proposed maximum has $y=M-x$ between 1 and $(50\cdot10^n-8)/3$. In particular $6y<S$ and $S^2=1000M$. Write $y^2=qM+R$ with $0\le R<M$. Necessarily $0\le q\le27$. Now put $A=2y-q-1$, so

$$
x^2=(M-1-A)M+R.
$$

Since $q<y$ and $A<S/3$, the upper block of $x^2$ has exactly $d$ digits. Its digits are all at least 6 precisely when the $W$-digit word for $A$ (with zeros on the left as needed) uses only 0, 1, 2 and 3. The lower $d$ digits must all be at least 6, including any leading positions of $R$.

Both programs search a superset of the possible improvements and include equality. They separately reconstruct the proposed value at every width. No smaller gap $y$ occurs.

### Method 1, growing the complement

Choose a prefix $X$ of $A$ of length $i$, starting at $i=2$. Use $p=10^i$, $H=10^{W-i}$, and $2y=XH+c$. The unfilled digits contribute at most $(H-1)/3$ to $A$. When at least four positions are unfilled we have $0\le c\le 0.36H$. The two short control cases also satisfy this inequality by their smaller quotients.

Let $v$ be the quotient and the first $i-2$ decimal digits after it in $y^2/M$. Since the following two digits must both be at least 6, the normalized square $250(X+c/H)^2$ lies in the interval $[100pv+66p,100pv+100p)$. The change from $250X^2$ to this square is at most $180X+33$. As $3X\le p$ and $p\ge100$, this correction is strictly below $66p$. Therefore

$$
R_i=250X^2-100pv,\qquad 0\le R_i<100p,\qquad R_i+180X+33\ge66p.
$$

The test fixes $v$ uniquely. At two digits this leaves exactly the pairs $(q,X)=(2,10),(3,12),(22,30),(25,32),(27,33)$. Appending the next digit $a$ to the prefix and the next digit $e$ to $v$ changes $R_i$ to $100R_i+5000Xa+250a^2-1000pe$. The program keeps all possible continuations, recording the prefix by its last few digits.

Independently start at the units end of $A$. For an $i$-digit suffix $B$, set $u=(B+q+1)/2$. A valid suffix makes $u$ integral. Check three places directly. Appending digit $a$ to the left adds $5a10^{i-1}$ to $u$. With $C=\lfloor u^2/10^i\rfloor$, the next square digit is $(C+au)\bmod 10$ for $i\ge3$. The next carry is $\lfloor(C+au+25a^2 10^{i-2})/10\rfloor$.

For the longest widths the high part has 35 digits and the low part has $W-25$ digits. They overlap in ten positions. All pairs agreeing at the overlap are candidates. Denote the 25 non-overlapping high digits by $D$. For $i\ge11$ the next nine square digits are $(C+uD)\bmod 10^9$. A final test squares the full $y$ in nine-digit limbs and checks $q$ and all $d$ digits of the remainder.

### Method 2, growing the root gap

Grow $y$ directly. For an $i$-place prefix $X$ with $p=10^i$ and at least two places left, the corresponding prefix of $A$ has the form $2X+s$ for a carry $s\in\{-1,0,1\}$. Start with the set containing carry 0. To append a digit $a$ of $y$, keep every carry $t$ for which $2a+t=10s+b$ for some old carry $s$ and $b\in\{0,1,2,3\}$. Such a digit lies in $\{0,1,2,5,6,7\}$. The six choices can be indexed without storing arbitrary decimal words.

This time the first three digits of $y$ form an integer at most 166. The code allows through 167. For $i\ge3$ the quotient and the first $i-3$ fractional digits of $y^2/M$ form a number $v$. Writing $y=XH+c$ with $0\le c<H$, the correction to $X^2$ is below $2X+1$. Since $X\le p/5$ for every tested prefix, $v=\lfloor X^2/p\rfloor$. The remainder $R_i=X^2-pv$ must satisfy $100(R_i+2X+1)\ge66p$. Each step computes the next remainder by appending a digit and expanding the square. This test recovers the same five quotients by prefix length five.

At the low end begin with two digits of $y$ and track the exact carry in $2y-q-1$. A digit $a$ added in place $i$ adds $a10^i$ to the partial root $u$. The next low digit of the square is $(C+2ua)\bmod10$, where $C$ is the current square carry. For the longest widths the two ends overlap in nine digits of $y$, with $D$ the preceding 26 digits. For $i\ge8$ test $(C+2uD)\bmod10^8$ before reconstructing the full square using four-digit limbs. Only the overlap on the digits of $y$ is required for the join. A mismatch of the auxiliary carries can only introduce extra candidates. The last test and the Python verifier independently check returned values.

### Audit

| Quantity over lengths 11 through 125 | Complement search | Root-gap search |
| --- | ---: | ---: |
| Joined prefix and suffix pairs | 6,440,837,286 | 30,518,249,955 |
| Full square tests | 1,699,063 | 20,118,734 |
| Hits | 58 | 58 |

The different tests and overlap widths explain the unequal counts. See [overlap.log](overlap.log) and [mirror.log](mirror.log). A line beginning with `count` gives the quotient, $W$, number of low prefixes, number of matched pairs, full tests and hits. An `index` line gives the quotient, prefix length, overlap length and number of high prefixes. A `hit` line stores the quotient, $W$ and $y$.

Two known shorter exceptions provide controls. The programs recover $y=5167$ at length 7 and $y=60563$ at length 9, each of which improves the proposed expression at that length. Every length in the main range has the expected positive example. This check detected a development error in which a two-digit quotient spanning a limb boundary was discarded. The released code tests both limbs, and the entire search was repeated after that correction.

The programs use no floating-point decisions. The largest high transition in the first search is below $1.51\cdot10^{38}$ and the largest low transition below $2.8\cdot10^{38}$. In the second search the intermediate linear carry expression is below $1.9\cdot10^{38}$ and the new carry is below $10^{38}$. All fit unsigned 128-bit integers. The first schoolbook product adds at most eight products of nine-digit limbs per diagonal. The second adds at most sixteen products of four-digit limbs. Capacities are checked before insertion.

## Earlier work and attribution

The original formula and small terms come from [Zhining Yang's OEIS entry](https://oeis.org/A379603). The [Left to Solve problem](https://lefttosolve.com/p/oeis-a379603) records Sai-yr's proof for even lengths and candidate admissibility in the odd case. [An earlier two-ended search by ordinarybob](https://lefttosolve.com/api/desk/board?problem=oeis-a379603.R1.H3.R1.H3) and [notes on the remaining step by manolosake](https://lefttosolve.com/api/desk/board?problem=oeis-a379603.R1.H3.R1.H3.R1.H2) informed the approach. The latter reports verification through odd length 75. The calculation here reproduces that range and adds 25 odd lengths, 77 through 125. No priority claim is made.

Proof, implementation and write-up by OpenAI Codex (GPT-6).
