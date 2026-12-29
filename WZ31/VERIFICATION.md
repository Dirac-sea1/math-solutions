# Locating the threshold by rational arithmetic

The [classification](PROOF.md) is analytic. The two programs below certify the additional decimal bounds. Each starts with the proposed rational endpoints and uses only Python's standard library. Both were tested with CPython 3.13.17 on Windows x64. From this directory run

~~~text
python -I -B -X utf8 verification/enclose.py
python -I -B -X utf8 verification/independent.py
~~~

A correct run exits with code zero. The first prints three PASS lines. The second prints integer bounds for five intervals in units of $10^{-38}$. Neither program searches a mesh, uses floating point or requires network access. No formal proof assistant is involved.

## Why the checks suffice

In the notation of the proof set

$$
\begin{aligned}
P &= 1.89934925527740357379, & R &= 1.89934925527740357380,\\
a &= 0.61847851934879655, & b &= 0.61847851934879656 .
\end{aligned}
$$

For every $p\in[P,R]$ the checks give $H_p(u^2)<0$ on $[a,b]$ and

$$
0<C_p(a)<10^{-18},\qquad -10^{-18}<C_p(b)<0.
$$

For example $H_p(u^2)\le R b^4-2(P-1)a^2+3(2-P)<0$. Since $C_p$ has opposite signs at the ends of the full interval (negative on the left, positive on the right), it has one zero in each of $(0,a)$, $(a,b)$ and $(b,1)$ and no others. Thus the only interior local minimum of $D_p$ lies in $(a,b)$. There $C_p$ decreases and $|D_p'|<10^{-18}$.

Both computations give

$$
D_P(a)>10^{-21},\qquad D_R(a)<-9\cdot10^{-22}.
$$

At $P$ the interior local minimum is positive because the possible drop from $a$ is less than $10^{-18}(b-a)=10^{-35}$. The other two stationary points are maxima. Since the boundary values are zero, $D_P>0$ on $(0,1)$. The negative value at $R$ proves failure there. Hence $P<p_\ast<R$ and $a<u_\ast<b$. Enclosing $L_p u$ over the same box gives the stated bounds for $x_\ast$.

## Integration from infinity

[enclose.py](verification/enclose.py) uses $z=(L_pv)^{-p}<1$ at the test points. Integrating the geometric expansion of the tail after scaling by $v$ gives

$$
D_p(u)=u-1+v\int_1^\infty\frac{z}{z+t^p}\,dt
=u-1+v\sum_{k=1}^\infty\frac{(-1)^{k-1}z^k}{pk-1}.
$$

The integrated series converges absolutely. The integral increases in $z$, so 70 terms at its lower bound and 71 at its upper bound enclose it by alternation.

Machin's identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ with alternating series bounds gives $\pi$. The decreasing function $\sin t/t$ at $t=\pi/p$ gives $1/L_p$ by another alternating series. For $w=1/(L_p v)$ the code checks $1/2<w<1$. It bounds $w^p$ by pairing the smaller base with the larger exponent and conversely. In the expansion of $(1-(1-w))^p$ all terms from degree two are positive with successive ratios below $1/2$. The omitted tail after degree 90 is smaller than the last retained term. Outward rounding uses a grid of spacing $10^{-32}$.

## Integration from zero

[independent.py](verification/independent.py) instead puts $Y=(L_pv)^p$ and $r=Y/(1+Y)$. Then $D_p(u)=u-vI_p(Y)$ with

$$
I_p(Y)=\int_0^1\frac{dt}{1+Yt^p}
=(1-r)\sum_{k=0}^\infty r^k\prod_{j=1}^k\frac{jp}{jp+1}.
$$

Expand in $r(1-t^p)$ and integrate each nonnegative term. The product equals $\int_0^1(1-t^p)^k\,dt$ by the beta integral, so the omitted sum including its prefactor is at most $r^{251}$ after index 250. The integral decreases in $Y$.

This check obtains $\pi$ from $6\arcsin(1/2)$ with a geometric tail bound $4/4^{70}$ after 70 terms. It uses cosine at $\pi/p-\pi/2$, then $x^p=x^2\exp(-(2-p)\log x)$ for $x=L_p v>1$. The logarithm series in $t=(x-1)/(x+1)$ has remainder at most $2t^{91}/(1-t^2)$ after 45 terms. Alternation bounds cosine and the exponential. The grid spacing is $10^{-38}$. Both programs round lower endpoints down and upper endpoints up using integer division.
