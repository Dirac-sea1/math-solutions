# The sharp threshold in the generalized Becker–Stark inequality

A solution to [Wang and Zhao, Problem 3.1, p. 19688](https://www.aimspress.com/aimspress-data/math/2024/7/PDF/math-09-07-960.pdf#page=12).

For real $p>1$, put $L_p=\pi_p/2=\pi/(p\sin(\pi/p))$. On $0<x<L_p$, compare

$$
\frac{\tan_p x}{x} \qquad\text{and}\qquad
\frac{\pi_p^2}{\pi_p^2-4x^2}.
$$

**Answer.** The left side is strictly smaller throughout the interval for **every** $p\ge 2$. For $1<p<2$ it is strictly larger throughout the interval **exactly when** $1<p<p_\ast$, where

$$
1.89934925527740357379 < p_\ast < 1.89934925527740357380.
$$

At $p=p_\ast$ the left side is larger except at a single point $x_\ast$ of quadratic contact. For $p_\ast<p<2$ there are two simple crossings. The left side is smaller between them and larger on the two outer intervals.

## Exact specification

Set $v=u/(1-u^2)$. The pair $(p_\ast,u_\ast)$ is the **unique** solution of this system with $1<p<2$ and $0<u<1$.

$$
\int_0^v \frac{dt}{1+(L_p t)^p}=u,
\qquad
(L_p v)^p=(3-u^2)v^2.
$$

The contact occurs at $x_\ast=L_{p_\ast}u_\ast$, with $1.0265402771452918<x_\ast<1.0265402771452919$.

[Proof](PROOF.md) · [Rational bounds and replay](VERIFICATION.md) · [Sources and credits](SOURCES.md)

The analytic proof settles both strict ranges without numerical assumptions. The computations locate the threshold and contact point. The upper range also follows from an intermediate step in [Bagul and Fande](https://arxiv.org/pdf/2403.09649v1#page=4). The separate absolute-monotonicity conjecture on p. 19687 is outside the question.
