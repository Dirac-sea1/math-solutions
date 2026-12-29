# Proof of the classification

We compare $\tan_p x/x$ with $\pi_p^2/(\pi_p^2-4x^2)$ by inverting the tangent and scaling $x$ to the unit interval. Increasing the parameter then moves the comparison in one direction at every fixed point. A quadratic polynomial controls the number of possible contacts.

## Normalization and inversion

For $p>1$ let $\sin_p$ be the inverse of $s\mapsto\int_0^s(1-t^p)^{-1/p}\,dt$ for $s\in[0,1]$. Substitution of $t^p$ as the variable and Euler's reflection formula give the endpoint

$$
L_p=\frac1p B(1/p,1-1/p)=\frac{\pi}{p\sin(\pi/p)}.
$$

Thus $\pi_p=2L_p$. In [§3.3 of Wang and Zhao](https://www.aimspress.com/aimspress-data/math/2024/7/PDF/math-09-07-960.pdf#page=12), the display for $\pi_p$ is missing a factor of two before the integral. The stated inverse range, the tangent singularity at $\pi_p/2$ and the printed closed form all give the convention above.

On $0<x<L_p$ we have $\cos_p x=(\sin_p x)'=(1-\sin_p^p x)^{1/p}$. Hence $T(x)=\tan_p x=\sin_p x/\cos_p x$ increases from zero to infinity, with $T'=1+T^p$. Write

$$
w_p(t)=\frac{1}{1+(L_p t)^p},\qquad A_p(s)=\int_0^s w_p(t)\,dt .
$$

Inverting $T$ gives $A_p(T(L_p u)/L_p)=u$ for $0<u<1$, and $A_p(\infty)=1$. Set

$$
v=\frac{u}{1-u^2},\qquad D_p(u)=u-A_p(v).
$$

Then $D_p$ extends continuously by $D_p(0)=D_p(1)=0$. At $x=L_p u$, the original left side minus the right side is $(h-v)/u$, where $h=T(L_p u)/L_p$. The identity

$$
D_p(u)=(h-v)\int_0^1 w_p\big(v+s(h-v)\big)\,ds
$$

exhibits $D_p$ as the original difference times a smooth positive factor in the interior. Hence signs and orders of vanishing agree.

## Ordering in the parameter

For $q>p>1$, the ratio $(L_qt)^q/(L_pt)^p$ increases strictly from zero to infinity. Thus $w_q-w_p$ is first positive and then negative, with just one sign change. Its total integral is zero, so its integral from zero to any finite positive point is strictly positive. Consequently $D_q(u)<D_p(u)$ for every $0<u<1$. Joint continuity in $(p,u)$ in the open domain follows from the finite integral.

## Shape in the spatial variable

Put $z=(L_pv)^{-p}$ and $C_p(u)=(3-u^2)v^2 z-1$. Using $v'=1+(3-u^2)v^2$ gives

$$
D_p'(u)=-\frac{C_p(u)}{1+z},\qquad
\frac{d}{du}\log(1+C_p(u))=
\frac{H_p(u^2)}{u(1-u^2)(3-u^2)},
$$

where

$$
\begin{aligned}
H_p(y)&=(2-p)(1+y)(3-y)-2y(1-y)\\
      &=p y^2-2(p-1)y+3(2-p).
\end{aligned}
$$

In particular $D_p'$ has at most three distinct zeros. Four would force three different roots of $H_p$ by Rolle's theorem applied to $\log(1+C_p)$.

For $p\ge 2$, the first expression gives $H_p(y)<0$ for $0<y<1$. Thus $C_p$ decreases strictly. It has a zero by Rolle's theorem applied to $D_p$, so $D_p$ first decreases and then increases. Its equal endpoint values imply $D_p<0$ throughout the interior.

For $1<p<2$ we have $1+C_p=(3-u^2)v^{2-p}/L_p^p$. This tends to zero on the left and infinity on the right. Thus $D_p>0$ near both endpoints. Moreover, if $1<p\le c=1+\sqrt{3}/2$, the discriminant $4(4(p-1)^2-3)$ of $H_p$ is nonpositive. Now $C_p$ increases strictly, even in the double-root case. Hence $D_p$ first increases and then decreases, and is positive throughout.

## The unique contact

For each $0<u<1$ there is a unique $r(u)\in(c,2)$ with $D_{r(u)}(u)=0$, by the opposite signs at $c$ and $2$ and strict parameter ordering. This root depends continuously on $u$ since the signs at any two parameters bracketing the root persist for nearby $u$.

For each fixed $p\in(c,2)$, positivity near both endpoints gives $r(u)>p$ there. Letting $p$ approach $2$ shows that $r$ extends continuously with $r(0)=r(1)=2$. It therefore attains a minimum $p_\ast$ in the interior, with $c<p_\ast<2$. Strict parameter ordering shows that $D_p>0$ throughout for $1<p<p_\ast$ and $D_{p_\ast}\ge 0$ with an interior zero $u_\ast$.

At $p=p_\ast$, the derivative vanishes at $u_\ast$ and, by Rolle's theorem, at a point on each side. A second interior zero would give two stationary minima. Those minima and the endpoints would force three more derivative zeros in the intervening intervals, contradicting the bound of three. Thus the contact is unique.

The three zeros of $D_p'$ are precisely the zeros of $C_p$. Between consecutive zeros of $C_p$ its derivative must vanish, accounting for both possible roots of $H_p$. Hence $C_p'(u_\ast)\ne 0$. The minimum has $D_p''(u_\ast)>0$, so the contact is quadratic.

Finally, for $p_\ast<p<2$ we have $D_p(u_\ast)<0$ and positivity near both endpoints. There are at least two interior zeros. Together with the endpoints they already force three distinct Rolle points, so there can be no further zero and neither crossing can be stationary. This also proves that $D_p(u)=C_p(u)=0$ has precisely the one solution specified in the [answer](README.md).
