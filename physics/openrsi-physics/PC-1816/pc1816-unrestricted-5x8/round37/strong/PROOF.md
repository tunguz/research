# Equatorial tests and the two trace endpoints

This strengthens the [same-outcome bound](../../round34/moment/PROOF.md#same-outcome-bounds) used to cover the projected fifth sphere. It uses the same old-axis tests and joint matrix. The only spectral condition needed here is $G>0$ with $\det G=300$. The trace of $G$ can vary.

## Data and joint test

Choose phases to write
$$
 G=\begin{pmatrix}x&c&h\\ \bar c&y&g\\ h&g&W\end{pmatrix},
 \qquad h,g\ge0.
$$
Subscripts $-,+$ denote outward bounds, on moduli for complex quantities. The new input `g0` is $g_-$ in the **opposite** plane after the choice of projection side. Zero is always a valid fallback.

Use local forms $(a,\zeta)$ and $(b,\eta)$ with radii $|\zeta|\le z$, $|\eta|\le t$ as in the [joint construction](../../round34/moment/PROOF.md#coupling-the-two-forms). Define
$$
 A=a(1+t^2/b),\quad B=b(1+z^2/a),\quad
 D=1+|\zeta|^2/a+|\eta|^2/b,\quad D_*=1+z^2/a+t^2/b.
$$
For the joint matrix $H$ these give $H_{uu}\le A$, $H_{vv}\le B$. With $J=2(h_+z+g_+t+|c|_+zt)$ the checker requires
$$
 0<L_-=W_- -x_+ A-y_+ B-J\le-\operatorname{tr}(GH)\le
 L_+=W_+-x_-a-y_-b+J.
$$

In this notation the joint matrix and its scaled adjugate are
$$
 H=\begin{pmatrix}
 a(1+|\eta|^2/b)&-\zeta\bar\eta&\zeta\\
 -\bar\zeta\eta&b(1+|\zeta|^2/a)&\eta\\
 \bar\zeta&\bar\eta&-1
 \end{pmatrix},\qquad
 \frac{\operatorname{adj}H}{D}=\begin{pmatrix}
 -b&0&-b\zeta\\
 0&-a&-a\eta\\
 -b\bar\zeta&-a\bar\eta&ab
 \end{pmatrix}.
$$

For a fifth outcome $f$ write $Gf=(p,q,r)^T$ and $P=|p|$, $Q=|q|$, $R=|r|$, $Y=|f_v|$. The [word determinant test](../../round33/schur/PROOF.md#the-same-fifth-outcome) implies
$$
 \mathcal L(\lambda)=-(Gf)^*H(Gf)+\lambda f^*(\operatorname{adj}H/D)f\le0,
 \qquad \lambda=\frac{300D}{-\operatorname{tr}(GH)}
 \in[300/L_+,300D_*/L_-].
$$
With $H,f$ fixed, $\mathcal L$ is affine in $\lambda$. Thus for this outcome at least one of the two endpoint forms is nonpositive. The endpoint may vary with the outcome.

Put $d=xW-h^2$, $m=hg-Wc$ and $n=xg-\bar c h$. The first and third rows of $Gf$ give
$$
 f_u=(Wp+mf_v-hr)/d,\quad
 f_w=(-hp-\bar n f_v+xr)/d,\quad
 q=(-\bar m p+300 f_v+nr)/d .
$$
Use the bounds
$$
\begin{aligned}
 |f_u|&\le U=(W_+P+|m|_+Y+h_+R)/d_-,
 &|f_w|&\le V=(h_+P+|n|_+Y+x_+R)/d_-,\\
 |f_w|^2&\ge W_2=(x_-R/d_+)^2-2 x_+R(h_+P+|n|_+Y)/d_-^2,\\
 |q-nr/d|&\le Q_0=(|m|_+P+300Y)/d_-,
 &Q&\le Q_*=Q_0+|n|_+R/d_-.
\end{aligned}
$$

## All equatorial directions in the opposite plane

The ordinary matrix supported on $(v,w)$ with zero diagonal and off-diagonal $-e^{i\phi}$ works on every pair of axes, since its Bloch threshold is zero. It has trace pairing $-2g\cos\phi$ with $G$. For $g>0$ and $|\phi|<\pi/2$ the determinant test implies
$$
 300|f_u|^2\ge4g\cos\phi\,\Re(e^{i\phi}\bar q r)
 =2g\bigl[\Re(\bar q r)+\Re(e^{2i\phi}\bar q r)\bigr].
$$
Take the supremum over $\phi$. Even when the supremum is attained only at an endpoint, continuity gives
$$
 300|f_u|^2\ge 2g\bigl[\Re(\bar q r)+QR\bigr].
$$
This is also true when $g=0$.

By expanding $|q-nr/d|^2$ and using $n=xg-\bar c h$,
$$
 Q^2+2\rho QR\le S=Q_0^2+300x_+ U^2/d_--(|n|_-R/d_+)^2,
 \qquad \rho\le(xg-|c|h)/d .
$$
The code uses $(x_-g_--|c|_+h_+)/d_+$ for $\rho$ if the numerator is nonnegative and uses denominator $d_-$ otherwise.

A bound is needed for $B Q^2+2t(zP+R)Q$. Let $T=ztP+(t-B\rho)R$. For any $\theta>0$ this loss is at most
$$
 \begin{aligned}
 BS+2TQ
 &\le BS+\theta(Q+\rho R)^2+T^2/\theta-2\rho RT\\
 &\le (B+\theta)S+\theta\rho^2R^2+T^2/\theta-2\rho RT=:M .
 \end{aligned}
$$
There is no sign restriction on $T$ or $\rho$. The checker also tries the elementary estimate $M=B Q_*^2+2t(zP+R)Q_*$ (negative parameter) and the $\phi=0$ estimate (zero parameter). For the latter, replace only $Q_*^2$ by
$$
 Q_0^2+150 x_+U^2/d_-+2|c|_+h_+ Q_*R/d_--(|n|_-R/d_+)^2
$$
from $4g\Re(\bar q r)\le300|f_u|^2$.

## Certifying a common axial support

The displayed joint matrix and its adjugate now give, at each endpoint,
$$
 \mathcal L(\lambda)\ge
 R^2-A P^2-2zPR-M
 -\lambda\left[b U^2+aY^2+2V(bzU+atY)-ab W_2\right]
 =:L(P,Y,R).
$$
The lower bound $W_2$ may be negative. Keeping the whole bracket at the same endpoint preserves its positive contribution from $|f_w|^2$ even when the other terms are estimated at the larger multiplier.

[The checker](supports.py) recovers the symmetric matrix of this homogeneous quadratic by evaluating it at the three coordinate vectors and their pairwise sums. It rounds each entry down to a multiple of $2^{-24}$, giving a lower bound $\widetilde L$ since $P,Y,R\ge0$. For each slope $\kappa$ and trial multiplier $j/20>0$ it tests the leading principal minors of
$$
 300Y^2+\kappa P^2-\tau R^2+(j/20)\widetilde L(P,Y,R).
$$
After scaling by $s=20\cdot 2^{24}$, let $\Delta_2$ be the second leading minor and $\Delta_3$ the determinant before subtracting $\tau R^2$. If both leading minors are positive, the largest admissible hundredth is $\lfloor(100\Delta_3-1)/(s\Delta_2)\rfloor/100$. The subtraction of one makes the determinant strictly positive.

The two endpoint searches can choose different $\theta$ and $j$. For each common slope retain the smaller positive $\tau$ of the two results. Whichever endpoint has $\mathcal L(\lambda)\le0$ then yields
$$
 300|f_v|^2\ge\tau |r|^2-\kappa |p|^2 .
$$
These rows can go directly into the [projected sphere cover](../../round34/moment/PROOF.md#final-sphere-cover-and-replay). The argument includes vanishing components of $f$ and uses no grid of fifth outcomes.
