# A one-plane exclusion for the full lower gap up to 1.1

Let $u,v$ be the perpendicular rays, each repeated in two of Alice's four projective qutrit bases, and let $w$ complete the frame. The companion bases may be complex. Allow an arbitrary finite fifth Alice POVM and any finite family of finite Bob POVMs. The state can be pure or mixed with positive definite Alice marginal $\rho$. Write
$$
G=(300/\det\rho)^{1/3}\rho,\qquad L\le M\le H\ \text{its eigenvalues},
\qquad \eta=M-L,\quad t=H-G_{ww}.
$$
A perfect quantum strategy implies a perfect classical strategy throughout
$$
\boxed{9.42\le H\le10.05,\qquad 0\le\eta\le1.1,\qquad t\ge0.58.}
$$
All endpoints are exact. The [Round 40 broad result](../../round40/upper/PROOF.md) covers $t\ge0.75$. The new verifier covers the closed interval $[0.58,0.75]$ independently. In particular it includes the repeated eigenvalue $L=M$.

## The two scalar lower bounds

The proof uses the [Round 41 one-plane method](../../round41/upper/PROOF.md), refining two bounds before testing the axes. Rephase to write
$$
G=\begin{pmatrix}x&c&h\\\bar c&y&g\\ h&g&W\end{pmatrix},
\qquad h,g\ge0,\qquad W=H-t,\qquad A=L+M=\sqrt{1200/H+\eta^2}.
$$
With $\kappa=2.3$, exchange $u,v$ to ensure $h^2+\kappa x\ge g^2+\kappa y$. Put $\nu=h^2+g^2$. Since $x+y=A+t$, the selected plane satisfies
$$
d=x-(A+t)/2\ge(\nu-2h^2)/(2\kappa).
$$
The variance bound $t(H-M-t)\le\nu\le t(H-L-t)$ gives $h<1.9$. Indeed $H-L$ is largest at the upper endpoints of $H,\eta$, and the upper quadratic increases through $t=0.75$. The [driver](verify.py) checks these inequalities with rational bounds. Before taking outward square roots it intersects the coupling interval with the [interlacing cut](../../round41/upper/PROOF.md#choosing-a-plane-and-enclosing-its-moments) using the full gap cap $1.1$. Denote the resulting rounded endpoints by $h_-,h_+$.

The exact second moment satisfies
$$
U=(G^2)_{uu}=\frac{300}H+\frac{\eta^2}{2}+Ht-\frac{t^2}2+h^2-\nu+(A+t)d.
$$
After inserting the lower bound on $d$, the coefficient of $\nu$ is $(A+t)/(2\kappa)-1>0$ and that of $h^2$ is $1-(A+t)/\kappa<0$. Larger gaps increase $\eta^2/2$ but decrease the variance lower bound through $M$. The outer height cuts are $9.42,9.70,9.95,10.05$. Within each height interval, divide that interval and the full gap interval into ten equal parts each for this calculation alone.

Fix a closed subrectangle $H\in[B_0,B_1]$, $\eta\in[e,f]$ and a tilt interval $[t_-,t_+]$. Set
$$
a=\sqrt{1200/B_1+e^2},\quad b=\sqrt{1200/B_0+f^2},
\quad R'=B_0-(b+f)/2,\quad v'=t_-(R'-t_-).
$$
Here $a\le A\le b$, $R'\le H-M$, and $2t_+<R'$ ensures $\nu\ge v'$. Define
$$
d'=\frac{v'-2h_+^2}{2\kappa},\qquad
x'=\frac{a+t_-}{2}+d',
$$
$$
U'=\frac{300}{B_1}+\frac{e^2}{2}+B_0t_--\frac{t_-^2}{2}
+h_+^2-v'+\min\{(a+t_-)d',(b+t_+)d'\}.
$$
The signs above and monotonicity of $Ht-t^2/2$ justify the substitutions. Take $x_*,U_*$ to be the separate minima of $x',U'$ over all 100 subrectangles. Each axis test therefore covers its entire outer height interval and the full gap interval.

## Dependence on the coupling and the axis test

Write $h=h_+-(h_+-h_-)\lambda$ with $0\le\lambda\le1$. Convexity gives
$$
h^2\le h_+^2-(h_+^2-h_-^2)\lambda.
$$
Thus for $p=(h_+^2-h_-^2)/\kappa$ and a common lower bound $A_-$ on $A$, every subrectangle gives
$$
x\ge x_*+p\lambda,\qquad U\ge U_*+(A_-+t_--\kappa)p\lambda .
$$
If the independent interlacing or direct second-moment bound is larger at $\lambda=0$, use that constant with zero slope for the corresponding quantity. All remaining estimates are those in [Round 41](../../round41/upper/PROOF.md#using-the-same-coupling-in-both-moments), including the disk for $(G^2)_{uw}$, with the wider spectral limits. For nonzero slopes the driver explicitly checks that the kernel's equatorial minimum equals $h_-$.

The unchanged [Round 39 kernel](../../round39/cover.cpp) applies the [summed and projected determinant tests](../../round39/upper/PROOF.md#closed-axis-and-outcome-tests) on every closed axis patch pair in the selected plane. The driver uses exact fractions and bounds square roots by integer square roots at scale $10^6$. It sends outward rounded endpoints to the kernel. Floating point proposes witnesses and [integer inequalities](../../round37/main/PROOF.md#exact-replay) certify them.

## Replay

Run `python3 -B round42/upper/verify.py` from the project directory. The default five workers can be changed with `JOBS`. For $t\ge0.75$ follow the [Round 40 replay](../../round40/upper/PROOF.md#replay), including its Round 38 dependency.

The tilt cuts are $0.58,0.60,0.65,0.75$. The coupling mesh is $0.05$ through the first two intervals and $0.1$ on the last, with an extra cut at $0.625$ on the first interval. Of 288 cells, 209 survive interval checks and 162 of these use the common affine parameter. A reference replay certified 8,479,200 axis patch pairs, including 4,505,517 using projected fifth outcomes. The greatest total axis depth was 18. Patch counts may depend on the proposed witnesses.
