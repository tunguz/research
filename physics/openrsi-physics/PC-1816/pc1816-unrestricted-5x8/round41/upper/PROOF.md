# A single companion plane down to displacement 0.55

In perpendicular type 3, Alice has two qutrit bases through each of the orthogonal rays $u,v$, with common perpendicular $w$. The bases can be complex. The fifth Alice measurement and any finite number of Bob measurements are arbitrary finite POVMs. The state can be pure or mixed with positive definite Alice marginal $\rho$. Normalize
$$
 G=(300/\det\rho)^{1/3}\rho,
 \qquad L\le M\le H\ \text{its eigenvalues},\qquad
 \eta=M-L,\qquad t=H-G_{ww}.
$$
A perfect quantum strategy implies a perfect classical strategy whenever
$$
 9.42\le H\le10.047,\qquad 0\le\eta\le0.646,\qquad t\ge0.55.
$$
All decimal endpoints are exact. The [Round 40 broad exclusion](../../round40/upper/PROOF.md) covers $t\ge0.75$. The argument below covers $0.55\le t\le0.75$ independently.

## Choosing a plane and enclosing its moments

Rephase the coordinates so that
$$
 G=\begin{pmatrix}x&c&h\\\bar c&y&g\\h&g&W\end{pmatrix},
 \qquad h,g\ge0,\quad W=H-t,\quad
 A=L+M=\sqrt{1200/H+\eta^2},\quad \nu=h^2+g^2.
$$
Exchange $u,v$ if necessary so that $h^2+\kappa x\ge g^2+\kappa y$, now with $\kappa=2.3$. This yields
$$
 d=x-(A+t)/2\ge(\nu-2h^2)/(2\kappa).
$$
The [verifier](verify.py) uses the [Round 39 three-variable bounds](../../round39/upper/PROOF.md#a-three-variable-cover) with gap cap $e=0.646$, omitting the population cuts. In brief, interlacing and the spectral variance inequalities give
$$
 t(H-M-t)\le\nu\le t(H-L-t),\qquad
 L+\frac{h^2}{H-L-t}\le x\le
 \min\left(M+\frac{h^2}{H-M-t},H-\frac{h^2}{t}\right).
$$
The driver checks $H-M>t$ and the global variance bound $h<1.8$. In each closed cell in $H,t,h$ use subscripts $-,+$ for lower and upper enclosures. Let
$$
 R=H_--M_+,\quad S=H_+-L_-,\quad
 v=\min\{t_-(R-t_-),t_+(R-t_+)\},\quad V=t_+(S-t_+).
$$
Here $M_+=(A_++e)/2$, $A_+=\sqrt{1200/H_-+e^2}$, $A_-=\sqrt{1200/H_+}$, $L_-=(\sqrt{1200/H_++e^2}-e)/2$. Concavity and $2t_+<S$ imply $v\le\nu\le V$. Intersect the squared coupling interval with
$$
 \frac{v+\kappa(A_-+t_--2M_+)}{2(1+\kappa/(R-t_+))}\le h^2\le V,
$$
where the lower cut follows by comparing the chosen-plane inequality to interlacing at $M$. Write $a$ for the resulting lower endpoint of $h^2$ and $h_-,h_+$ for the outward rounded square roots.

The [second-moment bounds](../../round39/upper/PROOF.md#second-moments-without-an-imbalance-grid) on $(G^2)_{ww}$ are unchanged. For $J=(G^2)_{uw}$, $B=R/(R-t_+)$ and $C=H+A/2$, the same disk gives
$$
 |J-Ch|\le r=\frac e2\sqrt{V+(B-1)(V-a)},\qquad
 |\Im J|\le\frac e2\sqrt{B(V-a)}.
$$
Also $J=(x+W)h+cg$, $|c|\le(e+t_+)/2$. Conjugation allows $\Im J\ge0$.

## Retaining the gap square

The trace and the difference of the anchor diagonals give
$$
 U=(G^2)_{uu}
 =300/H+\eta^2/2+Ht-t^2/2+h^2-\nu+(A+t)d.
$$
Substituting the choice of plane leaves a positive coefficient $(A+t)/(2\kappa)-1$ on $\nu$ and a negative one on $h^2$. Since $M\le M_+-(e-\eta)/2$, retain
$$
 \nu\ge v+t_-(e-\eta)/2.
$$
Thus, with $\delta=\min\{e,((A_-+t_-)/(2\kappa)-1)t_-/2\}$, we gain at least
$$
 \eta^2/2+\delta(e-\eta)
 =\delta(e-\delta/2)+(\eta-\delta)^2/2
 \ge \delta(e-\delta/2).
$$
This is positive even when the allowed interval includes $\eta=0$. Set $d_*=(v-2h_+^2)/(2\kappa)$ and $D_\pm=A_\pm+t_\pm$. The resulting lower bounds at the upper coupling endpoint are
$$
 x_*=D_-/2+d_*,\qquad
 U_*=\frac{300}{H_+}+H_-t_--t_-^2/2+h_+^2-v+
 \min(D_-d_*,D_+d_*)+\delta(e-\delta/2).
$$
The driver also uses the independent lower bounds $x\ge L_-+a/(S-t_-)$ and $U\ge x_-^2+a$. Only reversed intervals certify an empty cell.

## Using the same coupling in both moments

Set $s=h_+-h_-$ and $h=h_+-s\lambda$ for $0\le\lambda\le1$. Convexity gives
$$
 h^2\le h_+^2-(h_+^2-h_-^2)\lambda.
$$
For $p=(h_+^2-h_-^2)/\kappa$ this proves
$$
 x\ge x_*+p\lambda,\qquad
 U\ge U_*+(D_--\kappa)p\lambda.
$$
If the independent lower bound is larger at $\lambda=0$, use that constant throughout with zero slope, separately for $x$ and $U$. Denote the resulting slopes by $p_x,p_U$. The constant upper bound $U_+=x_+^2+h_+^2+(e+t_+)^2/4$ remains valid after adding the nonnegative $p_U\lambda$.

The [Round 39 kernel](../../round39/cover.cpp) uses affine lower and upper bounds on this common segment. If either slope is positive, the driver supplies
$$
 h_+-s\lambda\le h\le h_++s\lambda,\qquad
 C_-h_+-r-C_-s\lambda\le\Re J\le C_+h_++r-C_+s\lambda.
$$
The relaxed upper bound on $h$ allows the two signed correction inputs to be $-s,+s$. With both base coupling inputs set to $h_+$, the equatorial routine then uses $h_++\min(0,-s)=h_-$, which the driver verifies in integer units. The two corrections on $\Re J$ are $C_-s,C_+s$. For each linear expression in $x,h,U,\Re J$ the kernel picks the appropriate endpoints by coefficient sign, then minimizes the resulting affine function at $\lambda=0,1$. The driver rounds endpoints outwards in millionths. If both slopes vanish it instead supplies ordinary intervals, intersecting the disk with the direct bound on $\Re J$.

The [axis and fifth-outcome tests](../../round39/upper/PROOF.md#closed-axis-and-outcome-tests) now apply unchanged. The two bases in the selected plane determine an axis pair. Each closed axis patch pair is ruled out either by the summed determinant inequality or by a certificate on every projected fifth outcome, valid for the entire cell. No local caps or external rows are used. Floating point proposes witnesses and the [integer tests](../../round37/main/PROOF.md#exact-replay) check each one.

## Replay

From the project directory run `python3 -B round41/upper/verify.py` for the new closed band. Use `JOBS` to change the default five workers. For the range above the band follow the [Round 40 replay](../../round40/upper/PROOF.md#replay), including its Round 38 dependency.

The new grid uses six intervals in $H$, three in $t$, and twenty in $h$. Of 360 cells, 219 survive the interval cuts. A reference replay verified 7,126,608 axis patch pairs, including 3,744,701 using projected fifth outcomes, with greatest total axis depth 19. The patch counts can vary with the proposed directions.
