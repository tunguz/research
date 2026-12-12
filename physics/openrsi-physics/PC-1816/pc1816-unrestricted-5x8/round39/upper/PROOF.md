# One companion plane at a large displacement of the top eigenvalue

In perpendicular type 3 the first four Alice measurements are projective qutrit bases through perpendicular rays $u,v$, twice each. Write $w$ for their common perpendicular. Allow any complex companion bases, any finite fifth Alice POVM, and any finite collection of finite Bob POVMs. The result covers pure and mixed shared states.

For a positive Alice marginal $\rho$ put $G=(300/\det\rho)^{1/3}\rho$ and denote its eigenvalues by $L\le M\le H$. A perfect quantum strategy implies a perfect classical strategy whenever
$$
 \boxed{H\le101/10,\qquad M-L\le11/10,\qquad t:=H-G_{ww}\ge3/4.}
$$
This includes $M=L$. The proof uses the population bound from [Round 38, plane, stage 0](../../round38/plane/PROOF.md#the-three-covers). It needs no conclusion from the other Round 39 covers.

## Choosing a plane

Suppose no perfect classical strategy exists. Rephase coordinates to write
$$
 G=\begin{pmatrix}x&c&h\\\bar c&y&g\\h&g&W\end{pmatrix},
 \qquad W=H-t,\qquad h,g\ge0.
$$
Put $A=L+M$, $\eta=M-L$, $\nu=h^2+g^2$, and $\kappa=27/10$. Exchange $u,v$ if needed to arrange
$$
 h^2+\kappa x\ge g^2+\kappa y .
$$
Since $x+y=A+t$, this gives
$$
 d:=x-(A+t)/2\ge(\nu-2h^2)/(2\kappa). \tag{1}
$$
Thus either a large population or a large coupling helps in the chosen plane. We will use the same inequality to control the second moment of $u$.

Round 38 gives $x,y<3W/4$. Therefore
$$
 A=\sqrt{1200/H+\eta^2},\qquad 5t<3H-2A\le3H-2\sqrt{1200/H}.
$$
The right side is increasing, so the verifier obtains $8.9<H\le10.1$ and $0.75\le t<1.70$. Since $L=(A-\eta)/2$ decreases with $H,\eta$, the spectral spread is below $5.2$. The variance $\nu=(G^2)_{ww}-W^2$ is at most $(H-L)^2/4$, hence $0\le h<2.6$.

## A three-variable cover

[The verifier](verify.py) uses the full product grid in $H,t,h$ given by `HIGH`, `TILT`, `COUPLING` in hundredths. All endpoints are included. In each cell use subscripts $-,+$ for lower and upper bounds. Let $e=11/10$ and take
$$
 A_-=\sqrt{1200/H_+},\qquad A_+=\sqrt{1200/H_-+e^2},\qquad
 M_+=(A_++e)/2,\qquad L_-=(\sqrt{1200/H_++e^2}-e)/2 .
$$
Reduce $t_+$ to at most $(3H_+-2A_-)/5$. Write $R=H_--M_+$ and $S=H_+-L_-$. The checker confirms $t_+<R$, $2t_+<S$ and $A_-+t_->2\kappa$ on the remaining cells. In particular $W>M$. A strictly reversed interval certifies emptiness.

The polynomial $(G-HI)(G-MI)$ is positive semidefinite and $(G-HI)(G-LI)$ is negative semidefinite. Their $ww$ entries give
$$
 t(H-M-t)\le\nu\le t(H-L-t).
$$
Consequently
$$
 \nu_-=\min\{t_-(R-t_-),t_+(R-t_+)\},\qquad
 \nu_+=t_+(S-t_+)
$$
are valid by concavity and monotonicity on the respective intervals. By interlacing, the characteristic polynomial of the compression to $(u,w)$ is nonnegative at $L,H$ and nonpositive at $M$. Hence
$$
 L+\frac{h^2}{H-L-t}\le x\le
 \min\left\{M+\frac{h^2}{H-M-t},\ H-\frac{h^2}{t}\right\}. \tag{2}
$$
Combining (1) with the upper bound at $M$ gives the cut
$$
 h^2\ge\frac{\nu_-+\kappa(A_-+t_--2M_+)}{2(1+\kappa/(R-t_+))}.
$$
Intersect the original squared coupling interval with this cut and $h^2\le\nu_+$. Denote its new endpoints by $a,b$. The code bounds $x$ using (1), (2), $x<3W/4$ and $x>A+t-3W/4$, always taking adverse endpoints. Also $g^2\le\nu_+-a$. The anchor block has trace $A+t$ and lower eigenvalue at least $L$, so $|c|\le(\eta+t)/2$.

## Second moments without an imbalance grid

In addition to $(G^2)_{uu}=x^2+h^2+|c|^2$, taking the trace and the difference of the two anchor diagonals gives
$$
 (G^2)_{uu}=\frac{L^2+M^2}{2}+Ht-t^2/2+h^2-\nu+(A+t)d .
$$
Use $(L^2+M^2)/2=300/H+\eta^2/2$ and insert (1). The coefficient of $\nu$ becomes $(A+t)/(2\kappa)-1>0$ and that of $h^2$ becomes $1-(A+t)/\kappa<0$. Thus with $d_*=(\nu_--2b)/(2\kappa)$ the additional lower bound is
$$
 \frac{300}{H_+}+H_-t_--t_-^2/2+b-\nu_-+
 \begin{cases}
 (A_-+t_-)d_* & d_*\ge0,\\
 (A_++t_+)d_* & d_*<0 .
 \end{cases}
$$
At $w$ intersect $W^2+\nu$ with the bounds $H^2-(H+M)t\le(G^2)_{ww}\le H^2-(H+L)t$, which follow from the variance inequalities.

For completeness, the [second-moment disk](../../round37/main/PROOF.md#using-the-determinant-to-bound-the-second-moments) follows by rotating the repeated plane to $(h,g)/\sqrt\nu,(g,-h)/\sqrt\nu$. Write $\xi$ for the second diagonal in the rotated frame, $z$ for entry $(2,1)$. The last two coordinates have diagonal compression with entries $\xi,W$, so $L\le\xi\le M$ by interlacing and $W>M$. Evaluating the characteristic polynomial at $\xi$ gives
$$
 |z|^2=(\xi-L)(M-\xi)\frac{H-\xi}{W-\xi}
 \le B\left(\eta^2/4-(\xi-A/2)^2\right),\qquad B=R/(R-t_+).
$$
Now $(G^2)_{uw}=(H+A-\xi)h+zg$. Cauchy–Schwarz yields
$$
 |(G^2)_{uw}-(H+A/2)h|\le(e/2)\sqrt{\nu_++(B-1)(\nu_+-a)},\qquad
 |\Im(G^2)_{uw}|\le(e/2)\sqrt{B(\nu_+-a)} .
$$
Intersect the real interval with the direct bound from $(G^2)_{uw}=(x+W)h+cg$. Conjugating the projected coordinates allows the imaginary part to be nonnegative, since the cover tests every complex axis and every projected ray.

## Closed axis and outcome tests

The [shared checker](../cover.cpp) receives outward bounds in millionths on $x,W,(G^2)_{uu},(G^2)_{ww},h,(G^2)_{uw}$. The driver uses no extra correlation corrections, local caps or external rows. For two old axes in $(u,w)$ its ordinary form is
$$
 F=\begin{pmatrix}-n_z-r&n_x+\mathrm i n_y\\n_x-\mathrm i n_y&n_z-r\end{pmatrix},
 \qquad 0\le r\le n_z,\qquad \Delta=\|n\|^2-r^2>0.
$$
Extend by zero on $v$. For both old axes $P$, $|n\cdot P|\ge r$ permits selecting the orthogonal mate of a companion with nonnegative expectation. Selecting $u$ in both remaining bases works since $F_{ww}\ge0$. When $T=-\operatorname{tr}(GF)>0$ the [word determinant test](../../round33/schur/PROOF.md#the-same-fifth-outcome) requires
$$
 -T(Gf)^*F(Gf)\le300\Delta |f_v|^2
$$
for each ray in a rank-one refinement of the fifth measurement. Summing with its weights gives $T[-\operatorname{tr}(G^2F)]\le300\Delta$. A strict violation using positive lower endpoints closes the axis pair.

Otherwise project $Gf$ onto $(u,w)$, with squared norm $N>0$ and unit Bloch vector $P$ with $w$ north. Lower bounds for $300|f_v|^2/N$ are zero, the ordinary rows $T_*(r-n\cdot P)/\Delta$ for $0<T_*\le T$, and the [equatorial bounds](../../round37/strong/PROOF.md#all-equatorial-directions-in-the-opposite-plane) from $h_-(P_x+\sqrt{P_x^2+P_y^2})$. The latter use linear minorants from unit directions $(5,0),(4,\pm3),(0,\pm5),(-3,\pm4)$ divided by five. A Hermitian $K$ on the plane, extended by zero, must have expectation strictly below the maximum of these rows on the entire sphere and satisfy $\operatorname{tr}(G^2K)>300$. Such a certificate gives a contradiction on multiplying by $N$ and summing with the fifth weights, since the right side sums to at most 300. Zero projections contribute zero to the trace.

The [integer cube-face rules](../../round37/main/PROOF.md#exact-replay) apply with axis depth 11 and projected depth 8. Equatorial rows lose two units at scale $2^{14}$ to compensate for flooring the two slopes. All arithmetic enclosures use fractions and outward integer square roots. Floating point proposes directions, thresholds and affine functions, each checked in integers. The relaxed lower guards on $W,(G^2)_{ww}$ leave the upper bounds on integer products unchanged.

## Replay

Run `python3 -B round39/upper/verify.py` from the project directory after the [Round 38 population verifier](../../round38/plane/verify.py). Set `JOBS` to select the worker count. The reference run checked 557 nonempty candidate cells and 3,662,763 axis patch pairs, including 1,570,010 using the projected outcome test. The greatest total axis depth was 17. Patch counts depend on the proposed directions.
