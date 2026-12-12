# Closing the lower range with the actual displacement

Let $u,v$ be perpendicular rays, each used in two of Alice's four projective qutrit bases. Let $w$ complete the frame. The companion bases can be arbitrary complex bases. Allow a finite fifth Alice POVM and any finite family of finite Bob POVMs. Pure and mixed shared states are allowed. For positive definite Alice marginal $\rho_A$, write
$$
 G=(300/\det\rho_A)^{1/3}\rho_A,\qquad
 L\le M\le H\ \text{its eigenvalues},\qquad t=H-G_{ww}.
$$

**Theorem.** A perfect quantum strategy implies a perfect classical strategy whenever
$$
 9.42\le H\le10.05,\qquad 0\le\eta=M-L\le1.1,\qquad 0\le t\le0.60. \tag{1}
$$
All decimal bounds denote rationals. The [upper proof](../upper/PROOF.md) covers $t\ge0.58$ in the same spectral region.

The [Round 37 chart](../../round37/main/PROOF.md#actual-entries-and-coverage) started from a bound on each of three eigenvalues near $(5,6,10)$. Here the lower pair may coincide. We use two intervals of the **actual** displacement $t$, allow every gap from 0 to 1.1 throughout each cell, and recover the top weight bound from the variance. In particular the earlier bounds $1/16$ and $3/20$ on that weight are not assumed. The [Round 41 conditional inequalities](../../round41/main/PROOF.md#additional-bounds-conditional-on-the-retained-axes) allow sharper two-plane tests on selected pairs of axes.

## Marginal domain and coverage

Exchange the repeated rays so the larger diagonal comes first. Rephase them to put
$$
 G=\begin{pmatrix}x&c&h\\\bar c&y&g\\h&g&W\end{pmatrix},
 \quad h,g\ge0,\quad W=H-t,\quad d=(x-y)/2\ge0 .
$$
The phase of $c$ remains free. Let $A=L+M$, $T=H-L$, $R=H-M$. The determinant and trace give
$$
 A=\sqrt{1200/H+\eta^2},\quad L=(A-\eta)/2,\quad M=(A+\eta)/2,\quad x+y=A+t .
$$
On each height interval $[B_0,B_1]$ take the outward endpoint bounds $L_-,L_+,M_-,M_+$. Both eigenvalues decrease with $H$, while $L$ decreases and $M$ increases with $\eta$. Thus for $e=1.1$,
$$
 L_-= \frac{\sqrt{1200/B_1+e^2}-e}{2},\quad L_+=\sqrt{300/B_0},
 \qquad M_-=\sqrt{300/B_1},\quad M_+=\frac{\sqrt{1200/B_0+e^2}+e}{2}.
$$
The [chart](chart.py) rounds roots outwards in millionths using integer square roots. With $R_0=B_0-M_+$, $T_1=B_1-L_-$ it checks $2t_+<R_0<T_1$ for the displacement interval $[t_-,t_+]$. In particular $W>M$.

In the ordered eigenbasis write the weights of $w$ as $(s-Z,Z,1-s)$. Use any orthonormal pair in the lower eigenspace when $L=M$. Then
$$
 \begin{aligned}
 t&=T(s-Z)+RZ,\\
 \nu=h^2+g^2&=(G^2)_{ww}-W^2=t(T-t)-\eta RZ .
 \end{aligned}
$$
As $0\le RZ\le t$, it follows that
$$
 s\le t/R_0,\qquad t(R_0-t)\le\nu\le t(T_1-t),\qquad
 0\le d\le(\eta+t)/2 ,
$$
where the last bound uses $y\ge L$. Both parabolas increase on each of the following closed intervals.

| Band | $t$ | Outer bounds on $h,g$ | Outer bound on $d$ | Cells |
|---|---|---|---|---:|
| 0 | $[0,1/4]$ | $[0,1.115]$ | $[0,0.680]$ | 361 |
| 1 | $[1/4,3/5]$ | $[0,1.661]$ | $[0,0.858]$ | 790 |

The [verifier](verify.py) checks the outer bounds for every height interval it uses. Let $v,V$ be the sums of squares at the lower and upper coupling corners. Reject a box if $V<t_-(R_0-t_-)$ or $v>t_+(T_1-t_+)$. Otherwise intersect the band with
$$
 \left[T_1/2-\sqrt{T_1^2/4-v},\
 R_0/2-\sqrt{\max(0,R_0^2/4-V)}\right]
$$
to enclose $t$ by $[k,K]$. Intersect $[v,V]$ with $[k(R_0-k),K(T_1-K)]$, then bound each squared coupling by subtracting the interval for the other from the interval for $\nu$. Only strict separation justifies an empty box.

For $i=u,v$ take $(x_i,h_i,d_i)$ to be $(x,h,d)$ and $(y,g,-d)$ respectively. Interlacing on $(i,w)$ gives
$$
 L+\frac{h_i^2}{T-t}\le x_i=\frac{A+t}{2}+d_i
 \le\min\left(M+\frac{h_i^2}{R-t},H-\frac{h_i^2}{t}\right).
$$
Use both signs of $d_i$ to narrow $d$ and the first two diagonal bounds to enclose $x_i$. The last bound is used for $u$ with denominator $K$ only if $K>0$. At $t=0$ both couplings vanish and $x_i\le H$ suffices. Comparing traces of $G^2$ gives
$$
 |c|^2=(t-\eta)^2/4+\eta RZ-d^2\le(t+\eta)^2/4-d^2 .
$$
Compute this before exchanging the projection planes. The exact interval cuts in the two orientations are derived in [Round 37](../../round37/main/PROOF.md#actual-entries-and-coverage).

## Second moments and cofactors

The [disk and cofactor estimates](../../round41/main/PROOF.md#bounds-for-the-two-planes) use only the bounds just proved. Here are the substitutions for this range. Put $J=300/H+\eta^2/2$ and $C=H+A/2$. Both increase with $\eta$. At fixed $\eta$, $J$ decreases and $C$ increases with $H$ since $H^2 A>300$. For $j$ the other repeated coordinate, intersect the estimates from
$$
\begin{aligned}
 (G^2)_{ii}&=x_i^2+h_i^2+|c|^2\\
 &=J+Lt+t^2/2+\eta RZ+(A+t)d_i+h_i^2\\
 &=J+Ht-t^2/2+(A+t)d_i-h_j^2,\\
 (G^2)_{ww}&=W^2+\nu\in[H^2-(H+M)t,H^2-(H+L)t].
\end{aligned}
$$
Use $0\le RZ\le t$ in the second line and use the sign of $d_i$ in every product bound.

With $B=R_0/(R_0-K)$, the estimates on each companion plane are
$$
 |(G^2)_{iw}-C h_i|\le r_i=\frac{\eta}2\sqrt{\nu+(B-1)h_j^2},
 \qquad |\Im(G^2)_{iw}|\le\frac{\eta}2\sqrt B\,h_j.
$$
Indeed, when $\nu>0$ rotate the repeated plane into the coupling direction and its perpendicular. The perpendicular has diagonal $\xi\in[L,M]$ by interlacing with $W>M$. Evaluating the characteristic polynomial at $\xi$ bounds the squared mixing modulus by
$$
 (\xi-L)(M-\xi)\frac{H-\xi}{W-\xi}
 \le B\left(\eta^2/4-(\xi-A/2)^2\right).
$$
Rotate back and apply Cauchy–Schwarz. At $\eta=0$ the mixing entry vanishes. When $\nu=0$, both $(G^2)_{iw}$ vanish directly. Intersect the disks with the direct bounds from $(G^2)_{uw}=(C-t/2+d)h+cg$ and its counterpart for $v$.

Any unit vector in the repeated plane has squared overlap with the top eigenray at most $s\le S=K/R_0$. The [compression argument](../../round37/main/PROOF.md#bounding-the-remaining-entries) gives, in the chosen orientation,
$$
\begin{aligned}
 |(G^2)_{uv}|&\le [A\eta+S(H^2-M^2)]/2,\\
 300((1-S)/M+S/H)&\le xW-h^2\le300/L,\\
 |hg-Wc|&\le(H\eta+SLR)/2,\qquad
 \big||xg-\bar c h|-Ag/2\big|\le r_v .
\end{aligned}
$$
The last inequality uses $xg-\bar c h=(A+H)g-(G^2)_{vw}$. Intersect all of these with direct product estimates. In particular $xW-h^2>0$, so eliminating the opposite coordinate is valid. No division by $h$, $g$ or $\eta$ is needed.

## How the boxes rule out every measurement

Assume there is no perfect classical strategy. Then for every Alice word some Bob input must exclude the word, since otherwise Bob can choose a compatible output at each input. Its conditional matrices sum to $G$, and each annihilates a selected Alice ray. The condition persists on refining the fifth measurement as $\sum_f p_f ff^*=I$, for unit $f$ and positive weights.

Take a Hermitian $F$ with one negative eigenvalue that admits a choice from each old basis on whose perpendicular it is positive semidefinite. For $T_F=-\operatorname{tr}(GF)>0$ the [word test](../../round38/plane/PROOF.md#a-necessary-condition-at-each-fifth-outcome) gives
$$
 -T_F(Gf)^*F(Gf)+300 f^*\operatorname{adj}(F)f\le0,
 \qquad T_F[-\operatorname{tr}(G^2 F)]\le-300\sigma_2(F).
$$
The second inequality sums the first, with $\sigma_2$ the sum of principal minors of size two. Every form must obey the first inequality at the **same** $f$, even when the choices in the old bases differ.

Retain the plane $(u,w)$, exchanging labels first if indicated. The [ordinary tests](../../round41/main/PROOF.md#testing-one-fifth-outcome-in-both-planes) use a Hermitian block with diagonal $(-\ell_z-r,\ell_z-r)$ and upper off-diagonal $\ell_x+\mathrm i\ell_y$, extended by zero on $v$. Take $\ell_z\ge r\ge0$ and $\Delta=\|\ell\|^2-r^2>0$. Each Bloch axis $a$ of the two companion bases in this plane must satisfy $|\ell\cdot a|\ge r$ for the test to apply. Choose the mate of a vector with nonnegative expectation in each of those two bases. Select $u$ twice in the other bases. The sum test is violated if the product of the two negative traces exceeds $300\Delta$.

Write $(p,q,z)=Gf$, $N=|p|^2+|z|^2$. For $N>0$, put
$$
 P=N^{-1}(2\Re(\bar p z),-2\Im(\bar p z),|z|^2-|p|^2).
$$
The ratio $300|f_v|^2/N$ is bounded below by zero and by $b(r-\ell\cdot P)/\Delta$ for any $0<b\le T_F$. The checker also uses the [seven affine minorants](../../round39/main/PROOF.md#testing-the-companion-bases-and-fifth-measurement) from equatorial directions. Simultaneous conjugation of the axes, forms and outcomes permits $\Im(G^2)_{uw}\ge0$.

These one-plane tests suffice in 326 cells. In the remaining 825, first prove a trace contradiction or the existence of a local block on each plane,
$$
 L_i=\begin{pmatrix}\alpha_i&\zeta_i\\\bar\zeta_i&-1\end{pmatrix},
 \qquad |\zeta_i|\le Z_i .
$$
On both companion bases in that plane some vector must have nonnegative block expectation. The [joint Schur construction](../../round34/moment/PROOF.md#coupling-the-two-forms) then supplies a form admitting choices in all four old bases.

* The [joint trace calculation](../../round35/low/PROOF.md#additional-joint-trace-witnesses) combines the opposite bound with new local candidates on the retained plane. A candidate can exclude an axis pair only after both axes accept it.
* The [two-endpoint argument](../../round37/strong/PROOF.md) uses the two blocks and all equatorial directions in the opposite plane. It eliminates $q$ by the cofactor bounds. For every returned $(\kappa,\tau)$, [supports.py](../../round37/strong/supports.py) checks a positive definite quadratic at both endpoints of the trace multiplier. The resulting bound is
$$
 300|f_v|^2\ge \tau |z|^2-\kappa |p|^2,
 \qquad
 \frac{300|f_v|^2}{N}\ge \frac{\tau-\kappa+(\tau+\kappa)P_z}{2}.
$$
* In 621 cells the driver also tests twelve alternative retained-plane bounds $(\alpha_u,Z_u)$ while preserving the opposite-plane guarantee. Each candidate must pass the same two-endpoint calculation. The [conditional rule](../../round41/main/PROOF.md#additional-bounds-conditional-on-the-retained-axes) activates those rows only when a common integer direction yields an admissible block on **both** current patches. The signs at the two axes may differ. A successful match only permits those extra inequalities.

On each axis patch pair left after the trace tests, the checker certifies one Hermitian $K_*$ supported on $(u,w)$ with $\operatorname{tr}(G^2K_*)>300$. Its affine expectation lies strictly below the maximum of the applicable rows everywhere on the projected fifth sphere. Multiplying by $p_f N$ and summing contradicts completeness,
$$
 300\ge\sum_{N>0}300p_f|f_v|^2
 >\sum_f p_f(Gf)^* K_* (Gf)=\operatorname{tr}(G^2K_*)>300.
$$
A zero projection contributes zero to the trace, and at least one projection is nonzero by invertibility. This proves (1).

## Exact replay

Run `python3 -B round42/main/verify.py` from the project directory. The standalone option `--partition` checks only the marginal domains and coverage. The [table](cells.txt) has 17 integer columns.

| Columns | Meaning |
|---|---|
| 1 | Displacement band 0 or 1 |
| 2–9 | Lower and upper endpoints of $H,h,g,d$, in thousandths |
| 10 | 1 exchanges $u,v$ for projection, sending $(h,g,d,c)$ to $(g,h,-d,\bar c)$ |
| 11–16 | $(100\alpha_u,100Z_u,n_u,100\alpha_v,100Z_v,n_v)$ in the original order, all zero for a single plane |
| 17 | 1 enables the additional conditional tests |

The verifier inserts both outer endpoints on each coordinate and sweeps every closed product of consecutive cuts. Each product lies in an archived cell or fails the necessary interval bounds above. This includes all height boundaries and the shared face $t=1/4$.

| Band | Height intervals | Products covered | Products proved empty |
|---|---:|---:|---:|
| 0 | 6 | 2,384 | 208 |
| 1 | 5 | 4,334 | 1,441 |

The 3,086 local pieces subdivide each relevant coupling interval $[a,b]$ at $a+\lfloor j(b-a)/n_i\rfloor$ in table units. A piece must be empty by the same necessary bounds or pass the local proof with the advertised block. The final sphere checks always use the full cell.

The [Round 41 integer kernel](../../round41/main/cover.cpp) and its input guards are unchanged. The [caller](../../round41/main/verify.py) rounds lower and upper marginal bounds outwards to millionths. All optional correlation corrections are zero here. The two old axes are unoriented and interchangeable within a plane, so six unordered pairs of positive cube faces suffice. The fifth projection uses all six signed faces. Both old-axis thresholds and strict positivity on closed fifth patches use the [integer corner checks](../../round41/main/PROOF.md#summation-and-replay). The depth limits are 11 per old axis and 8 on the fifth sphere. An unresolved patch fails the replay. Floating point proposes witnesses, and acceptance uses rational or integer comparisons.
