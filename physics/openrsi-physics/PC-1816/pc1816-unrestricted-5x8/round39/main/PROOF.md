# All marginal eigenbases near $(12,13,21)/46$

Let $u,v$ be perpendicular rays, each present in two of Alice's first four projective qutrit bases. The two bases through $u$ have arbitrary complex companion bases on $(v,w)$, and conversely for $v$, where $w$ completes the frame. Allow an arbitrary finite fifth Alice POVM and any finite collection of finite Bob POVMs. The shared state can be pure or mixed.

**Theorem.** Scale Alice's marginal to $G$ with determinant 300. Let $L,M,H$ be its ordered eigenvalues. A perfect quantum strategy implies a perfect classical strategy throughout
$$
 \boxed{5.36\le L\le5.46,\qquad 5.81\le M\le5.91,\qquad 9.42\le H\le9.52.}
 \tag{1}
$$
All decimal endpoints denote rationals. In particular (1) excludes $5\times8$ pseudo-telepathy. The [spectral test](../region.py) and [trace-one conversion](../README.md#trace-one-radius) include the requested spectrum and its closed radius $1/568$.

## Covering every eigenbasis

Suppose instead that no perfect classical strategy exists. Exchange $u,v$ to arrange $x\ge y$ and rephase the two couplings to obtain
$$
 G=\begin{pmatrix}x&c&h\\\bar c&y&g\\h&g&W\end{pmatrix},
 \qquad h,g\ge0,\qquad d=(x-y)/2.
$$
The phase of $c$ is unrestricted. The [Round 38 plane theorem, stage 0](../../round38/plane/PROOF.md#the-three-covers) gives $x,y<3W/4$. This is the only previous exclusion used in the main cover. Neither the [new population test](../point/PROOF.md) nor the [separate upper range](../upper/PROOF.md) is needed here.

Write $A=L+M$, $\eta=M-L$, $T=H-L$, $R=H-M$ and $t=H-W$. The determinant and trace give
$$
 A=\sqrt{1200/H+\eta^2},\qquad x+y=A+t,
 \qquad 0\le t<\frac{3H-2A}{5}\le\frac{3(9.52)-2(11.232671)}5<\frac{61}{50}.
$$
Consequently $W>M$. In the order of the three eigenvalues write the weights of $w$ as $(s-Z,Z,1-s)$. We have $3.51\le R\le3.71$, $3.96\le T\le4.16$, $0.35\le\eta\le0.55$, and
$$
 t=T(s-Z)+RZ,\qquad
 \nu=h^2+g^2=(G^2)_{ww}-W^2=t(T-t)-\eta RZ .
$$
Thus $s\le t/3.51$ and
$$
 t(3.51-t)\le\nu\le t(4.16-t),\qquad
 0\le d\le(\eta+t)/2
$$
where the last bound uses $y\ge L$. Both parabolas increase up to $61/50$. This proves the initial domain
$$
 (h,g,d)\in[0,1.9]^2\times[0,0.885]
$$
including all zero couplings, ties and alignments. The [driver](verify.py) checks the rational endpoint estimates. We work with the actual $t$ throughout, so no relation to an eigenbasis at the center of (1) is assumed.

## Enclosing a closed cell

The [chart](chart.py) uses the identities of [Round 37](../../round37/main/PROOF.md#actual-entries-and-coverage). Here are the bounds and the changes of range. If $v,V$ are the lower and upper corner sums for $\nu$, discard $v>(61/50)(4.16-61/50)$. Otherwise intersect $[0,61/50]$ with
$$
 \left[2.08-\sqrt{2.08^2-v},\
 1.755-\sqrt{\max(0,1.755^2-V)}\right].
$$
Call the resulting endpoints $k,K$. Intersect $\nu$ with $[k(3.51-k),K(4.16-K)]$ and each squared coupling with this interval minus the other squared coupling. A strictly reversed interval certifies emptiness.

For $i=u,v$ use $(x_i,h_i,d_i)=(x,h,d),(y,g,-d)$ respectively. Eigenvalue interlacing of the compression to $(i,w)$ gives
$$
 L+\frac{h_i^2}{T-t}\le x_i=\frac{A+t}{2}+d_i
 \le \min\left(M+\frac{h_i^2}{R-t},H-\frac{h_i^2}{t}\right).
$$
Omit the last quotient at $t=0$. Its outward use with denominator $K>0$ also works at zero since then $h_i=0$. Use both signs of the first two bounds, the last upper bound for $u$, and the population cut
$$
 d\le \frac34(9.52-k)-\frac{11.232671+k}{2}.
$$
From the trace of $G^2$,
$$
 |c|^2=(t-\eta)^2/4+\eta R Z-d^2\le(t+\eta)^2/4-d^2.
$$
Compute this bound before any swap. To project onto the other plane exchange $h,g$ and replace $(c,d)$ by $(\bar c,-d)$.

For reproducibility set $J=300/H+\eta^2/2$ and $C=H+A/2$. At fixed $\eta$, $A,J$ decrease with $H$ and $C$ increases since $H^2A>300$. All three increase with $\eta$. With $j$ the other repeated coordinate, the chart intersects the bounds from
$$
\begin{aligned}
 (G^2)_{ii}
 &=x_i^2+h_i^2+|c|^2\\
 &=J+Lt+t^2/2+\eta RZ+(A+t)d_i+h_i^2\\
 &=J+Ht-t^2/2+(A+t)d_i-h_j^2,\\
 (G^2)_{ww}&=W^2+\nu\in[H^2-(H+M)t,H^2-(H+L)t].
\end{aligned}
$$
Use $0\le RZ\le t$ and take the signed endpoints for $(A+t)d_i$. The final two endpoints increase with $H$.

For the off-diagonal entries use
$$
 B=\frac{3.51}{3.51-K},\qquad
 |(G^2)_{iw}-C h_i|\le r_i=\frac\eta2\sqrt{\nu+(B-1)h_j^2},\qquad
 |\Im(G^2)_{iw}|\le\frac\eta2\sqrt{B}\,h_j.
$$
Indeed, for $\nu>0$ rotate the repeated plane to the coupling direction and its perpendicular. The latter has diagonal $\xi\in[L,M]$ by interlacing with $W>M$. Its coupling $z$ to the first direction satisfies
$$
 |z|^2=(\xi-L)(M-\xi)\frac{H-\xi}{W-\xi}
 \le B\left(\eta^2/4-(\xi-A/2)^2\right)
$$
by evaluating the characteristic polynomial at $\xi$. Rotating back gives the two bounds by Cauchy–Schwarz, as in the [disk calculation](../../round37/main/PROOF.md#using-the-determinant-to-bound-the-second-moments). Both are immediate at $\nu=0$. Intersect with $(G^2)_{uw}=(C-t/2+d)h+cg$ and its counterpart on $(v,w)$.

Every vector of unit length in the repeated plane has top weight at most $S=K/3.51$. The [compression and cofactor bounds](../../round37/main/PROOF.md#bounding-the-remaining-entries) therefore apply with this $S$. In particular
$$
\begin{aligned}
 |(G^2)_{uv}|&\le [A\eta+S(H^2-M^2)]/2,\\
 300((1-S)/M+S/H)&\le xW-h^2\le 300/L,\\
 |hg-Wc|&\le (H\eta+SLR)/2,\qquad
 \big||xg-\bar c h|-Ag/2\big|\le r_v .
\end{aligned}
$$
Intersect these with direct triangle bounds. All square roots are enclosed by integer square roots on a grid of millionths, and the remaining chart operations use fractions.

## Testing the companion bases and fifth measurement

Refine the fifth POVM into effects $p_f ff^*$ with $\sum_f p_f ff^*=I$. If an Alice word survives every Bob input, selecting a compatible output separately at each input gives a perfect classical strategy. Otherwise the conditional matrices for an excluding Bob input sum to $G$ and can be grouped by the selected Alice ray they annihilate. Refinement preserves this necessary condition. Thus for a Hermitian form $F$ with one negative eigenvalue, admitting a choice in each old basis with $F$ positive semidefinite on the chosen perpendicular, the [word determinant test](../../round38/plane/PROOF.md#a-necessary-condition-at-each-fifth-outcome) gives, when $T_F=-\operatorname{tr}(GF)>0$,
$$
 -T_F(Gf)^*F(Gf)+300 f^*\operatorname{adj}(F)f\le0,\qquad
 T_F[-\operatorname{tr}(G^2F)]\le-300\sigma_2(F).
$$
The second inequality sums the first, and $\sigma_2$ denotes the sum of the principal minors of order two. Different forms may select different old outcomes, but each must work for the **same** $f$.

After the optional swap call the retained plane $(u,w)$. On it take
$$
 F=\begin{pmatrix}-\ell_z-r&\ell_x+\mathrm i\ell_y\\
                   \ell_x-\mathrm i\ell_y&\ell_z-r\end{pmatrix},
 \quad \ell_z\ge r\ge0,\qquad \Delta=\|\ell\|^2-r^2>0 .
$$
Extend by zero on $v$. Both unoriented companion axes in this plane must satisfy $|\ell\cdot a|\ge r$. This lets us select the mate of a vector with nonnegative expectation in each basis through $v$. Select $u$ in the two remaining bases. The summed contradiction is a product of two negative traces strictly exceeding $300\Delta$. For individual outcomes put
$$
 (p,q,z)=Gf,\qquad N=|p|^2+|z|^2,\qquad
 P=N^{-1}\big(2\Re(\bar p z),-2\Im(\bar p z),|z|^2-|p|^2\big)
$$
when $N>0$. Then $P$ lies on the unit sphere, and
$$
 \frac{300|f_v|^2}{N}\ge
 \max\big\{0,b(r-\ell\cdot P)/\Delta\big\},\qquad 0<b\le T_F .
$$
The sign of the imaginary coordinate can be reflected with the forms and axes, so the upper bound on $|\Im(G^2)_{uw}|$ suffices.

**Equatorial directions.** The [equatorial argument](../../round37/strong/PROOF.md#all-equatorial-directions-in-the-opposite-plane) applies directly on the retained plane. The zero-diagonal forms with off-diagonal $-e^{\mathrm i\phi}$ are available at every pair of axes. For $h>0$ and $|\phi|<\pi/2$ the individual bound is $300|f_v|^2\ge4h\cos\phi\,\Re(e^{\mathrm i\phi}\bar p z)$. The supremum, including endpoint limits, gives
$$
 \frac{300|f_v|^2}{N}\ge h\big(P_x+\sqrt{P_x^2+P_y^2}\big).
$$
The right side is nonnegative, also at $h=0$. With $h_-$ the directed lower bound on $h$, [cover.cpp](../cover.cpp) can therefore use all seven affine lower bounds
$$
 h_-\big((1+i/5)P_x+(j/5)P_y\big),\qquad
 (i,j)=(5,0),(4,\pm3),(0,\pm5),(-3,\pm4).
$$
The reflected directions are included. The code floors each coefficient at scale $2^{14}$ and subtracts two units from the intercept for the two possible slope errors. The new numerators are bounded by $2^{14}\cdot 3\cdot10^6\cdot10<2^{39}$.

**Coupling the planes.** For 90 boxes these one-plane tests suffice. For the other 58 boxes, prove in each plane an ordinary trace contradiction or a local form
$$
 L_i=\begin{pmatrix}\alpha_i&\zeta_i\\\bar\zeta_i&-1\end{pmatrix},\qquad
 |\zeta_i|\le Z_i
$$
admitting both axes. For each actual pair of planes without an immediate contradiction, the [joint form](../../round34/moment/PROOF.md#coupling-the-two-forms) has Schur complements proportional to these forms. This gives two additional tests.

* The [joint trace inequalities](../../round35/low/PROOF.md#additional-joint-trace-witnesses) combine the opposite bound with new local candidates on the retained plane. The [generator](../../round37/traces.py) verifies each candidate by rational arithmetic.
* The [two-endpoint proof](../../round37/strong/PROOF.md) uses the joint form and the equatorial inequality on the **opposite** plane. After eliminating $q$ with the cofactor bounds, [supports.py](../../round37/strong/supports.py) checks positive definiteness at both endpoints of the trace multiplier. Each certified pair $(\kappa,\tau)$ gives $300|f_v|^2\ge\tau |z|^2-\kappa |p|^2$, hence another affine lower bound $(\tau-\kappa+(\tau+\kappa)P_z)/2$.

For each remaining pair of old axis patches the verifier constructs a Hermitian matrix $K_*$ on $(u,w)$, extended by zero, **fixed for the entire fifth sphere**. Its affine expectation lies strictly below the maximum of the applicable rows everywhere, while $\operatorname{tr}(G^2K_*)>300$. Multiplying by $p_f N$ and summing gives
$$
 300\ge\sum_{N>0}p_f\,300|f_v|^2>
 \sum_f p_f(Gf)^*K_*(Gf)=\operatorname{tr}(G^2K_*)>300 .
$$
A zero projection contributes zero to this trace. Invertibility and completeness guarantee a nonzero projection. This contradiction proves the claim.

## Exact replay

Run `python3 -B round39/main/verify.py` for this cover or [verify_all.sh](../verify_all.sh) for the complete chain including the population bound. The [table](cells.txt) has 148 rows. The first six columns give the lower and upper endpoints of $h,g,d$ in thousandths. The next column chooses the projection plane, with 1 denoting a swap. The remaining columns are zero for a single plane, or
$$
 (100\alpha_u,100Z_u,n_u,100\alpha_v,100Z_v,n_v)
$$
in the original order. The [replay routine](../../round37/replay.py) sweeps the product of all cuts including domain endpoints. Of the 572 elementary closed products, 364 lie in a table cell and the other 208 fail the necessary interval bounds. Each local test subdivides its own coupling interval $[l,r]$ in grid units at $l+\lfloor j(r-l)/n_i\rfloor$. Each piece must be empty by those same bounds or satisfy its entire local cover with the advertised cap. The final test always uses the whole cell.

The [sphere checker](../cover.cpp) uses the [Round 37 integer tests](../../round37/main/PROOF.md#exact-replay). The two axes are unoriented and interchangeable within a plane, giving six unordered pairs of positive cube faces. The fifth projection uses all six signed faces. For a positive axis threshold a common sign must work at all four corners of a patch. The signed dot product minus the threshold times the norm is concave before radial projection. For the fifth sphere the driver checks strict positivity of $b\|p\|+a\cdot p$ on each unnormalized patch. When $b\le0$ concavity suffices, and otherwise the checker replaces the norm by its linear lower bound in the center direction. The axes go to depth 11 apiece and the fifth patches to depth 8. An uncovered patch fails verification.

The input guards for the lower bounds on $W$ and $(G^2)_{ww}$ also accommodate the [wider upper range](../upper/PROOF.md). The integer product ceilings from Round 37 are unchanged. Suggestions for a separating plane may use floating point. Every accepted witness, including a reused slope, passes the trace and patch tests in integer arithmetic.
