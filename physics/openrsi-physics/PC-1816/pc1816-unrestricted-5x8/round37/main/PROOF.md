# Middle range and common proof for the two lower ranges

**Theorem.** Let $u,v$ be the perpendicular repeated qutrit rays, each in two of Alice's four projective bases, and let $w$ complete the frame. Scale the Alice marginal $G$ to determinant 300 and denote its ordered eigenvalues by $L,M,H$. Suppose
$$
 |L-5|,\ |M-6|,\ |H-10|\le 1/20 .
$$
For unit top and middle eigenvectors $a,b$, put
$$
 s=1-|a_w|^2,\qquad Z=|b_w|^2,\qquad k=5s-Z .
$$
For $1/4\le k\le3/5$, a perfect quantum strategy implies a perfect classical strategy. This includes all complex choices of the four companion bases, any finite fifth Alice POVM, any finite family of finite Bob POVMs and pure or mixed shared states. The [low cover](../low/PROOF.md) proves the same for $0\le k\le1/4$ using the bounds below with different outer limits.

## Actual entries and coverage

The reference $k$ only determines the starting range. Reorder $u,v$ by their **actual** diagonals, and rephase so that
$$
 G=\begin{pmatrix} x&c&h\\\bar c&y&g\\ h&g&W\end{pmatrix},
 \qquad h,g\ge0,\qquad d=(x-y)/2\ge0.
$$
Zero couplings allow arbitrary phases. Set $T=H-L$, $R=H-M$, $\eta=M-L$, $A=L+M$ and $t=H-W$. The three weights at $w$ in increasing spectral order are $s-Z,Z,1-s$. Thus
$$
 4s\le k=5(s-Z)+4Z\le5s,\qquad
 t=T(s-Z)+RZ,\qquad (39/40)k\le t\le(41/40)k .
$$
Indeed $4.9\le T\le5.1$, $3.9\le R\le4.1$ and $0.9\le\eta\le1.1$. The variance at $w$ gives
$$
 \nu=h^2+g^2=T^2(s-Z)+R^2 Z-t^2=t(T-t)-\eta RZ,
 \qquad t(3.9-t)\le\nu\le t(5.1-t).
$$
The diagonal sum $x+y=A+t$ and $y\ge L$ give $d\le(\eta+t)/2$. These bounds give the domains checked by [spectra.py](../spectra.py).

| Reference range | Actual $t$ | Upper bound on $s$ | Upper bounds on $(h,g,d)$ |
|---|---|---|---|
| $[0,1/4]$ | $[0,41/160]$ | $1/16$ | $(1.115,1.115,0.680)$ |
| $[1/4,3/5]$ | $[39/160,123/200]$ | $3/20$ | $(1.661,1.661,0.858)$ |

All decimals here denote rationals. For each closed box let $v_0,V_0$ be the lower and upper corner sums for $\nu$. Both bounding quadratics increase throughout the domains. If the interval misses their combined range, the box is empty. Otherwise [chart.py](../chart.py) intersects the starting $t$ range with
$$
 \left[\frac{5.1}2-\sqrt{5.1^2/4-v_0},\
       \frac{3.9}2-\sqrt{\max(0,3.9^2/4-V_0)}\right].
$$
Write $t_-,t_+$ for the new endpoints (variables `k,K` inside the chart). Enclose $\nu$ again by intersecting with $[t_-(3.9-t_-),t_+(5.1-t_+)]$. Intersect each squared coupling with that interval minus the other squared coupling.

For $i=u,v$ respectively write $d_i=d,-d$, $h_i=h,g$ and $x_i=x,y$. The compression to $(i,w)$ has lower eigenvalue in $[L,M]$ and upper eigenvalue in $[M,H]$, with $W>M$. Evaluating its characteristic polynomial at $L,M,H$ yields
$$
 L+\frac{h_i^2}{T-t}\le x_i=\frac{A+t}2+d_i
 \le\min\left(M+\frac{h_i^2}{R-t},H-\frac{h_i^2}{t}\right).
$$
Use the last quotient only for $t>0$. For $t=0$ the couplings vanish and $x_i\le H$ suffices. These tests give the cuts
$$
\begin{aligned}
 d&\ge\max\left(\frac{h^2}{T-t}-\frac{\eta+t}2,
                 -\frac{\eta-t}2-\frac{g^2}{R-t}\right),\\
 d&\le\min\left(\frac{\eta+t}2-\frac{g^2}{T-t},
                 \frac{\eta-t}2+\frac{h^2}{R-t},
                 \frac{T+R-t}2-\frac{h^2}{t}\right).
\end{aligned}
$$
The verifier replaces each right-hand bound by its outward endpoint. The last upper bound uses $t_+$ in the denominator when positive, also valid at an actual $t=0$. Strictly reversed intervals certify emptiness. Comparing $\operatorname{tr}(G^2)$ in both frames and eliminating $\nu$ gives
$$
 |c|^2=(t-\eta)^2/4+\eta RZ-d^2\le(t+\eta)^2/4-d^2 ,
$$
since $RZ\le t$. Compute this before exchanging the two planes.

The first six columns of [cells.txt](cells.txt) give endpoint pairs in thousandths for $h,g,d$. The [common driver](../replay.py) adds the domain endpoints to all table cuts and checks containment or emptiness for each elementary product. In the middle range, 875 products lie in the 252 boxes and 280 more are impossible. In the low range 312 lie in the 116 boxes and 12 more are impossible. The seventh column selects the final projection. A swap sends $(h,g,d,c)$ to $(g,h,-d,\bar c)$. In what follows $d$ can be signed.

## Using the determinant to bound the second moments

Since $LMH=300$, write
$$
 A=\sqrt{1200/H+\eta^2},\qquad
 J=(L^2+M^2)/2=300/H+\eta^2/2,\qquad C=H+A/2 .
$$
For fixed $\eta$, $A,J$ decrease with $H$ and $C$ increases since $1-300/(H^2 A)>0$. All three increase with $\eta$. Thus the interval for $C$ keeps $H$ and $A$ at compatible endpoints. Intersect the direct bounds for $x_i$ with those from the compression.

For $j$ the other repeated coordinate, expansion gives
$$
\begin{aligned}
 U_i=(G^2)_{ii}&=x_i^2+h_i^2+|c|^2\\
 &=J+Lt+t^2/2+\eta RZ+(A+t)d_i+h_i^2\\
 &=J+Ht-t^2/2+(A+t)d_i-h_j^2 .
\end{aligned}
$$
Intersect all three enclosures. Use $0\le RZ\le t$ in the second line and signed products for $(A+t)d_i$. At $w$ use both $W^2+\nu$ and
$$
 H^2-(H+M)t\le(G^2)_{ww}\le H^2-(H+L)t .
$$
The latter endpoints increase with $H$ throughout the range.

For $\nu>0$ rotate the repeated coordinates to $(h,g)/\sqrt\nu,(g,-h)/\sqrt\nu$. In this frame
$$
 G=\begin{pmatrix} A+H-W-\xi&\bar z&\sqrt{\nu}\\
 z&\xi&0\\ \sqrt{\nu}&0&W\end{pmatrix}.
$$
Interlacing on the last two coordinates gives $\xi\in[L,M]$. Evaluate $\det(G-\xi I)$ and use $H-\xi\ge3.9$ to get
$$
 |z|^2=(\xi-L)(M-\xi)\frac{H-\xi}{W-\xi}
 \le B\left(\eta^2/4-(\xi-A/2)^2\right),\qquad
 B=\frac{3.9}{3.9-t_+}.
$$
Thus $(G^2)_{uw}=(A+H-\xi)h+zg$. Cauchy–Schwarz gives
$$
 |(G^2)_{iw}-C h_i|\le r_i:=\tfrac{\eta}2\sqrt{\nu+(B-1)h_j^2},\qquad
 |\Im(G^2)_{iw}|\le\tfrac{\eta}2\sqrt B\,h_j .
$$
At $\nu=0$ these are immediate. Intersect the real and imaginary bounds with those from $(G^2)_{uw}=(C-t/2+d)h+cg$ and its counterpart on the other plane. The estimates for the opposite coupling modulus use $C g+r_v$.

## Bounding the remaining entries

Put $S=\min(s_{\max},t_+/3.9)$. Every unit vector in the repeated plane has top weight at most $s\le S$. The compression of $G^2$ therefore lies between $L^2 I$ and $(M^2+(H^2-M^2)S)I$. Its off-diagonal modulus is at most half the spectral spread, by subtracting the midpoint scalar. Combine with multiplication to get
$$
 |(G^2)_{uv}|\le\min\left((A+t)|c|+hg,\ \frac{A\eta+S(H^2-M^2)}2\right).
$$
Similarly $N=\operatorname{adj}G=300G^{-1}$ compressed to that plane lies between $(LH(1-S)+LMS)I$ and $MH I$. Define
$$
 \Delta=N_{vv}=xW-h^2,\qquad m=N_{uv}=hg-Wc,\qquad n=-N_{vw}=xg-\bar c h .
$$
In addition to the direct bounds use
$$
 300\big((1-S)/M+S/H\big)\le\Delta\le300/L,\qquad
 |m|\le(H\eta+SLR)/2,\qquad
 \big||n|-Ag/2\big|\le r_v.
$$
The last follows by translating the disk for $(G^2)_{vw}$ using $-n=(G^2)_{vw}-(A+H)g$. These enclosures require no division by either coupling.

## Applying the bounds to all measurements

Suppose a perfect quantum strategy has no perfect classical strategy. Then every choice of one Alice outcome per setting must be excluded by some Bob setting. Refine the fifth POVM into effects $p_f ff^*$ with $\sum_f p_f ff^*=I$. For a Hermitian form $F$ having one negative eigenvalue, suppose each of the four old bases admits a ray on whose perpendicular $F$ compresses to a positive semidefinite matrix. If $T_F=\operatorname{tr}(GF)<0$, the [word determinant test](../../round33/schur/PROOF.md#the-same-fifth-outcome) gives
$$
 T_F(Gf)^*F(Gf)+300 f^*\operatorname{adj}(F)f\le0,\qquad
 T_F\operatorname{tr}(G^2F)\le-300\sigma_2(F).
$$
Here $\sigma_2$ sums the principal minors of order two, and the second inequality follows by summing the first. Scaling $G$ multiplies both sides of the underlying determinant condition by the same cube. The coefficient is $\det G=300$.

For an unoriented companion axis $A'$ on $(i,w)$, use the [Bloch convention](../../round34/moment/PROOF.md#necessary-tests-on-the-old-bases)
$$
 F(\ell,r)=
 \begin{pmatrix}-\ell_z-r&\ell_x+\mathrm i\ell_y\\
                 \ell_x-\mathrm i\ell_y&\ell_z-r\end{pmatrix},
 \qquad r\ge0.
$$
The condition $|\ell\cdot A'|\ge r$ permits selecting the mate of a vector with nonnegative expectation. Apply it simultaneously to both axes in the plane. When $\ell_z\ge r$ and $D_\ell=\|\ell\|^2-r^2>0$, extend by zero on the omitted coordinate $j$. Selecting $i$ in both remaining bases gives an ordinary form with $\sigma_2=-D_\ell$. Lower bounds on both negative traces with product strictly larger than $300D_\ell$ give a contradiction. For weak or vanishing traces the verifier can discard this candidate. In each local proof, reflection of the Bloch $y$ coordinate can make $\Im(G^2)_{iw}\ge0$. Undoing the reflection preserves the modulus of the local off-diagonal. The two forms are combined back in a common frame.

In 123 middle boxes, the last six columns vanish. Ordinary forms and their pointwise consequences suffice. In the other 129 and all 116 low boxes the columns give
$$
 (100\alpha_u,100Z_u,n_u,100\alpha_v,100Z_v,n_v)
$$
in the original order. In each plane subdivide its own coupling interval $[l,r]$ at $l+\lfloor j(r-l)/n_i\rfloor$ in thousandths. Each piece must be empty by the interval tests or pass its own sphere cover. This cover must give, for every pair of axes, an ordinary trace contradiction or a local form
$$
 L_i=\begin{pmatrix}\alpha_i&\zeta_i\\\bar\zeta_i&-1\end{pmatrix},
 \qquad |\zeta_i|\le Z_i.
$$
The bounds $\alpha_i,Z_i$ stay fixed across the pieces. The projection swap, if any, also exchanges these parameter pairs. Subsequent tests use the whole cell, including its lower bound on the opposite coupling.

The [joint form](../../round34/moment/PROOF.md#coupling-the-two-forms) has Schur complements that are positive multiples of the two $L_i$. This gives admissible choices in all four bases. The [joint trace rows](../traces.py) use the opposite cap with a fresh candidate in the retained plane, checking both negative traces and their product by [rational inequalities](../../round35/low/PROOF.md#additional-joint-trace-witnesses). A second use of the joint form combines both caps with **all equatorial directions of the opposite plane**. The [support proof](../strong/PROOF.md) derives and [checks](../strong/supports.py) inequalities
$$
 300|f_v|^2\ge\tau |(Gf)_w|^2-\kappa |(Gf)_u|^2
$$
for each fifth ray. They use one common lower bound valid at both endpoints of the trace multiplier. Which endpoint supplies the bound can vary with $f$.

### Projecting the fifth outcome

Let $N_f=|(Gf)_u|^2+|(Gf)_w|^2$. For $N_f>0$ let $P$ be the unit Bloch vector of this projected pair, with $w$ north. Each support gives an affine lower bound
$$
 (\tau-\kappa+(\tau+\kappa)P_z)/2\le 300|f_v|^2/N_f .
$$
Include zero and the ordinary rows $b(r-\ell\cdot P)/D_\ell$ for $0<b\le -T_F$. The determinant inequality gives these rows when $r-\ell\cdot P\ge0$, and zero suffices otherwise. For every remaining pair of old axis patches the verifier proves that a Hermitian $K$ on $(u,w)$, extended by zero, satisfies $\operatorname{tr}(G^2 K)>300$ and has expectation strictly below the maximum of the rows **everywhere** on the sphere. Multiplying by $p_f N_f$ and summing yields
$$
 300\ge\sum_{N_f>0}p_f\,300|f_v|^2
 > \sum_f p_f (Gf)^*K(Gf)=\operatorname{tr}(G^2K)>300 .
$$
Terms with zero projection contribute zero to the trace. Since $G$ is invertible and the POVM complete, some projection is nonzero. This contradiction finishes the proof.

## Exact replay

Run `python3 -B round37/main/verify.py` from the project directory. The [sphere checker](../cover.cpp) uses the [closed-patch argument](../../round35/main/PROOF.md#exact-replay) with maximum depth 11 per old axis and depth 8 on each fifth face. The old axes are unoriented and exchangeable within one plane, giving six unordered pairs of positive cube faces. The projected ray uses all six signed faces.

For a positive axis threshold the same sign must work at all corners of the patch. The signed dot product minus the threshold times the norm is concave on the unnormalized patch, so the corner tests suffice. Threshold zero is automatic. For the fifth ray, strict positivity of $c\|p\|+a\cdot p$ follows from the corners by concavity if $c\le0$. For $c>0$ replace $\|p\|$ by its linear lower bound from the direction of the sum of the corners, checking every sign before squaring. Every cached slope must pass the current trace test and the whole sphere test again. The `FAST` build changes the proposals. An uncovered pair at the depth limit fails.

The chart and the driver round bounds outward in millionths. The sphere checker floors coefficients at scale $2^{14}$, subtracting three units from the intercept of ordinary rows and one from axial rows to cover the slope errors. Integer corrections in both directions certify the square root used for adaptive thresholds. In these tests normals and corners have coordinates of modulus at most 2048. Dots have magnitude at most $3\cdot2048^2$, and the comparison of squared ratios uses signed 128-bit products. Larger trace-only normals have components bounded by $10^6$ and are squared in 128 bits.

For the row calculation the positive lower bound on the negative trace in millionths is at most $4096(8+3)10^6$ by the input guards. The largest numerator including the floor adjustment is bounded by
$$
 2^{14}\cdot4096\cdot11\cdot10^6\cdot2048+10^6\cdot3\cdot2048^2
 <1.52\cdot10^{18}.
$$
Thus signed 64-bit division suffices. After division and subtracting the candidate affine function, the coefficients have magnitude below $1.52\cdot10^{12}$. Fifth corners have components bounded by 256 and their sum by 1024 per component. Even the squared comparisons with that sum are below $5\cdot10^{36}$, within signed 128 bits. The trace sums use signed 64 bits. See also the [integer bounds](../../round35/qubit/PROOF.md#replay).
