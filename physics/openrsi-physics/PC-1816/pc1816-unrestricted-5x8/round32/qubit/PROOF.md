# Keeping each projected fifth outcome pure

For the perpendicular type-3 profile, **the closed band $3/4\le C\le33/40$ is excluded** at spectrum $(5,6,10)/21$, where $C$ is the squared overlap of the top eigenray with the common perpendicular. The argument allows any eigenbasis, any four complex companion bases, any finite fifth Alice POVM and any finite family of finite Bob POVMs. It applies to mixed states too. Two further exclusions reach into the remaining region. One applies when either repeated ray has squared overlap at least $9/100$ with the top eigenray. The other applies through $C=9/10$ if the middle eigenray has amplitude at most $1/100$ along $w$.

Use the notation of the [lower band](../structure/PROOF.md). The scaled marginal is $G=5I+5aa^*+bb^*$ with orthonormal top and middle eigenrays $a,b$. Relabel the repeated rays $u,v$ so that $R=|u^*a|^2\ge(1-C)/2$, where $C=|w^*a|^2$ for $w\perp u,v$. Write $P$ for projection onto $(u,w)$ and rephase to make $Pa=(\sqrt R,\sqrt C)$. The projection $P$ acts on the **image** $Gf$ of each fifth ray. This choice lets the fifth-outcome test work even when $G$ couples the plane to $v$.

## Pointwise and averaged tests

Use $H=n\cdot\sigma-tI$ on $P$ with north at $w$, extended by zero on $v$. Require $0\le t\le n_z$ and $\Delta=\|n\|^2-t^2>0$. Select $u$ twice. The compression on its perpendicular is positive semidefinite. In each of the two bases through $v$ with Bloch axis $A$, require $|n\cdot A|\ge t$ and select the companion whose orthogonal mate has nonnegative expectation. Its perpendicular also has positive semidefinite compression.

Refine the fifth measurement into rank-one effects $p_f ff^*$ with $\sum_f p_f ff^*=I$. For $T=\operatorname{tr}(GH)<0$ the [word determinant inequality](../../round23/planar/PROOF.md) requires
$$
 T(Gf)^*H(Gf)\le300\Delta |v^*f|^2
$$
at every outcome, since $\det G=300$. Summing with weights $p_f$ requires $TS\le300\Delta$, with $S=\operatorname{tr}(G^2H)$. The [lower-band estimates](../structure/PROOF.md) supply simultaneous lower bounds $T_*,S_*$ on $-T,-S$. A positive pair with $T_*S_*>300\Delta$ excludes immediately.

For a stronger test put $s_f=\|PGf\|^2$. For $s_f>0$, let $g=PGf/\sqrt{s_f}$ and write $gg^*=(I+F\cdot\sigma)/2$. Its Bloch vector has **unit length**. Whenever $T_*>0$,
$$
 B_f=\frac{300|v^*f|^2}{s_f}
 \ \ge\ \max\left(0,\frac{T_*}{\Delta}(t-n\cdot F)\right).
$$
For negative $t-n\cdot F$ this just uses $B_f\ge0$. All such affine lower bounds hold at once, since every witness can choose its own old word at this same fifth outcome.

Seek a planar form $K=mI+d\cdot\sigma$, zero on $v$, satisfying both
$$
 \operatorname{tr}(G^2K)>300,\qquad
 \max\left(0,\max_H\frac{T_*}{\Delta}(t-n\cdot F)\right)>m+d\cdot F
 \quad (\|F\|=1).
$$
Indeed, summing with weights $p_fs_f$ would give
$$
 300\ge\sum_{s_f>0}p_fs_f B_f
 >\sum_{s_f>0}p_fs_f g^*K g
 =\operatorname{tr}(G^2 K)>300.
$$
The first inequality accounts for possible zero projections. Completeness gives $\sum_{s_f>0}p_fs_f gg^*=PG^2P$, so the weighted ensemble is nonempty and the trace identity holds without any commutation assumption.

## Uniform estimates over the marginal

On $l\le C\le h$, let $r(C)=\max((1-C)/2,r_{\min})$ where $r_{\min}=0$ in the first three bands and $9/100$ in the next five. These latter bands require $R\ge9/100$, which implies $C\le91/100$. Each interval lies on one affine branch of $r$. Use $r_0=r(h)\le R\le1-l=r_1$ and $L=1-R-C\le 1-l-r(l)=L_*$. For $n=(x,y,z)$,
$$
 E=a^*Ha=(z-t)C-(z+t)R+2x\sqrt{RC}.
$$
For $x\le0$ maximize at $R=r(C)$ and either endpoint of $C$, by concavity of $\sqrt{C r(C)}$ on the band. For $x>0$ use $C=h$ and maximize the quadratic in $\sqrt R$ at the clamped vertex $x\sqrt h/(z+t)$. When $z+t=0$ bound $RC$ by $l(1-l)$. Throughout, $C\ge1/2$, so $C(1-C)$ decreases. In the affine lower bound below, the product $RC$ lies between $h(1-h)/2$ and $l(1-l)$ on the first three bands, and between $9l/100$ and $l(1-l)$ on the next five. Denote the resulting upper bound for $E$ by $E_*$. Put
$$
 M=\tfrac12\left(-2t-E_*+\sqrt{(2t+E_*)^2+4L_*\Delta}\right),
 \quad T_*=10t-5E_*-M,\quad S_*=50t-75E_*-11M .
$$
These follow by the largest eigenvalue of the compression to $a^\perp$ and the monotonicity established in the lower band.

For $K$ take $m\ge0$. Bound $J=a^*Ka=(m-d_z)R+(m+d_z)C+2d_x\sqrt{RC}$ below by $J_*$ using the signed endpoints term by term. If $m\ge\|d\|$, use $b^*Kb\ge0$. Otherwise the compression to $a^\perp$ has trace $2m-J$ and determinant $-L(\|d\|^2-m^2)$. Its smaller eigenvalue is
$$
 k(J,L)=\tfrac12\left(2m-J-\sqrt{(2m-J)^2+4L(\|d\|^2-m^2)}\right).
$$
It decreases weakly with $L$ and decreases by at most $\delta$ if $J$ increases by $\delta\ge0$, by the reverse triangle inequality. Thus $75J+11k(J,L)$ increases in $J$, giving
$$
 \operatorname{tr}(G^2 K)\ge50m+75J_*+11k(J_*,L_*).
$$
Use zero in place of $k$ in the positive semidefinite case. This controls every possible $b$, even when the worst eigenray for the mean differs from those for the individual supports.

## Using the middle eigenray

A separate cover applies when $s=1-C\in[1/10,7/40]$ and $Z=|b_w|^2\le1/10000$. It suffices to take $R\le9/100$. Let $q=R/s\in[1/2,9/10]$. In the frame where $a$ is nonnegative real, an orthonormal basis of $a^\perp$ is
$$
 (-\sqrt{1-q},\sqrt q,0),\qquad
 (-\sqrt{Cq},-\sqrt{C(1-q)},\sqrt s).
$$
The second coefficient of $b$ in this basis has squared modulus $Z/s$. Thus
$$
 \big||b_u|^2-(1-q)\big|\le Z/s+2\sqrt{Cq(1-q)Z/s}\le 0.001+0.030<0.032 .
$$
This time rephase to make $h_u=G_{uw}$ nonnegative real. Use the following bounds in place of the extremal eigenvalue estimates.
$$
\begin{aligned}
 G_{uu}&\ge6+(5s-1)q-0.032,&G_{ww}&\le10-5s+0.001,\\
 |(G^2)_{uu}-(36+(75s-11)q)|&\le0.352,&
 100-75s&\le(G^2)_{ww}\le100-75s+0.002,\\
 |h_u-5\sqrt{qs(1-s)}|&\le0.01,& |(G^2)_{uw}-15h_u|&\le0.04 .
\end{aligned}
$$
Indeed $G^2-15G$ has off-diagonal entry $-4b_u\bar b_w$ in the rephased frame. Bound these expressions on each rectangle by signed endpoints, using also $qs(1-s)\le(9/100)(1-s)$. For any planar form with off-diagonal entry $z$ the error on its pairing with $G^2$ from replacing that coupling by $15h_u$ is at most $0.08|z|$. These estimates yield lower bounds for both negative traces and for the mean $\operatorname{tr}(G^2K)$ by using the appropriate endpoints. The pointwise argument on the unit sphere is unchanged.

The $s$ cuts in thousandths are $100,110,125,150,175$ and the $q$ cuts are $500,550,650,750,900$. Three of the sixteen rectangles already have $sq\ge9/100$ everywhere. The other thirteen are checked in full with the stated $sq$ upper bound.

## Standalone replay

Run in this directory with a C++17 compiler supporting signed 128-bit integers.

```sh
c++ -std=c++17 -O3 verify.cpp -o /tmp/pc32qubit
/tmp/pc32qubit
```

The [verifier](verify.cpp) uses floating-point proposals for normals, slopes and initial square roots. All inclusion and exclusion decisions use integers. It checks every root against both adjacent squares. The marginal bounds use units $10^{-6}$ with $E_*,M$ rounded upward and $J_*,k$ downward. The affine coefficients use units $1/16384$. Each lower support is rounded down coordinatewise, with three extra units subtracted from the constant to cover signed vector errors on the unit sphere. The mean test and threshold tests recheck proposals after rounding.

For each old unoriented axis the three positive cube faces suffice. The checker covers all six unordered face pairs, including repetitions. For positive $t$ it verifies a fixed signed inequality $\pm n\cdot p\ge t\|p\|$ at the four raw corners of each patch. Convexity extends the test to every point after normalization. Threshold zero covers any axis. An unsuccessful pair is subdivided, or the replay fails at the depth limit.

The pure fifth sphere uses all six signed faces. On each patch the checker verifies one strict affine difference $c+e\cdot F>0$. For $c\le0$, the corner test $e\cdot p>-c\|p\|$ suffices by convexity. For $c>0$ let $j$ be the sum of the four raw corners. Each $p\cdot j>0$ as the fixed face coordinate contributes positively and neither varying coordinate crosses zero in the interior except on the initial face, where its sum is zero. The checker certifies the linear inequality $\|j\|e\cdot p+c\,p\cdot j>0$ at the corners and uses Cauchy–Schwarz throughout the patch. Both tests use squared comparisons after sign checks. All covers include their boundaries.

For arithmetic bounds, $|n_i|,t\le2048$, $\Delta\ge1$, $|E_*|<6200$ and $T_*<52000$. Hence scaled pointwise coefficients, even after subtracting the tested affine form, have magnitude below $1.8\times10^{12}$ (the slope is checked against $10^7$ in scaled units). The fifth-face corners have coordinates at most 256 in magnitude, so $|c\,p\cdot j|<1.5\times10^{18}$ fits signed 64-bit arithmetic. The squared comparisons including $\|j\|^2(e\cdot p)^2$ are below $10^{37}$ and use signed 128-bit arithmetic.

| Closed $C$ interval | Additional hypothesis | Certified axis pairs | Via the pure fifth test |
|---|---|---:|---:|
| $[3/4,39/50]$ | None | 5,805 | 1,748 |
| $[39/50,81/100]$ | None | 22,602 | 10,466 |
| $[81/100,33/40]$ | None | 74,535 | 44,319 |
| $[33/40,21/25]$ | $R\ge9/100$ | 33,621 | 18,067 |
| $[21/25,43/50]$ | $R\ge9/100$ | 24,459 | 11,606 |
| $[43/50,22/25]$ | $R\ge9/100$ | 18,753 | 8,123 |
| $[22/25,9/10]$ | $R\ge9/100$ | 13,557 | 5,337 |
| $[9/10,91/100]$ | $R\ge9/100$ | 7,917 | 2,612 |
| $[33/40,9/10]$ | Middle-ray test | 204,045 | 85,284 |
| **Total** | | **405,294** | **187,562** |

The counts describe one replay. Search proposals can change the subdivision across compilers. Success requires the entire closed domain to pass.
