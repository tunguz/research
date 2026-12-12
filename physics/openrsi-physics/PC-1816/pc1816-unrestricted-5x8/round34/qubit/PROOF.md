# Equal top weights with an arbitrary middle eigenray

For perpendicular type 3 at spectrum $(5,6,10)/21$, assume the top eigenray has equal squared overlaps $s/2$ with the repeated rays $u,v$. **Every $s\in[23/200,1/4]$ is excluded**, including both endpoints. Equivalently the top weight $C=1-s$ on the common perpendicular $w$ lies in the excluded interval $[3/4,177/200]$. The middle eigenray is unrestricted. The proof permits arbitrary complex companion pairs, a finite fifth Alice POVM, mixed shared states and any finite family of finite Bob POVMs.

This extends the [projected fifth test](../../round32/qubit/PROOF.md) by tracking the correlation between the middle eigenray's diagonal and off-diagonal contributions. Only the two companion pairs in one plane are needed.

## Pointwise obstruction

Use the scaled marginal $G=5I+5aa^*+bb^*$ with top and middle eigenrays $a,b$, so $\det G=300$. Exclusion of any Alice word requires a decomposition of $G$ into positive summands killing the respective selected rays. This follows by grouping conditional Bob outcomes according to a selected ray each annihilates. Refine the fifth setting into effects $p_f ff^*$, with unit rays $f$ and $\sum_f p_f ff^*=I$. A positive summand orthogonal to an original fifth effect kills every ray in its range.

Relabel $u,v$ so $|b_u|\ge |b_v|$. In the plane $P=(u,w)$ use
$$
 n\cdot\sigma=\begin{pmatrix}-z&x+iy\\x-iy&z\end{pmatrix},
 \qquad H=n\cdot\sigma-tI,\qquad 0\le t\le z,\qquad
 \Delta=\|n\|^2-t^2>0.
$$
All planar forms are extended by zero on $v$. Select $u$ twice. For each of the two companion axes $A$ in $P$, require $|n\cdot A|\ge t$ and select the ray whose mate has nonnegative expectation. This gives positive semidefinite compressions of $H$ on all four selected perpendiculars.

Write $T=-\operatorname{tr}(GH)$ and $S=-\operatorname{tr}(G^2H)$. For $T>0$, every fifth outcome must satisfy the [word determinant inequality](../../round23/planar/PROOF.md#disks-from-planar-forms)
$$
 -T(Gf)^*H(Gf)\le 300\Delta |v^*f|^2 .
$$
Indeed, after conjugating the positive decomposition by $G^{-1/2}$, the fifth summand is a positive contraction supported on $(G^{1/2}f)^\perp$. Its pairing with $D=G^{1/2}HG^{1/2}$ is at most $-T$. By interlacing, that two-dimensional compression of $D$ has at most one strictly negative eigenvalue, which must therefore be at most $-T$. The compression of $D+TI$ has nonpositive determinant. Since $\operatorname{tr}D=-T$, the adjugate satisfies $\operatorname{adj}(D+TI)=\operatorname{adj}D-TD$. Using $\operatorname{adj}H=-\Delta vv^*$ in the quadratic form of this adjugate on $G^{1/2}f$ gives the inequality.

Summing over $f$ with weights $p_f$ requires $TS\le300\Delta$. Positive lower bounds $T_*,S_*$ with product above this threshold certify exclusion immediately.

For the stronger test project onto $P$ and put $r_f=\|PGf\|^2$. For $r_f>0$, the normalized projected image has a unit Bloch vector $F$. Whenever $T_*>0$,
$$
 \frac{300 |v^*f|^2}{r_f}\ \ge\
 \max\left(0,\frac{T_*}{\Delta}(t-n\cdot F)\right).
$$
Take the maximum of these lower bounds for multiple forms, each free to choose its own old word. If this maximum exceeds $m+q\cdot F$ everywhere on the unit sphere, then summation with weights $p_f r_f$ gives
$$
 300>\operatorname{tr}(G^2 K),\qquad K=mI+q\cdot\sigma.
$$
This uses $\sum_f p_f(PGf)(PGf)^*=PG^2P$, a nonzero matrix. Dropping terms with $r_f=0$ can only decrease the left side before comparison. A certified lower bound $\operatorname{tr}(G^2 K)>300$ gives the contradiction.

## Correlated marginal bounds

After phase choices write
$$
 a=(\sqrt{s/2},\sqrt{s/2},\sqrt C),\qquad
 b=\sqrt\theta(-\sqrt{C/2},-\sqrt{C/2},\sqrt s)
   + e^{i\phi}\sqrt{1-\theta}(1,-1,0)/\sqrt2 .
$$
Here $\theta=|b_w|^2/s$ ranges over $[0,1]$. Write $d=(|b_u|^2-|b_v|^2)/2\ge0$, so $d=-\sqrt{C\theta(1-\theta)}\cos\phi$. The diagonal entries are
$$
\begin{aligned}
 G_{uu}&=11/2+s(5-\theta)/2+d,&
 G_{ww}&=10-s(5-\theta),\\
 (G^2)_{uu}&=61/2+s(75-11\theta)/2+11d,&
 (G^2)_{ww}&=100-s(75-11\theta).
\end{aligned}
$$
Put $g=\sqrt{sC/2}$ and $\kappa=\sqrt{s/(2C)}$. Before rephasing,
$$
 G_{uw}=\sqrt{s/2}(A+iI_0),\quad
 A=(5-\theta)\sqrt C-d/\sqrt C,\quad
 I_0^2=\theta(1-\theta)-d^2/C,\quad
 (G^2)_{uw}=11G_{uw}+20g .
$$
Rephase $u$ to make $G_{uw}=h$ real positive and conjugate all data if needed so $(G^2)_{uw}=j+i e$ with $e\ge0$. Thus
$$
 h=\sqrt{s/2}\sqrt{A^2+I_0^2},\qquad
 (j,e)=(11h,0)+20g(A,|I_0|)/\sqrt{A^2+I_0^2}.
$$

For a parameter box $s\in[l,r]$, $\theta\in[\alpha,\beta]$, let $f_0=\max_{\alpha\le x\le\beta}x(1-x)$ and choose $D_0\ge\sqrt{(1-l)f_0}$. Then $d=\lambda D_0$ for some $0\le\lambda\le1$. Use $A_0=(5-\beta)\sqrt{1-r}-\sqrt{f_0}>0$ as a lower bound on $A$. Both $g,\kappa$ increase with $s$ here, with endpoint subscripts $l,r$. Because $\sqrt{A^2+I_0^2}-A\le f_0/(2A_0)$, valid simultaneous bounds are
$$
\begin{aligned}
 h_0&=(5-\beta)g_l\le h+d\kappa\le (5-\alpha)g_r+\sqrt{r/2}\, f_0/(2A_0)=h_1,\\
 j_0&=11h_0+20g_l A_0/\sqrt{A_0^2+f_0}
 \le j+11d\kappa\le11h_1+20g_r=j_1,\\
 0&\le e\le 20g_r\sqrt{f_0}/A_0.
\end{aligned}
$$

The verifier first bounds the diagonal and real coupling entries with the $d$ terms removed, using the above intervals and the explicit diagonal formulas. It then restores their **common** dependence on $d$. For $T$ the resulting correction is
$$
 \lambda\left((z+t)D_0+2x D_0\kappa\right),
$$
and for $S$ it is eleven times this expression. For the mean $\operatorname{tr}(G^2K)$ the correction is
$$
 11\lambda\left((m-q_z)D_0-2q_x D_0\kappa\right).
$$
Take signed lower endpoints in the parentheses and then the minimum with zero. The imaginary contributions are $-2y e$ for $S$ and $2q_y e$ for the mean. These can be bounded independently. The resulting inequalities are uniform in all phases and imbalances.

## Exact replay

Run `python3 -B verify.py` in this directory with Python 3.9 or later and a C++17 compiler supporting signed 128-bit integers. Set `JOBS` to limit the default eight workers or `CXX` to choose the compiler. The [driver](verify.py) uses rational arithmetic, outward integer square roots in units of $10^{-12}$ and final directed interval endpoints in millionths. The [axis checker](../cover.cpp) generates normals and mean slopes using floating point. Every successful test is checked with integers.

For each old axis it suffices to use the three positive faces of a cube, normalized onto the sphere. The checker starts with all six unordered face pairs and subdivides one patch into four whenever needed. A positive threshold requires a single sign with $\pm n\cdot p\ge t\|p\|$ at all four raw corners of each patch. Convexity then gives the bound throughout. Threshold zero is automatic. An uncovered pair at the search limit fails the replay.

For the fifth sphere, use all six signed faces. The checker rounds each affine lower bound down componentwise to units of $1/16384$ and subtracts three additional units from the constant to cover signed vector errors. It rechecks the mean with the rounded slope and intercept. On every fifth patch it proves one strict difference $c+v'\cdot F>0$. If $c\le0$, check $v'\cdot p>-c\|p\|$ on raw corners and apply convexity. For $c>0$, let $j'$ be the sum of the raw corners. Each corner has $p\cdot j'>0$, since the fixed coordinate contributes positively and each varying coordinate stays on one side of zero unless its sum is zero. Check $\|j'\| v'\cdot p+c\,p\cdot j'>0$ at the corners and extend by linearity and Cauchy–Schwarz. All squared comparisons include sign checks.

The checker bounds $|n_i|,t\le2048$, $\Delta\ge1$, $T_*\le4096(7+2)$, and the scaled mean slopes by $10^7$. Hence the scaled affine differences have coefficients below $1.3\cdot10^{12}$ in magnitude. Fifth corners have coordinates bounded by $256$, giving $|c\,p\cdot j'|<1.1\cdot10^{18}$ within signed 64-bit range. Squared tests including $\|j'\|^2(v'\cdot p)^2$ are below $10^{37}$ and use signed 128-bit arithmetic.

| Closed $s$ band in thousandths | $\theta$ cuts in thousandths | Axis pairs | Via pure fifth test |
|---|---|---:|---:|
| 115–120 | 0, 600, 800, 950, 1000 | 270,126 | 124,013 |
| 120–130 | 0, 750, 1000 | 117,660 | 60,073 |
| 130–175 | 0, 1000 | 57,633 | 34,908 |
| 175–250 | 0, 1000 | 7,695 | 2,897 |
| **Total** | | **453,114** | **221,891** |

Counts are from one replay. Proposals and resulting subdivisions can vary across compilers. Acceptance requires complete coverage, including every boundary.
