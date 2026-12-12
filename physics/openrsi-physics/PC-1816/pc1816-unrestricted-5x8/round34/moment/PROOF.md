# Unequal companion planes at the same fifth outcome

Let the two repeated rays $u,v$ be perpendicular and let $w$ complete the frame. Alice has two bases through each repeated ray, with arbitrary complex companions, and a fifth finite POVM. The shared state can be mixed. Assume
$$
 G=21\rho_A=5I+5aa^*+bb^*,\qquad
 a=(\sqrt{s/2},\sqrt{s/2},\sqrt{1-s}),\qquad b\perp a,\quad \|b\|=1 .
$$
The phases of the three coordinates can always put the top eigenray of equal repeated-ray weights in this form. Write $k=5s-|b_w|^2=10-G_{ww}$. For **every** middle eigenray and
$$
 2/25\le k\le3/5,
$$
a perfect quantum strategy implies a perfect classical strategy, for any finite number of finite Bob measurements. The obstruction combines two local witnesses with different diagonals and radii, then uses the resulting constraints on each fifth outcome before summing over that measurement.

## A two-dimensional cover of the marginal parameters

The interval forces $s>0$. Put $t=|b_w|^2/s$, $o=t/(5-t)$ and $d=(|b_u|^2-|b_v|^2)/2$, swapping $u,v$ if necessary for $d\ge0$. Resolve $b$ along the two orthonormal rays
$$
 (1,-1,0)/\sqrt2,\qquad
 (\sqrt{(1-s)/2},\sqrt{(1-s)/2},-\sqrt s).
$$
Their weights are $1-t,t$, hence $0\le o\le1/4$, $s=k(1+o)/5$ and $d^2\le (1-s)t(1-t)\le1/4$. We cover $k,d$ by 49 closed rectangles in [verify.py](verify.py). Every rectangle allows the full range of $o$.

For the following identities rephase $u,v$ to make $G_{uw}=h$ and $G_{vw}=g$ positive real. Use
$$
 G=\begin{pmatrix} x&c&h\\ \bar c&y&g\\ h&g&W\end{pmatrix},
 \qquad x,y=(11+k)/2\pm d,\quad W=10-k,\quad
 |c|^2=(1-k)^2/4+4ko-d^2.
$$
Put $j=15+4o$. For $i=u,v$ write $z=d,-d$, respectively. Directly from $G^2=25I+75aa^*+11bb^*$,
$$
\begin{aligned}
 (G^2)_{ii}&=(61+jk)/2+11z,& (G^2)_{ww}&=100-jk,\\
 h_i^2=|G_{iw}|^2&=k(5-4o-k-2z)/2,&
 |(G^2)_{iw}|^2&=k[1125-404o-j(jk+22z)]/2 .
\end{aligned}
$$
Both squared couplings are positive, increasing in $k$ and decreasing in $o,z$ throughout the cover, as seen by differentiation. Before the rephasing, $\Re G_{iw}=\sqrt{s/2}[(5-t)\sqrt{1-s}-z/\sqrt{1-s}]>0$ since $(5-t)(1-s)=5-t-k\ge 3.4$. Consequently $\Re (G^2)_{iw}$ after rephasing is positive by $G^2=11G-30I+20aa^*$. The other component satisfies
$$
 |\Im(G^2)_{iw}|=\frac{10s}{h_i}\sqrt{(1-s)t(1-t)-d^2}.
$$
Indeed the squared imaginary part of the original $G_{iw}$ is $s[t(1-t)-d^2/(1-s)]/2$ by the two-ray expansion of $b$. For $k\in[k_0,k_1]$ the radicand above is at most $(1-k_0/5)/4-d_{\min}^2$. The factor $s/h_i$ increases in $k,o,z$. This gives the upper bound $E$ in the verifier. A lower bound on the squared real part follows by subtracting $E^2$ from the lower bound on the squared modulus.

## Necessary tests on the old bases

Suppose there is no perfect classical strategy. Refine the fifth POVM into $p_f ff^*$ with $\sum_f p_f ff^*=I$. Every Alice word must be excludable. Choose any Hermitian $H$ with one negative eigenvalue admitting a ray in each old basis whose perpendicular has positive semidefinite compression of $H$. For $T=\operatorname{tr}(GH)<0$ the [word determinant test](../../round33/schur/PROOF.md#the-same-fifth-outcome) then requires, for every $f$,
$$
 T (Gf)^*H(Gf)+300 f^*\operatorname{adj}(H)f\le0. \tag{1}
$$
In particular $T\operatorname{tr}(G^2H)\le-300\sigma_2(H)$ by completeness, where $\sigma_2$ is the sum of the principal minors of order two.

On $(i,w)$ use Bloch forms
$$
 F(\ell,r)=\begin{pmatrix}
 -\ell_z-r&\ell_x+\mathrm i\ell_y\\
 \ell_x-\mathrm i\ell_y&\ell_z-r
 \end{pmatrix},\quad r\ge0.
$$
For either old axis $A$ in this plane the condition $|\ell\cdot A|\ge r$ gives a member $e$ with nonnegative expectation. Select its mate, whose perpendicular is spanned by $e$ and the other repeated coordinate. In each plane separately we can reflect all Bloch $y$ coordinates to take $\Im(G^2)_{iw}\in[0,E]$. This reflects the proposed forms as well. Undoing the reflection preserves the moduli used to couple the planes.

An ordinary form has $\ell_z\ge r$ and $\Delta=\|\ell\|^2-r^2>0$. Extend by zero on the other repeated coordinate and choose $i$ twice in the bases through $i$. This admits all four selections. If both traces are negative, a product greater than $300\Delta$ gives a contradiction. The checker bounds $-T$ below by
$$
 (\ell_z+r)G_{ii,-}-(\ell_z-r)W_+-2\ell_x h_{i,\mathrm{end}},
$$
with the endpoint maximizing $\ell_x h_i$. It uses the analogous lower bound with the entries of $G^2$ and an extra $-2E\max(0,\ell_y)$ for the other trace. Subscripts $-,+$ denote lower and upper bounds.

The first two covers check that **each** pair of old axes admits either an ordinary contradiction or a scaled form
$$
 L_i=\begin{pmatrix}\alpha_i&\zeta_i\\ \bar\zeta_i&-1\end{pmatrix},\qquad
 |\zeta_i|\le Z_i .
$$
Each tuple in the cap table gives $(\alpha_u,Z_u,\alpha_v,Z_v)$ in hundredths. For integer entries $a_0,z_0$ in one plane, take $\ell_z=-100(100+a_0)$, $r=100(100-a_0)$ and $\ell_x^2+\ell_y^2\le(200z_0)^2$. Then $F(\ell,r)/20000$ has exactly the stated form. Absent an ordinary contradiction both local forms are available.

## Coupling the two forms

Write $\alpha=\alpha_u$, $\beta=\alpha_v$, $e_i=|\zeta_i|^2/\alpha_i$ and $D=1+e_u+e_v$. Use the joint matrix
$$
 H=\begin{pmatrix}
 \alpha(1+e_v)&-\zeta_u\bar\zeta_v&\zeta_u\\
 -\bar\zeta_u\zeta_v&\beta(1+e_u)&\zeta_v\\
 \bar\zeta_u&\bar\zeta_v&-1
 \end{pmatrix},\quad
 \operatorname{adj} H=D\begin{pmatrix}
 -\beta&0&-\beta\zeta_u\\
 0&-\alpha&-\alpha\zeta_v\\
 -\beta\bar\zeta_u&-\alpha\bar\zeta_v&\alpha\beta
 \end{pmatrix}.
$$
The anchor block has determinant $\alpha\beta D>0$ and positive diagonal, so $H$ has one negative eigenvalue. Eliminating the other repeated ray gives the Schur complement $D L_i/(1+e_i)$. Thus all four perpendiculars have nonnegative compressions.

For convenience put
$$
 A=\alpha(1+Z_v^2/\beta),\quad B=\beta(1+Z_u^2/\alpha),\quad
 D_* = 1+Z_u^2/\alpha+Z_v^2/\beta,\quad
 J=2(h_+Z_u+g_+Z_v+|c|_+ Z_u Z_v).
$$
The verifier checks
$$
 0<B_-:=W_- -x_+ A-y_+ B-J\le -T\le
 W_+-x_-\alpha-y_-\beta+J=:B_+ .
$$

## Same-outcome bounds

Write $Gf=(p,q,r)^T$, $P=|p|$, $Y=|f_v|$ and $R=|r|$. Put $d'=xW-h^2$, $m=hg-Wc$, $n=xg-\bar c h$. Solving the first and third rows and substituting into the second gives
$$
 f_u=(Wp+mf_v-hr)/d',\quad
 f_w=(-hp-\bar n f_v+xr)/d',\quad
 q=(-\bar m p+300 f_v+nr)/d'.
$$
From $\operatorname{adj}G=60I-30aa^*-10bb^*$ and $b'=3-2o$,
$$
 d'=55-kb'+10d,\quad |m|^2=(5-kb')^2+200ko-100d^2,\quad
 |n|^2=10k[9-16o-k(b')^2/5+2b'd].
$$
The last expression increases in $k,d$ and decreases in $o$. For $|m|^2$ bound the three terms separately. Using $m_+,n_+,n_-$ for bounds on moduli, define
$$
 U=(W_+P+m_+Y+h_+R)/d'_-,\quad
 V=(h_+P+n_+Y+x_+R)/d'_-,\quad
 Q_0=(m_+P+300Y)/d'_-,\quad Q=Q_0+n_+R/d'_-.
$$
Then $|f_u|\le U$, $|f_w|\le V$, $|q|\le Q$, and
$$
 |f_w|^2\ge W_2=(x_-R/d'_+)^2-2x_+R(h_+P+n_+Y)/(d'_-)^2 .
$$

Use (1) also on the ordinary witness with $H_{vw}=H_{wv}=-1$ and all other entries zero. Its threshold is zero and $T=-2g<0$. Hence $4g\Re(\bar q r)\le300|f_u|^2$. Expanding $|q-nr/d'|^2$ and using $n=xg-\bar c h$ gives the second bound
$$
 |q|^2\le Q_2=Q_0^2+150 x_+ U^2/d'_-+2|c|_+ h_+Q R/d'_- -(n_-R/d'_+)^2.
$$
For each support the checker uses either this $Q_2$ or $Q^2$ in its place. The negative value of the parameter $\theta$ in the code selects $Q^2$. An upper bound on $2 Z_v |q|R$ is $M=2Z_v QR$ or, for $\theta>0$, $M=\theta Q_2+Z_v^2 R^2/\theta$.

Dividing (1) for the joint $H$ by $-T$ and bounding each term below now gives
$$
\begin{aligned}
 L(P,Y,R)={}& R^2-AP^2-BQ_2-2Z_uZ_v P Q-2Z_uPR-M\\
 &-\frac{300D_*}{B_-}\left[\beta U^2+\alpha Y^2+2V(\beta Z_uU+\alpha Z_v Y)\right]
 +\frac{300\alpha\beta}{B_+}W_2\le0 .
\end{aligned}
$$
The last term is valid even for $W_2<0$ since $D\ge1$ and $|f_w|^2\ge\max(0,W_2)$.

For each slope $\kappa$ the verifier finds $\lambda>0$ and $\tau>0$ for which
$$
 300Y^2+\kappa P^2-\tau R^2+\lambda L(P,Y,R)
$$
is positive definite. It clears the rational denominator, uses $\lambda=j/20$ for integer $j$, and checks the leading minors. Subtracting $\tau$ from the last diagonal reduces the unscaled determinant by $\tau$ times its leading minor of order two. Strict integer division yields the largest admissible hundredth for the given multiplier. Consequently each fifth outcome satisfies
$$
 300 |f_v|^2\ge \tau R^2-\kappa P^2 . \tag{2}
$$
This derivation never divides by a component of $f$.

## Final sphere cover and replay

For $N=P^2+R^2>0$, let $F$ be the unit Bloch vector of $(p,r)/\sqrt N$, so $F_z=(R^2-P^2)/N$. The lower bounds on $300 |f_v|^2/N$ comprise zero, the affine rows
$$
 (\tau-\kappa+(\tau+\kappa)F_z)/2
$$
from (2), and the ordinary rows $T_*(r_0-\ell\cdot F)/\Delta$ from (1) in the $(u,w)$ plane with threshold $r_0$ and $0<T_*\le-T$. A negative ordinary row can be discarded. The final axis cover finds either an ordinary contradiction or an affine function $m_0+\ell_0\cdot F$ strictly below the maximum of these rows on the entire sphere. The corresponding Hermitian $K$ on $(u,w)$ extended by zero on $v$ must also satisfy $\operatorname{tr}(G^2 K)>300$. The lower bound in this mean test includes $-2E\max(0,-\ell_{0,y})$.

Summing against $p_fN$ gives the contradiction
$$
 300\ge \sum_{N>0} p_f\,300 |f_v|^2>\operatorname{tr}(G^2 K)>300.
$$
A zero projection contributes zero to the mean, and completeness guarantees some nonzero projection.

Run `python3 -B round34/moment/verify.py` from the project directory. Set `JOBS` to control the worker count and `CXX` to select a compiler. Python uses rational arithmetic and outward square roots in millionths. The [C++17 cover](../cover.cpp) uses the [closed cube-face tests](../qubit/PROOF.md#exact-replay) with affine scale $2^{14}$. Ordinary rows lose three units in their constant for rounding the three slopes, and axial rows lose one. Proposed directions and fitted slopes require integer acceptance. The old-axis depth limit is 11 and the fifth-face depth limit is 8.

For these inputs $G_{ii}<7$, $|G_{iw}|<2$ and the normals and thresholds in the ordinary tests are bounded by 2048 in magnitude. Thus $T_*<37000$ and each scaled row coefficient is below $1.3\cdot10^{12}$ in magnitude since $\Delta\ge1$. For (2) the checker limits $\kappa\le2000$ and $\tau\le10$, giving coefficients below $1.7\cdot10^7$. The tested slopes have magnitude at most $10^7$. On a fifth-face patch the raw coordinates are at most 256 and the sum of the four corners has coordinates at most 1024 in magnitude. The resulting dot products and products before squaring are below $1.1\cdot10^{18}$ in magnitude. Squared tests, including the factor from the squared norm of the summed corners, stay below $4\cdot10^{36}$ and fit signed 128-bit integers.

The reference replay passed 49 rectangles, 5,631,543 local axis-patch pairs, 1,029 quadratic supports and 1,872,555 final axis-patch pairs. Of the last group 1,441,316 used the pointwise sphere test. The patch counts can depend on floating-point proposals.
