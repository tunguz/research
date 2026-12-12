# Bounds on both repeated-ray populations and couplings

Let $u,v$ be two perpendicular rays, each repeated in two of Alice's first four projective qutrit bases, and let $w_0$ complete the frame. The companion bases can be arbitrary and complex. Alice's fifth measurement and any finite collection of Bob measurements may be finite POVMs. We allow pure and mixed shared states.

Assume a perfect quantum strategy has no perfect classical strategy. In units in which Alice's marginal $G$ has $G_{w_0w_0}=1$, write
$$
 x=G_{uu},\qquad y=G_{vv},\qquad h=|G_{uw_0}|,\qquad c=G_{uv},
 \qquad R=21/25,\qquad k=2/5 .
$$
Then, **in either orientation of the repeated rays**,
$$
\begin{aligned}
 x&<3/4,\\
 x^2+5h^2+k|c|^2&<Ry,\\
 x^2+9h^2+k|c|^2&<Ry\qquad\text{if }x\ge11/25\text{ and }h\ge x/5.
\end{aligned} \tag{1}
$$
The last line includes both threshold equalities. A violation of any line excludes $5\times8$ pseudo-telepathy.

## A necessary condition at each fifth outcome

Refine the fifth POVM into effects $p_f ff^*$ with $p_f>0$, $\|f\|=1$ and $\sum_f p_f ff^*=I$. For every choice of one ray from each of the five measurements, $G$ must be a sum of positive semidefinite matrices supported on the respective perpendiculars. Indeed, some Bob input must exclude that word, or the word extends to a perfect classical strategy. Group the conditional Alice matrices for Bob's outcomes by a selected ray they annihilate. They sum to the marginal, and a refined ray stays in the original support. Singular marginals already admit a surviving word by the [word argument](../../round16/planes/PROOF.md). Positive rescaling preserves the decomposition, so we use $G>0$ in either normalization below.

Consider a Hermitian $F$ with one negative eigenvalue whose compression to each of four selected old perpendiculars is nonnegative. Set $T=-\operatorname{tr}(GF)>0$ and $D=\det G$. For every refined fifth ray the [determinant test](../../round33/schur/PROOF.md#the-same-fifth-outcome) requires
$$
 -T(Gf)^*F(Gf)+D f^*\operatorname{adj}(F)f\le0 . \tag{2}
$$
In fact, if $X$ is the fifth summand, $G^{-1/2}XG^{-1/2}$ is a positive contraction supported on $(G^{1/2}f)^\perp$. Its pairing with $M=G^{1/2}FG^{1/2}$ is at most $-T$, since the other four summands pair nonnegatively with $F$. The compression of $M$ to this perpendicular has at most one negative eigenvalue. Its smaller eigenvalue is therefore at most $-T$ and its larger eigenvalue is nonnegative. The compressed determinant of $M+TI$ is nonpositive. Evaluating its adjugate on $G^{1/2}f$ gives (2) because $\operatorname{adj}(M+TI)=\operatorname{adj}M-TM$.

## Projecting to one companion plane

For the cover, divide $G$ by $x$, order the coordinates as $(u,w_0,v)$, and rephase to obtain
$$
 G=\begin{pmatrix}C&b\\b^*&Y\end{pmatrix},\qquad
 C=\begin{pmatrix}1&r\\ r&w\end{pmatrix},\qquad
 w=1/x,\quad r=h/x,\quad Y=y/x,\quad |b_1|=|c|/x .
$$
Here and below $D$ refers to the rescaled matrix. Put $\delta=\det C=w-r^2$, so $D=\delta Y-b^*\operatorname{adj}(C)b$. The code uses `h` and `H` for the lower and upper endpoints of $r$.

Use the [Bloch convention](../../round34/moment/PROOF.md#necessary-tests-on-the-old-bases) with north pole $w_0$. On this plane take
$$
 F=\begin{pmatrix}-n_z-t&n_x+\mathrm i n_y\\n_x-\mathrm i n_y&n_z-t\end{pmatrix},
 \qquad 0\le t\le n_z,\qquad
 \Delta=\|n\|^2-t^2>0 ,
$$
extending $F$ by zero on $v$ whenever it acts in three dimensions. In a companion basis with unoriented Bloch axis $A$, one member has nonnegative expectation exactly when $|n\cdot A|\ge t$. Select its mate, so the perpendicular is spanned by that nonnegative member and $v$. Require this for both bases through $v$. Select $u$ in both bases through $u$, which works because $F_{w_0w_0}\ge0$.

Since $\operatorname{adj}(F)$ in three dimensions equals $-\Delta vv^*$, summing (2) against $p_f$ gives
$$
 T\big[-\operatorname{tr}(C^2 F)-b^*F b\big]\le D\Delta .
$$
The two-by-two identity $FCF=\Delta\operatorname{adj}(C)-TF$, with $T=-\operatorname{tr}(CF)$, gives the equivalent test
$$
 TS\le\Delta\delta Y-b^*FCF b,\qquad S=-\operatorname{tr}(C^2F). \tag{3}
$$
In particular $FCF\succeq0$. The calculation handles the coupling column $b$ separately and uses $C^2$ for the projected second moment.

### Bounds available before subdivision

For $t=0$, every axis pair admits the form. Among unit normals with $n_z\ge0$, the largest $T=(1-w)n_z-2rn_x$ has square $(1-w)_+^2+4r^2$, where $q_+=\max(q,0)$. Also $S=(1+w)T$ by Cayley–Hamilton. Thus
$$
 (1+w)\big[(1-w)_+^2+4r^2\big]\le Y(w-r^2). \tag{4}
$$
When the maximum vanishes this is automatic. The same off-diagonal test works on the anchor pair by selecting the repeated rays in all four bases. More generally for any coordinate pair $i,j$, with remaining coordinate $l$ and populations $a_i,a_j,a_l$ in common units, take a zero-diagonal form with unit off-diagonal aligned to give $T=2|G_{ij}|$. Applying (3) with that plane gives the [pair bound](../../round28/disks/PROOF.md#phase-tests-on-three-coordinate-planes)
$$
 |G_{ij}|^2\le\frac{a_i a_j a_l}{4(a_i+a_j)+a_l}. \tag{5}
$$
The [joint ellipsoid inequality](../single/PROOF.md) gives $x+y>16/17$, equivalently $1+Y>(16/17)w$. Hence (5) gives
$$
 |c|^2\le (17/81)xy,\qquad |b_1|^2\le(17/81)Y. \tag{6}
$$

## The three covers

Each cell has closed intervals $w_-\le w\le w_+$, $r_-\le r\le r_+$. In each stage we obtain an upper bound $Y_*$ on $Y$ and numbers $M_*,\eta$ such that
$$
 \delta Y-\eta|b_1|^2\le M_* . \tag{7}
$$

**Stage 0.** If either population is at least $3/4$, choose the larger as $x$. Then $Y\le1$ and $w\le4/3$. Equation (4) rules out $w\le2/5$ because $(1+w)(1-w)^2/w=1/w-1-w+w^2>1$ there. Also $r^2\le w/(5+4w)<(2/5)^2$ by (5). Cover
$$
 [2/5,1334/1000]\times[0,2/5],\qquad
 Y_*=1,\quad \eta=0,\quad M_*=w_+-r_-^2 .
$$
The contradictions below therefore imply $x,y<3/4$. For the next two stages either anchor may be called $u$.

**Stage 1.** First suppose $x\le a=11/25$. Then $y>16/17-a>1/2$, so by (5) and (6)
$$
 \frac{x^2+5h^2+k|c|^2}{y}
 \le 2a^2+\frac{5a}{4(1+a)}+k a\frac{17}{81}< R .
$$
It suffices to cover $x\ge11/25$ with coefficient $m=5$.

**Stage 2.** Take $m=9$ and restrict to $x\ge11/25$, $r\ge1/5$.

For stages 1 and 2, $4/3<w\le25/11<23/10$ and $Y<3w/4$. By (5),
$$
 r^2\le\frac{wY}{4(1+w)+Y}\le
 \frac{3w^2}{16(1+w)+3w}<(3/5)^2 .
$$
The two rectangles use $5/4\le w\le23/10$ and $0\le r\le3/5$ or $1/5\le r\le3/5$, respectively. Suppose the claimed inequality fails. In these units
$$
 RwY\le 1+mr^2+k|b_1|^2.
$$
Combining with (6), and multiplying the failure inequality by $(1-r^2/w)/R$, gives (7) with
$$
 Y_*=\min\left(3w_+/4,\frac{1+mr_+^2}{Rw_- -17k/81}\right),\qquad
 \eta=477/1000\ge k/R,\qquad
 M_*=\frac{(1+mr_+^2)(1-r_-^2/w_+)}{R}.
$$
All denominators are positive. The verifier checks $w_--r_+^2\ge\eta(w_-+r_+)$ on every retained cell. Since $\eta<1$, this guarantees $\delta\ge\eta(w+r)$ throughout the cell.

**Empty cells.** In every stage a cell can be discarded if
$$
 (1+w_-)\big[4r_-^2+(1-w_+)_+^2\big]>Y_*(w_+-r_-^2)
 \quad\text{or}\quad 1+Y_*<(16/17)w_- .
$$
These are direct contradictions to (4) and the ellipsoid bound.

## Certifying both old axes on a nonempty cell

The checker uses two tests. The first can discard a whole axis patch pair with one form. The second combines forms at the same fifth outcome and sums only after checking the entire projected sphere.

### Trace test

Put $E=\operatorname{diag}(1,0)$. In all stages,
$$
 FCF/\Delta\succeq\eta E .
$$
For $\eta=0$ this follows from positivity of $C$. Otherwise $w\ge1$ and the lower right entry of $FCF$ is at most
$$
 (w+r)\big[n_x^2+n_y^2+(n_z-t)^2\big]\le(w+r)\Delta .
$$
The first inequality uses $C\preceq(w+r)I$. The determinant of $FCF/\Delta$ is $\delta$, so subtracting $\eta E$ preserves a nonnegative determinant and a positive lower right entry, as $\delta\ge\eta(w+r)$. Thus (3) and (7) require $TS\le\Delta M_*$ whenever $T>0$.

For a trial form the checker bounds $T,S$ below using
$$
\begin{aligned}
 T&=n_z+t-(n_z-t)w-2n_xr,\\
 S&=(n_z+t)(1+r^2)-(n_z-t)(w^2+r^2)-2n_x(1+w)r .
\end{aligned}
$$
It takes the lower endpoint for a positive coefficient and the upper endpoint for a negative coefficient. Two positive lower bounds with product strictly exceeding $\Delta M_*$ rule out the patch pair.

### Pointwise test and equatorial directions

Write $p=(Gf)_u$, $q=(Gf)_{w_0}$ and $N=|p|^2+|q|^2$. When $N>0$, the projected ray has unit Bloch vector
$$
 P=\big(2\Re(\bar p q),-2\Im(\bar p q),|q|^2-|p|^2\big)/N .
$$
For any certified $0<T_*\le T$, equation (2) implies
$$
 \frac{D|f_v|^2}{N}\ge \frac{T_*}{\Delta}(t-n\cdot P).
$$
When the right-hand side is negative use the zero row. At threshold zero the normals $n=(-\cos\phi,\sin\phi,0)$ are available for every pair of old axes. Taking the supremum over $|\phi|<\pi/2$ gives
$$
 \frac{D|f_v|^2}{N}\ge r\left(P_x+\sqrt{P_x^2+P_y^2}\right)
$$
by the double-angle identities, with a trivial bound when $r=0$. This is the [equatorial envelope](../../round37/strong/PROOF.md#all-equatorial-directions-in-the-opposite-plane). The checker uses the affine lower bounds $r_-[(1+i/5)P_x+(j/5)P_y]$ with $(i,j)$ among $(5,0),(4,\pm3),(0,\pm5),(-3,\pm4)$.

For each remaining pair of old patches the checker seeks a common affine function $m_0+d\cdot P$ strictly below the maximum of the rows on the sphere. Its Hermitian matrix is
$$
 K=\begin{pmatrix}m_0-d_z&d_x+\mathrm i d_y\\d_x-\mathrm i d_y&m_0+d_z\end{pmatrix}.
$$
It additionally requires
$$
 \operatorname{tr}(C^2K)>M_*,\qquad K+\operatorname{adj}C-\eta E\succeq0. \tag{8}
$$
The trace is bounded below from the endpoints of $1+r^2,w^2+r^2,(1+w)r$. For the second test the diagonal entries are $m_0-d_z+w-\eta$ and $m_0+d_z+1$. Both must be nonnegative, and their product using $w_-$ must dominate $d_y^2+\max_{r=r_-,r_+}(d_x-r)^2$.

Extend $K$ by zero on $v$. Multiplying the pointwise inequalities by $p_f N$ and summing gives
$$
 D\ge\sum_{N>0}p_f D|f_v|^2
 >\operatorname{tr}(G^2 K)=\operatorname{tr}(C^2K)+b^*Kb .
$$
At least one projection is nonzero by completeness and invertibility. Those with $N=0$ contribute zero to the trace. By (7) and (8) the last expression is strictly larger than $\delta Y-b^*\operatorname{adj}(C)b=D$, a contradiction.

## Exact replay

Run `python3 -B round38/plane/verify.py` from the project directory. [The Python driver](verify.py) reads [the closed rectangles](cells.txt) in thousandths and checks every elementary rectangle between adjacent cuts in both directions. Each must lie in a listed cell or pass the empty-cell test. Arithmetic is rational, with endpoints rounded outwards in millionths for [the C++17 checker](cover.cpp).

The [closed cube-face argument](../../round37/main/PROOF.md#exact-replay) applies to all complex axes. Each unoriented axis has a representative on one of three positive cube faces, giving six unordered face pairs. For $t>0$ a single sign on each patch must give $\pm n\cdot a\ge t\|a\|$ at all four raw corners. Concavity extends this to the patch. For $t=0$ the condition is automatic. The checker quarters the larger patch on failure and rejects any unresolved pair at depth 11 per axis. Proposed thresholds are checked by integer comparisons, including corrections in both directions after square-root estimation.

The projected fifth ray uses all six signed faces to depth 8. For a difference of two affine rows, strict positivity on a patch means $c_0\|a\|+v\cdot a>0$ everywhere. For $c_0\le0$, check the corners by concavity. For $c_0>0$, replace $\|a\|$ by its lower bound $a\cdot s/\|s\|$ with $s$ the sum of the four corners, and check signs before squaring. Floating point only proposes normals and candidate affine functions. Every accepted function passes (8) and the full sphere test in integers.

The affine scale is $2^{15}$. Each coefficient is floored, with three additional units subtracted from the ordinary intercept and two from the equatorial intercept to cover the slope errors. Old-axis normals and raw corners have coordinates of magnitude at most 2048. Their dots have magnitude at most $3\cdot2048^2$, and squared-ratio comparisons use signed 128-bit products. In millionths the positive trace bound is at most $8192\cdot10^6$ by the input guards. The largest row numerator, including the adjustment for floor division, is bounded by
$$
 2^{15}\cdot8192\cdot10^6\cdot2048+10^6\cdot3\cdot2048^2<5.6\cdot10^{17}.
$$
Thus signed 64-bit division suffices. After division and subtraction of the candidate function, coefficient magnitudes are below $5.7\cdot10^{11}$ since the scaled slopes are bounded by $10^7$ and the intercept by $6\cdot2^{15}$. Fifth-face corner coordinates have magnitude at most 256, with sums bounded by 1024 per coordinate. The dot products and products before squaring are below $4.5\cdot10^{17}$ in magnitude, and squared tests including the corner-sum norm factor stay below $10^{36}$. The mean trace uses signed 64-bit sums. Its semidefinite test has entries of magnitude below $1.1\cdot10^{13}$ and uses signed 128-bit products, as do the two-trace comparisons.

In the combined replay the three partitions and their closed sphere covers gave the following counts. Stage 1 and stage 2 each include the extra cut $r=550/1000$ in the emptiness sweep. A pointwise pair uses the projected fifth sphere.

| Stage | Rectangles covered | Rectangles empty | Certificate cells | Axis pairs | Pointwise pairs | Maximum total depth |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 54 | 1 | 43 | 582,726 | 303,218 | 14 |
| 1 | 115 | 75 | 73 | 2,951,619 | 1,528,131 | 17 |
| 2 | 189 | 66 | 101 | 6,365,535 | 3,057,421 | 20 |
