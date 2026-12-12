# Selecting one companion plane with unequal top weights

For perpendicular type 3 at spectrum $(5,6,10)/21$, let $u,v$ be the repeated rays and $w$ their common perpendicular. Scale the marginal by 21 and write
$$
 G=5I+5aa^*+bb^*,\qquad s=1-|a_w|^2,\qquad k=10-G_{ww}=5s-|b_w|^2 .
$$
Here $a,b$ are the orthonormal top and middle eigenrays. **The whole region $s\le1/4$, $k\ge3/5$ is excluded**, without any other restriction on the eigenrays. All four companion bases may be complex and arbitrary. The conclusion holds for mixed shared states, a finite fifth Alice POVM and any finite family of finite Bob POVMs.

## Which repeated ray to use

The [projected fifth-outcome argument](../../round34/qubit/PROOF.md#pointwise-obstruction) uses the companion pairs in $(u,w)$ after choosing which repeated ray to call $u$. A plane with a smaller $G_{uu}$ can compensate through larger $|G_{uw}|$. We choose the plane using **both** the diagonal and the split of the top weight.

Put $o=|b_w|^2/k$, $j=15+4o$ and
$$
 d=(G_{uu}-G_{vv})/2,\qquad q=(|a_u|^2-|a_v|^2)/2,\qquad z=20q .
$$
Since $|b_w|^2\le s$, we have $k\in[3/5,5/4]$, $o\in[0,1/4]$ and $s=k(1+o)/5$. The [spectral identities](../identities/verify.py) give
$$
\begin{aligned}
 G_{uu}&=(11+k)/2+d,&G_{ww}&=10-k,\\
 (G^2)_{uu}&=(61+jk)/2+11d+z,&(G^2)_{ww}&=100-jk,\\
 |G_{uv}|^2&=(1-k)^2/4+4ko-d^2,\\
 |G_{uw}|^2&=k(5-4o-k-2d)/2+z,\\
 |(G^2)_{uw}|^2&=k(1125-404o-j(jk+22d))/2+(240-jk)z.
\end{aligned}
$$
For instance, obtain the squared couplings for $R=G,G^2$ by first computing $|R_{uv}|^2=R_{uu}R_{vv}-(\operatorname{adj}R)_{ww}$ and then $|R_{uw}|^2=(R^2)_{uu}-R_{uu}^2-|R_{uv}|^2$ from the spectral diagonals.

Thus $d^2\le (1-k)^2/4+4ko\le1$. For $k\le1$ use $4o\le1$ and for $k\ge1$ use $ko=5s-k\le5/4-k$. Also $|z|\le10s\le5/2$ and $d\ge z/4-1/2$ since $d-z/4=(|b_u|^2-|b_v|^2)/2$.

Swapping $u,v$ negates both $d$ and $z$, so choose the orientation satisfying
$$
 z+\max(-2/5,\min(2/5,8d/5))\ge0 .
$$
In particular $d\le-1/4$ entails $z\ge2/5$ and then $d\ge-2/5$. Use $r=z+\beta d$ and the following three closed strips.

| $d$ interval | $\beta$ | $r$ interval |
|---|---:|---|
| $[-2/5,-1/4]$ | $0$ | $[2/5,5/2]$ |
| $[-1/4,1/4]$ | $8/5$ | $[0,29/10]$ |
| $[1/4,1]$ | $0$ | $[-2/5,5/2]$ |

## Bounding the two couplings together

Rephase to make $G_{uw}=h>0$ and conjugate all data if needed so $(G^2)_{uw}=b_0+i e$ with $e\ge0$. On a cell $k\in[l,L]$, $d\in[p,P]$, $r\in[m,M]$, put $S=\min(1/4,L/4)\ge s$. Use the actual signed imbalance $d=p+\lambda(P-p)$, $0\le\lambda\le1$.

* A lower bound for $h^2$ is the minimum over $a=l,L$ of $a(4-a-2d)/2-\beta d+m$. This follows from concavity in $k$. An upper bound is $L(5-L-2d)/2-\beta d+M$, since $k(5-k-2d)$ increases here.
* The lower bound is concave and decreasing in $d$. At $p,P$ take downward square roots $h_0,h_1$. Thus $h\ge h_0-\lambda\delta_h$, where $\delta_h=h_0-h_1$.
* The identity $G^2=15G-50I-4bb^*$ gives $b_0\ge15h_1-4\sqrt S>0$, checked in every cell. It also gives $e\le4\sqrt S$. For a second estimate first make $a$ real nonnegative. With $R=|a_u|^2$ and $t=|b_w|^2/s$, resolve $b$ along the orthonormal pair
$$
 \left(-\sqrt{R(1-s)/s},-\sqrt{(s-R)(1-s)/s},\sqrt s\right),\qquad
 \left(\sqrt{(s-R)/s},-\sqrt{R/s},0\right)
$$
with coefficients of moduli $\sqrt t,\sqrt{1-t}$. In this frame $|\Im G_{uw}|\le\sqrt{(s-R)t(1-t)}$. Since $G^2=11G-30I+20aa^*$, the imaginary part after rephasing satisfies
$$
 e h\le20\sqrt{R(s-R)(1-s)t(1-t)}\le5s\sqrt{1-s}.
$$
The checker uses an upper bound $E$ from the smaller of $4\sqrt S$ and $5S\sqrt{1-l/5}/h_1$.

To bound $b_0$, separate $(240-jk)r$ from the squared second coupling. Bound this term by signed endpoints using $15l\le jk\le16L$. The remaining expression
$$
 B(k,o,d)=k(1125-404o-j(jk+22d))/2-\beta d(240-jk)
$$
increases in $k$ and decreases in $o$. Indeed,
$$
 \partial_k B=(1125-404o)/2-j^2k-(11-\beta)jd\ge512-320-176>0,
$$
$$
 \partial_o B=k(-202-4jk-4(11-\beta)d)<0 .
$$
Hence the lower bound for $b_0^2$ uses $B(l,1/4,d)$ plus the lower residual endpoint minus $E^2$. The upper bound uses $B(L,0,d)$ plus the upper residual endpoint. Both are affine in $d$. Downward square roots of the lower values at $p,P$ give $b_0\ge J_0-\lambda\delta_J$ by concavity, with $\delta_J$ the first root minus the second.

For an affine upper bound $f=(1-\lambda)f_0+\lambda f_1$ on a squared coupling, each $a>0$ gives
$$
 \sqrt f+\lambda\delta\le
 \tfrac12(a+\max(f_0/a,f_1/a+2\delta)).
$$
The verifier chooses an upward square root of $(f_0+f_1)/2$. This bounds $h+\lambda\delta_h$ and $b_0+\lambda\delta_J$. It also takes the minimum with the bounds from $h^2\le L(5-L)$ and $b_0^2\le L(1125-225L)$ after adding the respective nonnegative corrections. These last two estimates follow by summing both plane couplings squared, dropping the other plane and using monotonicity of the displayed upper bounds in $L$.

## Trace tests and projected fifth outcomes

The checker uses the planar form
$$
 H=\begin{pmatrix}-n_z-t&n_x+i n_y\\ n_x-i n_y&n_z-t\end{pmatrix},
 \quad 0\le t\le n_z,\quad \Delta=\|n\|^2-t^2>0,
$$
extended by zero on $v$. Select $u$ in both bases containing it. For each companion axis $A$ in $(u,w)$, $|n\cdot A|\ge t$ allows the mate of the selected ray to have nonnegative expectation. Thus the four selected perpendiculars have positive semidefinite compressions.

Use lower bounds $T_*,S_*$ on $-\operatorname{tr}(GH),-\operatorname{tr}(G^2H)$. If $T_*>0$, the [word determinant inequality](../../round34/qubit/PROOF.md#pointwise-obstruction) forces $T_* S_*\le300\Delta$ whenever $S_*>0$. It also constrains every fifth ray $f$. Let $N=\|(Gf)_{u,w}\|^2$. For $N>0$, let $F$ be the unit Bloch vector of that normalized projection. Then
$$
 300|f_v|^2/N\ge \max(0,T_*(t-n\cdot F)/\Delta).
$$
Take the maximum over admissible forms. If it strictly dominates $m_0+y\cdot F$ on the unit sphere with $K=m_0I+y\cdot\sigma$ and $\operatorname{tr}(G^2 K)>300$, completeness of the refined fifth measurement gives a contradiction. In fact summing with each fifth effect weight times $N$ gives $300>\operatorname{tr}(G^2 K)$, including possible zero projections.

For the trace bounds, use signed endpoints for the diagonal entries and couplings after separating their common $\lambda$ dependence. Write $\delta_x=P-p$, $\delta_U=(11-\beta)\delta_x$. The separated terms in the two negative traces and the mean $\operatorname{tr}(G^2 K)$ respectively are
$$
\begin{aligned}
 &\lambda((n_z+t)\delta_x+2n_x\delta_h),\\
 &\lambda((n_z+t)\delta_U+2n_x\delta_J),\\
 &\lambda((m_0-y_z)\delta_U-2y_x\delta_J).
\end{aligned}
$$
Use the minimum with zero of the signed lower bound in each parenthesis. The imaginary contributions are $-2n_y e$ for the second trace and $2y_y e$ for the mean, with $e\in[0,E]$. This preserves the correlation between a larger diagonal and a smaller coupling.

## Replay

Run `python3 -B round35/qubit/verify.py` from the project directory. The [driver](verify.py) uses rational arithmetic, directed square roots in units of $10^{-12}$ and directed output endpoints in millionths. It compiles the shared [C++17 sphere checker](../cover.cpp). The checker can propose forms using floating point, then must certify all inequalities by integer tests. Set `JOBS` to override the six workers and `CXX` to select a compiler with signed 128-bit integers.

The [closed cube-face tests](../../round34/qubit/PROOF.md#exact-replay) cover all six unordered pairs of positive old faces, then all six signed faces for the projected fifth vector whenever the pointwise test is used. Each failed patch is subdivided or the replay fails at the depth limit. The affine scale is $16384$. Each ordinary lower row loses an extra three units from its constant for signed slope rounding. With $|n_i|,t\le2048$ and $\Delta\ge1$, the checker's bounds $8,3$ on the first diagonal and real coupling intercepts give $T_*\le4096(8+3)$. The scaled affine differences have coefficients below $1.52\cdot10^{12}$, including the mean slopes bounded by $10^7$. Raw fifth corners have coordinates of magnitude at most 256, so the products before squaring are below $1.2\cdot10^{18}$. The squared comparisons including the center norm factor are below $5\cdot10^{36}$.

| $k$ interval in thousandths | Cells | Axis-pair patches | Via the pure fifth test |
|---|---:|---:|---:|
| 600–680 | 23 | 314,262 | 162,534 |
| 680–800 | 23 | 138,396 | 53,491 |
| 800–1250 | 23 | 73,392 | 20,802 |
| **Total** | **69** | **526,050** | **236,827** |

Counts describe one replay and can vary with the proposed witnesses. A successful replay covers all closed cells, including their boundaries.
