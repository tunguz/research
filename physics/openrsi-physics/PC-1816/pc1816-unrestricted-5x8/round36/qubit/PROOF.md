# One companion plane throughout the upper spectral band

Let $u,v$ be the perpendicular repeated rays in the type 3 profile and $w$ their common perpendicular. Scale Alice's marginal $G$ to determinant $300$. Write $L,M,H$ for its eigenvalues in increasing order and $b,a$ for the middle and top unit eigenvectors. Assume
$$
 |L-5|,\ |M-6|,\ |H-10|\le\varepsilon=1/20 .
$$
Define $s=1-|a_w|^2$, $\omega=|b_w|^2$ and $k=5s-\omega$. This $k$ is computed with the **reference** spectrum $(5,6,10)$ in the same eigenbasis. **The region $s\le1/4$, $k\ge3/5$ is excluded** for every eigenbasis, arbitrary complex companion pairs, a finite fifth Alice POVM, mixed shared states and any finite family of finite Bob POVMs. The closed spectral box uses the determinant normalization throughout.

## Which plane to retain

Put $g=2\varepsilon$, $T=H-L$, $R=H-M$, $\eta=M-L$. Each gap differs from $5,4,1$, respectively, by at most $g$. Since $\omega\le s$, the variable $\theta=\omega/s$ belongs to $[0,1]$ and $s=k/(5-\theta)$. Use the **actual** imbalances
$$
 d=(G_{uu}-G_{vv})/2,\qquad
 q=(|a_u|^2-|a_v|^2)/2,\qquad z=TRq.
$$
Then $d=z/R+\eta(|b_u|^2-|b_v|^2)/2$. Also $|z|\le (5+g)(4+g)/8<2.65$ and $|d|\le1.05$ since every repeated-ray diagonal lies between $4.95$ and $(3M+H)/4\le7.05$.

Both $z$ and $d$ reverse sign upon exchanging $u,v$. As in [Round 35](../../round35/qubit/PROOF.md), orient the pair so $z+\max(-0.4,\min(0.4,1.6d))\ge0$. When $d\le-0.25$ this implies $d\ge0.4/(4+g)-(1+g)/2>-0.455$. For $d\ge0.6$ we have $z\ge(4-g)(0.6-(1+g)/2)>0.19$. Thus the following closed strips suffice, in coordinates $d$ and $r=z+\beta d$.

| $d$ interval | $\beta$ | $r$ interval |
|---|---:|---|
| $[-0.455,-0.25]$ | 0 | $[0.4,2.65]$ |
| $[-0.25,0.25]$ | 1.6 | $[0,3.05]$ |
| $[0.25,0.6]$ | 0 | $[-0.4,2.65]$ |
| $[0.6,1.05]$ | 0 | $[0.19,2.65]$ |

The checker subdivides the strips and the $k$ interval. In three cells of the first strip it then uses the opposite companion plane by negating both imbalance intervals with endpoints reversed. This is a relabeling of the entire cell. The original orientation inequality is no longer needed after partitioning.

## Restricting the middle eigenray

Write a cell as $k\in[l,K]$, $d\in[p,P]$, $r\in[m,N]$ and set $S=\min(K/4,1/4)$. When the imbalances have opposite signs throughout the cell, take lower bounds $D,Z>0$ on $|d|,|z|$. Let $i$ denote the repeated ray with the larger top weight. Its share of the top weight in the repeated plane satisfies
$$
 \chi=|a_i|^2/s\ge\chi_0=\min(1,1/2+Z/((5+g)(4+g)S)).
$$
Its middle weight for $\theta\ge t$ obeys
$$
 |b_i|^2\le Y(t)=(1-lt/5)/2-(D+Z/(4+g))/(1+g).
$$
Indeed the signed diagonal imbalance on the side of $i$ is negative. After making $a$ real nonnegative, resolve $b$ along the orthonormal pair
$$
 (-\sqrt{(1-s)\chi},-\sqrt{(1-s)(1-\chi)},\sqrt s),\quad
 (\sqrt{1-\chi},-\sqrt\chi,0)
$$
in the order $i$, other repeated ray, $w$. The two coefficient moduli are $\sqrt\theta,\sqrt{1-\theta}$. The reverse triangle inequality gives
$$
 |b_i|\ge\sqrt{(1-S)\chi_0 t}-\sqrt{(1-\chi_0)(1-t)} .
$$
If $Y(t)<0$ or the last lower bound exceeds $\sqrt{Y(t)}$, the entire tail $\theta\ge t$ is impossible. The checker uses the first such twentieth as an upper bound $\Theta$, with $\Theta=1$ when this test gives no restriction.

## Variance bounds for the couplings

For $n=1,2$ put $K_n=H^n-(G^n)_{ww}$ and $V_n=|(G^n)_{uw}|^2+|(G^n)_{vw}|^2$. With $A_n=H^n-L^n$, $B_n=H^n-M^n$,
$$
 K_n=s((1-\theta)A_n+\theta B_n),\qquad
 V_n=s((1-\theta)A_n^2+\theta B_n^2)-K_n^2.
$$
These are the mean and variance of the spectral gaps seen from $w$. Each gap is within factors $f_\pm=1\pm\varepsilon/2$ of its reference value. The reference pairs are $(5,4)$ and $(75,64)$. In particular
$$
 f_- k\le K_1\le f_+ k,\qquad (15-6\varepsilon)k\le K_2\le(16+8\varepsilon)k .
$$
The second pair follows by bounding $A_2/5$ and $B_2/4$ separately. Also $L+M$ and $L^2+M^2$ are enclosed using
$$
 LM=300/H,\quad (L+M)^2=4LM+\eta^2,\quad L^2+M^2=2LM+\eta^2 .
$$

The inequality $V_n\ge(1-s)K_n^2/s$ yields
$$
 V_1\ge f_-^2 l(5-\Theta-l),\qquad
 V_2\ge f_-^2 l(5-\Theta-l)\left(\frac{75-11\Theta}{5-\Theta}\right)^2 .
$$
Indeed $k(5-\theta-k)$ increases with $k$ here. The function $(5-\theta-k)((75-11\theta)/(5-\theta))^2$ decreases with $\theta$, since $40(5-\theta-k)<(5-\theta)(75-11\theta)$. For upper bounds, the uncentered second moments in the reference spectrum are at most $5k,1125k$ respectively by evaluating the ratios $5^2/5,4^2/4$ and $75^2/5,64^2/4$. Subtract the lower bounds for the squared means and use monotonicity of the resulting quadratics on $[3/5,5/4]$ to obtain
$$
 V_1\le 5f_+^2 K-f_-^2 K^2,\qquad
 V_2\le1125 f_+^2 K-(15-6\varepsilon)^2 K^2.
$$

## Diagonals and the retained plane

Put $D_2=(L+M)d+z$. This is the half-difference of the repeated diagonals of $G^2$, directly from the spectral expansion. The retained entries satisfy
$$
\begin{aligned}
 G_{uu}&=(L+M+K_1)/2+d,\\
 (G^2)_{uu}&=(L^2+M^2+K_2)/2+D_2,\\
 |G_{uw}|^2&=V_1/2-K_1 d+z,\\
 |(G^2)_{uw}|^2&=V_2/2-(L+M)K_2 d+((H+L)(H+M)-K_2)z.
\end{aligned}
$$
To see the last identities, subtract the two repeated diagonals of $G^{2n}$. Their half-difference is $(L^n+M^n)D_n+A_n B_n q$ where $D_1=d$. The squared diagonal entries of $G^n$ contribute $(L^n+M^n+K_n)D_n$, leaving the signed squared coupling difference. For the $ww$ entries the checker uses
$$
 G_{ww}\le10-l+\varepsilon,\qquad
 100-16K-20\varepsilon\le(G^2)_{ww}\le100-15l+20\varepsilon+\varepsilon^2 .
$$
This follows by comparing each spectral diagonal to its reference value.

Rephase so $G_{uw}=h>0$ and conjugate if needed so $(G^2)_{uw}=J+i e$ with $e\ge0$. Using $G^2=(H+L)G-HL I-\eta Rbb^*$ gives $J\ge(15-g)h-(1+g)(4+g)\sqrt S>0$ by the checked lower bound on $h$. This also bounds $e$ by $(1+g)(4+g)\sqrt S$. For a second estimate, before rephasing use the above orthonormal expansion of $b$, now with $u$ first and $\chi=|a_u|^2/s$. It gives $|\Im G_{uw}|\le\eta\sqrt{s(1-\chi)\theta(1-\theta)}$. The identity $G^2=(L+M)G-LM I+TRaa^*$ therefore gives
$$
 eh\le TR\eta\,s\sqrt{1-s}/4
 \le (5+g)(4+g)(1+g)S\sqrt{1-l/5}/4 .
$$
Take the better upper bound on $e$ and subtract its square in the lower bound on $J^2$.

## Correlation and exact replay

Keep $d=p+\lambda(P-p)$ with $0\le\lambda\le1$ and substitute $z=r-\beta d$ in all entries. For the squared couplings take signed interval endpoints on every coefficient. The resulting lower bounds are minima of affine functions of $d$, hence concave. The upper bounds are maxima of affine functions and convex. The lower bound for $h$ decreases with $d$, so its endpoint at $P$ suffices in the phase estimates above.

Downward square roots of the lower bounds at $p,P$ give a lower chord for each coupling. Write these as $h\ge h_0-\lambda\delta_h$, $J\ge J_0-\lambda\delta_J$. For an upper chord on a squared coupling with endpoint values $f_0,f_1$, the corresponding coupling plus $\lambda\delta$ is at most
$$
 \tfrac12(a+\max(f_0/a,f_1/a+2\delta))
$$
for any $a>0$, by the arithmetic-geometric mean inequality. The checker also uses the upper bounds $\sqrt{V_n}+\delta$ with the variance endpoints above. The diagonal increments over $p$ are $\lambda(P-p)$ and $\lambda(L+M-\beta)(P-p)$. The checker takes signed endpoints in the latter coefficient and minimizes the combined linear corrections in $\lambda$ at zero or one.

The [projected fifth-outcome test](../../round35/qubit/PROOF.md#trace-tests-and-projected-fifth-outcomes) now applies to the actual entries. Its determinant constant remains 300. Each old axis pair must pass either a strict trace-product test or an affine bound on the entire projected fifth sphere whose mean against $G^2$ exceeds 300. All witnesses are tested with the shared value of $\lambda$ within each trace. This argument does not assume that $G$ preserves the companion plane.

Run `python3 -B round36/qubit/verify.py` from the project directory with Python 3.9 or later and a C++17 compiler supporting signed 128-bit integers. The [driver](verify.py) computes rational endpoints with directed square roots in units of $10^{-12}$ and sends outward bounds in millionths to the [sphere checker](../cover.cpp). `JOBS` controls the six default workers and `CXX` selects the compiler. The [integer comparisons and arithmetic bounds](../../round35/qubit/PROOF.md#replay) are unchanged for this mode, since the upper limits 8 and 3 on the first diagonal and coupling intercepts are retained. Only proposals use floating point. Every cell and all patches must pass, including their boundaries.

| Reference $k$ in thousandths | Cells | Axis-pair patches | Via the pure fifth test |
|---|---:|---:|---:|
| 600–650 | 49 | 921,879 | 510,704 |
| 650–780 | 31 | 477,132 | 268,931 |
| 780–1250 | 31 | 228,234 | 104,721 |
| **Total** | **111** | **1,627,245** | **884,356** |

The counts describe one successful replay and may vary with compiler-dependent proposals.
