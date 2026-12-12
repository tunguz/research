# Marginal spectra near the double-largest branch

Let the eigenvalues of the Alice marginal be proportional to $(1,1,1-d)$. **For every eigenbasis and every geometry of the perpendicular type-3 profile, all shared states in this spectrum are excluded when $0\le d\le1/5$ or $5/7\le d\le1$.** Thus the eigenvalue ratio of any viable full-rank marginal with a double largest eigenvalue must lie strictly between $5/4$ and $7/2$. The proof allows an arbitrary finite fifth Alice POVM and arbitrary finite Bob POVMs. [Exact verifier](spectrum.py)

The same exclusions extend to three distinct eigenvalues. Write the ordered spectrum as $(1+e,1,1-d)$ up to scaling. Each row allows the entire indicated closed interval in $d$, throughout all $e$ from zero to the listed upper bound.

| Interval for $d$ | Upper bound on $e$ | Closed cells |
|---|---:|---:|
| $[0,1/8]$ | $1/50$ | 47 |
| $[0,1/6]$ | $1/100$ | 111 |
| $[0,1/5]$ | $1/250$ | 394 |
| $[5/7,1]$ | $1/500$ | 106 |
| $[3/4,1]$ | $1/30$ | 122 |
| $[4/5,1]$ | $1/20$ | 34 |
| $[7/8,1]$ | $1/10$ | 34 |

## A scalar form of the summed fifth-outcome test

Write $G=I-dP_s$ for a unit vector $s$, using the freedom of positive scaling. For an old partial word let $H$ have one negative eigenvalue and nonnegative compressions on the selected perpendiculars. Put $T=\operatorname{tr}(GH)$. When $T<0$, viability requires
$$
 (2-d)T^2-(1-d)\operatorname{tr}(H)T+(1-d)\sigma_2(H)\le0. \tag{1}
$$
Here $\sigma_2$ is the sum of the pairwise eigenvalue products. To derive this, put $K=G^{1/2}HG^{1/2}$. Summing the necessary determinant inequality for each refined fifth outcome against its POVM weight gives $\operatorname{tr}(GK^2)+\operatorname{tr}(G)\sigma_2(K)\le0$. The determinant inequality follows by compressing $K$ to the perpendicular of the transformed fifth ray, using $\operatorname{adj}(K-TI)=K^2+\sigma_2(K)I$. At $d=1$ the independent rank-deficiency exclusion applies. [Summed determinant test](../../round22/endpoint/PROOF.md) · [POVM refinement](../../round26/eight/PROOF.md)

For $h=s^*Hs$, $k=s^*H^2s$ and $t=\operatorname{tr}H$, expansion gives
$$
 \operatorname{tr}(GK^2)=\operatorname{tr}(H^2)-(3d-d^2)k+d^2(2-d)h^2,
 \qquad \sigma_2(K)=\sigma_2(H)+d(k-th).
$$
Substitution of $T=t-dh$ gives (1), since the coefficient of $k$ cancels. This identity holds for general three-dimensional $H$.

## Traceless tests on all three coordinate planes

Write $p_i=|s_i|^2$, and use $w_0=|s_w|^2$ for the population on the common perpendicular. In either companion plane $(i,w)$ a traceless qubit form $H$ with eigenvalues $\pm1$ and $H_{ww}\ge0$, extended by zero, is admissible. Select $i$ twice in the two bases through $i$. In each remaining old basis choose the companion whose mate has nonnegative expectation, possible since their two expectations sum to zero.

Among these forms the maximum $s^*Hs$ is $L(p_i,w_0)=p_i+w_0$ for $w_0\ge p_i$, and $2\sqrt{p_iw_0}$ for $w_0<p_i$. Indeed choose the coupling phase to maximize the cross term. With $c=H_{ww}\in[0,1]$, the expectation is $c(w_0-p_i)+2\sqrt{1-c^2}\sqrt{p_iw_0}$. Also the word selecting both repeated anchors twice admits a form with zero diagonal and a unit coupling between $u,v$, with maximal expectation $2\sqrt{p_up_v}$. For these tests (1) requires
$$
 d^2(2-d)\max\{L(p_u,w_0)^2,L(p_v,w_0)^2,4p_up_v\}\le1-d. \tag{2}
$$
If $d=0$ or a tested expectation vanishes, its corresponding weak inequality is automatic.

## The alternative at a smaller anchor population

For any positive rational $z$ with $z^2\ge1/2$, write $b=1/(4z^2)$. The two companion bases in $(i,w)$ have smaller and larger amplitude slopes in $[0,1]$. If the larger squared slope is at most $b$, the form $H=\operatorname{diag}(-1,b)$ in this plane is admissible. Otherwise there is an admissible form with diagonal $(-1,0)$ and off-diagonal modulus $z$. Both forms are zero on the remaining anchor. The two-arc argument supplies the second phase for any relative companion azimuth. [Two-slope lemma](../../round27/planar/PROOF.md)

For the first form $-T=1-b-d(p_i-bw_0)$. For the second, $-T\ge1-d(p_i+2z\sqrt{p_iw_0})$. For either, put $D=-\sigma_2(H)$ and $t=\operatorname{tr}H$. The respective pairs $(t,D)$ are $(b-1,b)$ and $(-1,z^2)$. A positive lower bound $m\le -T$ excludes whenever the bracket is positive and
$$
 m[(2-d)m+(1-d)t]>(1-d)D. \tag{3}
$$
If both alternatives exclude, every choice of companion slopes is covered.

## Unequal upper eigenvalues

Write $G_e=G+eP_r$ where $r$ is any unit vector perpendicular to $s$. For any of the forms above put $S=\operatorname{tr}(G^2H)$ and $N\ge\lambda_{\max}(H)$. Since $G^2=(2-d)G-(1-d)I$, any lower bound $m$ on $-T$ gives $-S\ge (2-d)m+(1-d)t$. Under the perturbation, $-T_e\ge -T-eN$, $-S_e\ge -S-(2e+e^2)N$, and $\det G_e=(1+e)(1-d)$. For the traceless, diagonal and off-diagonal alternatives one can respectively take $N=1,b,z$. The last bound follows by adding a negative semidefinite diagonal to the form with off-diagonal $z$ and zero diagonal.

The necessary general trace inequality is $T_eS_e\le-\det(G_e)\sigma_2(H)$ when $T_e<0$. Indeed the trace of $G_e\operatorname{adj}(G_e H)$ equals $\det(G_e)\sigma_2(H)$ by the product rule for adjugates. Expanding this adjugate gives the same determinant test used to obtain (1). Thus a positive perturbed lower bound on each factor with product exceeding $(1+e)(1-d)D$ excludes that whole interval of $e$. [General trace identity](../ceiling/PROOF.md)

## Closed parameter cover and an interior limit

Relabel the anchors so that their populations in $s$ are $p_{\rm small}=q(1-w_0)/2$ and $p_{\rm large}=(1-q/2)(1-w_0)$ with $q\in[0,1]$. The endpoint $w_0=1$ permits any $q$. On each closed $(d,w_0,q)$ box the verifier bounds (2) from below, using the coordinatewise monotonicity of $L$ and $4p_up_v=q(2-q)(1-w_0)^2$. It tests (3) at the smaller population, rounding the square root up and both bracket terms down. The two branches must each prove a strict violation at the same rational $z$. Bisection of the closed box covers both children. The replay includes the upper-eigenvalue perturbation in each bound and checks the 848 closed cells across the seven rows.

For example the tests retain $d=1/2$, $p_u=p_v=5/12$ and $w_0=1/6$. The largest squared traceless expectation is $25/36$, which satisfies (2). For every $z\ge1/\sqrt2$ the second branch's lower bound on $-T$ is at most $19/24-\sqrt5/12<17/28$, since $14\sqrt5>31$. Even at $m=17/28$, the excess in (3) is at most $-1/1568$; the quadratic is convex between zero and this endpoint. This identifies a limitation of these geometry-independent inequalities. It gives no word decompositions or winning configuration at the example.
