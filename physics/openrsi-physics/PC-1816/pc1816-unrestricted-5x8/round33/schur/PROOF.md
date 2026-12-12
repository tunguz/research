# Two covers of the companion planes at the symmetric marginal

Let $u,v$ be orthogonal repeated qutrit rays with common perpendicular $w$. The first four bases consist of two bases through each repeated ray. Their companion bases are arbitrary and complex. The fifth Alice POVM and every member of any finite family of Bob POVMs can be arbitrary finite measurements.

**Theorem.** In the ordered frame $(u,v,w)$ define
$$
 a=(1,1,\sqrt{38})/\sqrt{40},\qquad b=(1,-1,0)/\sqrt2,
 \qquad G_0=5I+5aa^*+bb^*.
$$
If Alice's trace-one marginal $\rho$ satisfies
$$
 \left\|\rho-G_0/21\right\|_{\rm op}\le1/840,
$$
every perfect quantum strategy with these measurements admits a perfect classical strategy. The statement applies to mixed and pure states and allows the spectrum to vary in the ball. At its center $|a_w|^2=19/20$ and neither repeated ray is a marginal eigenray.

## The same fifth outcome

Set $G=21\rho$, $D=\det G$. Suppose no perfect classical strategy exists. Every Alice word must be excluded at some Bob setting. Conditioning on its outcomes and grouping positive summands by a selected Alice ray that they annihilate yields a decomposition of $G$ on the selected perpendiculars. This remains necessary for every word after refining the fifth measurement into effects $p_f ff^*$ with unit $f$, since the support of each refined effect lies in the original support. [Word argument](../../round16/planes/PROOF.md)

Take a Hermitian $H$ with one negative eigenvalue such that in **each** old basis a ray can be selected with nonnegative compression of $H$ on its perpendicular. Write $T=\operatorname{tr}(GH)<0$ and $M=G^{1/2}HG^{1/2}$. For any fifth ray $f$ used with these four choices, let $X$ be the fifth word summand. Then $0\le X\le G$, $Xf=0$ and $\operatorname{tr}(HX)\le T$. Thus $G^{-1/2}XG^{-1/2}$ is a positive contraction on $(G^{1/2}f)^\perp$ with pairing at most $T$ against the compression of $M$. Its smaller compressed eigenvalue must be at most $T$, since $M$ has at most one negative eigenvalue. Its larger compressed eigenvalue is nonnegative. The determinant of the compression of $M-TI$ is therefore nonpositive. Using $\operatorname{adj}(M-TI)=\operatorname{adj}(M)+TM$ gives the pointwise condition
$$
 T(Gf)^*H(Gf)+D f^*\operatorname{adj}(H)f\le0. \tag{1}
$$
In particular the same $f$ appears in both companion planes when $H$ couples them. Summing (1) against $p_f$ and using $\sum_f p_f ff^*=I$ requires
$$
 TS\le-D\sigma_2(H),\qquad S=\operatorname{tr}(G^2H), \tag{2}
$$
where $\sigma_2$ is the sum of the principal minors of order two. These are the [fifth-ray determinant test](../../round23/planar/PROOF.md) and its [summed form](../../round31/padded/PROOF.md). Here the two planes are combined **before** this sum is taken.

## The two lists

For a repeated coordinate $i$ write $j$ for the other one. A companion plane $(i,w)$ has two bases from the two settings containing $j$. A list entry $(x,y,z,t)$ represents the Hermitian matrix
$$
 L=\begin{pmatrix}-z-t&x+\mathrm i y\\x-\mathrm i y&z-t\end{pmatrix},\qquad t\ge0.
$$
With $w$ the north Bloch pole, a basis of unoriented axis $A$ has a member $g$ with nonnegative expectation for $L$ precisely if $|(x,y,z)\cdot A|\ge t$. Select the companion orthogonal to $g$. Its perpendicular is $\operatorname{span}(j,g)$. An entry must work on the two axes of this plane simultaneously.

An **ordinary** entry has $z\ge t$ and $x^2+y^2+z^2>t^2$. Extend $L$ by zero on $j$ to form $H$ and choose $i$ twice from the settings containing $i$. These two selections have nonnegative compression because $H_{ww}\ge0$. The other two have nonnegative compression by the axis tests. This $H$ has one negative eigenvalue and $-\sigma_2(H)=x^2+y^2+z^2-t^2$.

For the remaining entries $z\le-t$ and $t-z>0$. Divide by $t-z$ to obtain
$$
 L_i=\begin{pmatrix}\alpha_i&\zeta_i\\\bar\zeta_i&-1\end{pmatrix},\qquad
 \alpha_i=\frac{-z-t}{t-z},\qquad \zeta_i=\frac{x+\mathrm i y}{t-z},\qquad
 r_i=|\zeta_i|.
$$
An entry is **regular** when $\alpha_i>0$ and **extreme** when $\alpha_i=0$. The extreme entries require $r_i>0$.

The first list covers every axis pair with ordinary, regular or extreme entries. The second list independently covers every axis pair with only ordinary or regular entries. The symmetry of the center allows either list to be used in either plane.

1. Apply the first list in both planes. An ordinary entry is already sufficient.
2. If both first-list entries are extreme, use the extreme construction below.
3. Otherwise keep a first-list regular entry on one plane. Apply the second list to the other plane. Its ordinary entries suffice alone, and **every** second-list regular entry works with **every** first-list regular entry.

Thus one need never combine an extreme entry with a regular one. A second pass on one plane provides a different choice for that very same geometry.

## Combining two regular entries

Use $i=1,2$ for the two repeated coordinates. Let $d_i=r_i^2/\alpha_i$, $F=1+d_1+d_2$. The [regular construction](../../round32/joint/PROOF.md) gives
$$
 H=\begin{pmatrix}
 \alpha_1(1+d_2)&-\zeta_1\bar\zeta_2&\zeta_1\\
 -\bar\zeta_1\zeta_2&\alpha_2(1+d_1)&\zeta_2\\
 \bar\zeta_1&\bar\zeta_2&-1
 \end{pmatrix}.
$$
The anchor block on $(u,v)$ has determinant $\alpha_1\alpha_2 F>0$ and positive diagonal. Eliminating $j$ gives Schur complement $F L_i/(1+d_i)$ on $(i,w)$. Therefore nonnegative expectation on $g$ yields nonnegative compression on $\operatorname{span}(j,g)$. This works in all four old slots at once. The cost is $-\sigma_2(H)=F(\alpha_1+\alpha_2-\alpha_1\alpha_2)$.

## Combining two extreme entries

For two zero values of $\alpha_i$ use
$$
 H=\begin{pmatrix}
 r_1r_2&-\zeta_1\bar\zeta_2&\zeta_1\\
 -\bar\zeta_1\zeta_2&r_1r_2&\zeta_2\\
 \bar\zeta_1&\bar\zeta_2&-1
 \end{pmatrix}.
$$
The anchor block is now positive semidefinite of rank one. Each of its diagonal entries is strictly positive, so either coordinate can still be eliminated. The Schur complement after eliminating $j$ is exactly $(1+r_j/r_i)L_i$. In particular its upper-left entry is zero and its off-diagonal is $(1+r_j/r_i)\zeta_i$. As in the regular case this imposes all four compressions and gives one negative eigenvalue of $H$ by the positive semidefinite anchor block and $H_{ww}<0$. Here
$$
 -\sigma_2(H)=r_1^2+r_2^2+2r_1r_2=(r_1+r_2)^2.
$$

## Uniform trace estimates

Put $\delta=21/840=1/40$. The ordered eigenvalues of $G$ lie within $\delta$ of $5,6,10$ by the operator norm bound. In particular $G$ is positive definite. For smallest and largest eigenvalues $p,q$, the function $pq(21-p-q)$ increases in $p$ and decreases in $q$ throughout the enclosing rectangle. Hence
$$
 D\le 6(5+\delta)(10-\delta)\le300+30\delta=:D_*,\qquad
 \|G^2-G_0^2\|_{\rm op}\le (20+\delta)\delta .
$$
Consequently lower bounds $P,Q$ on $-\operatorname{tr}(G_0 H),-\operatorname{tr}(G_0^2H)$ and an upper bound $N$ on the trace norm of $H$ give lower bounds $P-\delta N$ and $Q-(20+\delta)\delta N$ on the two negative traces. The verifier requires both to be positive and their product to be strictly larger than $D_*(-\sigma_2(H))$.

The two center matrices have common anchor diagonal, $ww$ diagonal, $iw$ coupling and $uv$ coupling respectively given by
$$
 (45/8,39/4,h,-3/8),\qquad (259/8,385/4,15h,-29/8),\qquad h=\sqrt{38}/8 .
$$
For an ordinary entry use the direct negative traces
$$
 P=(45/8)(z+t)-(39/4)(z-t)-2hx,\qquad
 Q=(259/8)(z+t)-(385/4)(z-t)-30hx
$$
and $N=2\sqrt{x^2+y^2+z^2}$.

For a regular pair write $e=\alpha_1(1+d_2)+\alpha_2(1+d_1)$ and $X=\Re(\zeta_1+\zeta_2)$. Use
$$
 P=39/4-(45/8)e-2hX-(3/4)r_1 r_2,\qquad
 Q=385/4-(259/8)e-30hX-(29/4)r_1r_2,
$$
bounding the anchor coupling by its magnitude. Use $N=e+\sqrt{1+4(r_1^2+r_2^2)}$. Indeed, subtracting the positive semidefinite anchor block leaves a matrix with one zero eigenvalue and two eigenvalues of opposite signs whose difference is the displayed radical.

For an extreme pair take $e=2r_1r_2$ in the same formulas, using $N\le 1+3(r_1^2+r_2^2)$ by the tangent bound for the square root. It suffices to verify each extreme entry paired with itself. The lower bounds on the negative traces after perturbation for a mixed pair are at least the respective averages for the two self pairs, by $2r_1r_2\le r_1^2+r_2^2$. If these self bounds are $P_i',Q_i'>0$ and $P_i'Q_i'>4D_*r_i^2$, Cauchy–Schwarz gives
$$
 \frac{P_1'+P_2'}2\frac{Q_1'+Q_2'}2
 \ge\left(\frac{\sqrt{P_1'Q_1'}+\sqrt{P_2'Q_2'}}2\right)^2
 >D_*(r_1+r_2)^2.
$$
This proves strict violation for every mixed extreme pair.

## Exact replay

Run `python3 -B verify.py` here using the Python standard library. The [archive](forms.txt) has two consecutive lists. Each starts with the number of entries followed by rows $x,y,z,t$ of integers. The [verifier](verify.py) derives every matrix and bound directly, with rational arithmetic and outward square roots using integer square roots in units of $10^{-12}$. The search used integer grids of normals and adjusted thresholds. The replay requires no search assumptions.

An unoriented axis always has a representative on a positive cube face. Begin with all six unordered pairs of these three faces, including repetitions. On each square patch, a fixed signed inequality $\pm(x,y,z)\cdot q\ge t\|q\|$ at the four raw corners implies the inequality everywhere after normalization by convexity. Threshold zero admits every patch. If no common entry is found on a patch pair, quarter the less subdivided patch and check all four children. Reaching the depth bound without success fails the replay.

| List | Ordinary | Extreme | Regular | Closed patch pairs | Maximum total depth |
|---|---:|---:|---:|---:|---:|
| First | 316 | 40 | 117 | 8,445 | 16 |
| Second | 360 | 0 | 235 | 13,161 | 17 |

The replay checks all 27,495 regular cross pairs and all 40 extreme self bounds. This covers the axis boundaries, coincident or degenerate companion choices and arbitrary phases, with no eigenvector condition on the repeated rays.
