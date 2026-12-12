# An interior box with unequal slopes and two obtuse azimuths

Let $u,v$ be the repeated perpendicular rays and $w$ their common perpendicular. In the two bases through $u$, the respective nearer-to-$v$ amplitude slopes have centers $2/5,9/10$. In the bases through $v$, the nearer-to-$u$ slopes have centers $1/2,3/4$. A companion pair in $(h,w)$ has unnormalized rays $h+r e^{i\phi}w$ and $rh-e^{i\phi}w$; $r$ is the nearer-ray slope.

In each plane let $\alpha\in[0,\pi]$ be the smaller separation of the oriented azimuths of the two nearer rays. The centers of $t=\tan(\alpha/4)$ are $3/5$ in $u^\perp$ and $1/2$ in $v^\perp$. **Every independent change of at most $1/1000$ in each of these six coordinates is excluded** for every complex marginal, any finite fifth Alice POVM and any finite collection of Bob POVMs. The two azimuths are both obtuse throughout the box.

## Relative chirality

Assign the smaller slope in each plane to the first of its two settings. After independent diagonal rephasings of $v,u$ relative to $w$, the first and second nearer rays in that plane have phases $-\eta\alpha/2,+\eta\alpha/2$, with $\eta\in\{-1,1\}$. In particular $e^{i\alpha/2}=(1+it)/(1-it)$. Fix $\eta_u=1$ in the plane through $u$. Separate complex certificates check $\eta_v=1$ and $\eta_v=-1$ through $v$. Simultaneous complex conjugation of **all** rays, the would-be strategy, and the certificate covers the remaining two sign pairs. The bases can always be relabelled to put their slopes in the specified order. [Same relative orientation](certificate.json) · [Opposite relative orientation](opposite.json)

## Eliminating the marginal and the fifth measurement

For each four-setting word $W$, let $C_W$ be the sum of the positive cones on its chosen perpendiculars. Positive conditional decompositions for every fifth completion imply the existence of $S_W\in C_W$ with $G^2\preceq S_W\preceq G$, where $G$ is the common trace-one marginal. Specifically, refine the fifth POVM to $\omega_j P_{x_j}$, group the old-slot terms of the completed word into $E_j$, and write $G=E_j+F_j$ with $F_jx_j=0$. Taking $p_j=x_j^*Gx_j$ gives $p_j E_j\succeq GP_{x_j}G$ by Cauchy–Schwarz for $E_j$. Sum with weights $\omega_j$ to obtain the required bounds on $S_W=\sum_j\omega_jp_j E_j$. [Partial-word necessity](../../round23/sandwich/PROOF.md)

Each certificate uses seven partial words. Its positive multipliers $U_W,L_W$ make $H_W=U_W-L_W$ nonnegative on the selected perpendiculars. Thus $\operatorname{tr}(U_WG-L_WG^2)\ge0$. For $U=\sum_W U_W$, $L=\sum_W L_W$ and the archived rational Hermitian $X$, the verifier checks
$$
                     XL+LX-U-\operatorname{tr}(LX^2)I\succ0.
$$
Taking its expectation in $G$ and using $\operatorname{tr}(L(G-X)^2)\ge0$ gives $\operatorname{tr}(UG-LG^2)<0$, a contradiction. Both $X$ and the matrix test retain their complex off-diagonal entries.

## Exact interval replay

Labels 0 and 1 are $u,v$; the respective four old companion pairs are $(2,3),(4,5),(6,7),(8,9)$ with the nearer ray listed first. For a moving slot with signed half-phase coordinate $s=\pm t$, a spanning pair for its perpendicular consists of its fixed anchor and one of
$$
 r(1-is)h-(1+is)w,\qquad (1-is)h+r(1+is)w .
$$
The first vector applies to a selected nearer ray and the second to a selected farther ray. The pair of columns $Q(r,s)$ depends bilinearly on the two parameters. To check $Q^*H_WQ$ on the closed slot rectangle, expand $Q$ by bilinear interpolation of its four corners. Group the ordered corner-pair coefficients by the two sums of their corner indices. These are the nine Bernstein controls up to positive binomial factors. Each is a $2\times2$ Hermitian matrix, and exact Gaussian-integer determinants and upper-left entries certify strict positivity. The six box parameters vary independently because each selected perpendicular is tested throughout its own parameter rectangle. The checker also verifies both positive multipliers and the full tangent sign. [Standalone exact verifier](verify.py)
