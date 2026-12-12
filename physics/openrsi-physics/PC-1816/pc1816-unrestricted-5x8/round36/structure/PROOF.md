# The top eigenray constraint under spectral perturbations

Let $u,v$ be the perpendicular repeated rays and $w$ their common perpendicular. Two old bases pass through each repeated ray. Allow arbitrary complex companions, any finite fifth Alice POVM and any finite family of finite Bob POVMs. The shared state can be mixed.

**Theorem.** Let $G$ be a positive scalar multiple of Alice's marginal with $\det G=300$. Let its eigenvalues be $\mu_1,\mu_2,\mu_3$ in increasing order and assume
$$
 |\mu_1-5|\le 1/20,\quad |\mu_2-6|\le 1/20,\quad |\mu_3-10|\le 1/20 .
$$
If the unit top eigenvector $a$ satisfies $C=|a_w|^2\le3/4$, every perfect quantum strategy admits a perfect classical strategy. No trace condition on $G$ is needed.

This extends the [Round 32 trace proof](../../round32/structure/PROOF.md). Near $C=3/4$, different witnesses on a given pair of companion bases need to respect one common entry of the middle eigenprojector. Three intervals for this entry suffice.

## A necessary trace inequality

Suppose no perfect classical strategy exists. Every Alice word must be excludable by some Bob setting. Refine the fifth measurement into rank-one effects $p_f ff^*$ with $\sum_f p_f ff^*=I$. Grouping Bob's conditional positive matrices by a selected Alice ray that they annihilate gives a decomposition of $G$ on the selected perpendiculars. This remains necessary after refinement, since a positive matrix annihilating the original effect annihilates its entire range.

For any Hermitian $H$ with one negative eigenvalue that admits nonnegative compression to one selected perpendicular in each of the four old settings, put $T=-\operatorname{tr}(GH)$ and $S=-\operatorname{tr}(G^2H)$. When $T>0$, the [fifth-outcome determinant argument](../../round33/schur/PROOF.md#the-same-fifth-outcome) requires
$$
 TS\le -\det(G)\,\sigma_2(H),
$$
where $\sigma_2(H)$ is the sum of the principal minors of order two. The derivation is homogeneous in $G$, since scaling $G$ multiplies both sides by the cube of the scale factor.

Swap $u,v$ to ensure $R=|a_u|^2\ge(1-C)/2$ and choose phases so $a_u=\sqrt R$, $a_w=\sqrt C$. Write $b$ for the middle eigenvector. Simultaneous complex conjugation, if needed, makes $\Im(b_u\bar b_w)\ge0$ without changing any zero or positivity constraint. Put $r=\Re(b_u\bar b_w)$, so $|r|\le1/2$.

On the $(u,w)$ plane take
$$
 H=\begin{pmatrix}-z-t&x+iy\\x-iy&z-t\end{pmatrix},
 \qquad 0\le t\le z,\quad \Delta=x^2+y^2+z^2-t^2>0,
$$
extended by zero on $v$. This gives one negative eigenvalue and $\sigma_2(H)=-\Delta$. Select $u$ twice in the settings containing it. Their compression is nonnegative by $z\ge t$. For each companion basis in the $(u,w)$ plane with unoriented Bloch axis $A$ and north pole $w$, one member has nonnegative expectation precisely when $|(x,y,z)\cdot A|\ge t$. Selecting its mate then gives a nonnegative compression. It remains to exhibit a common such $H$ for every pair of axes, with $T,S>0$ and $TS>300\Delta$.

## Bounds on the eigenvector expectations

The top expectation is
$$
 F=a^*Ha=(z-t)C-(z+t)R+2x\sqrt{RC}.
$$
For $l\le C\le h$ and $x\le0$, the maximum at fixed $C$ is attained at $R=(1-C)/2$. This gives the convex function
$$
 f(C)=\big[z(3C-1)-t(1+C)\big]/2+x\sqrt{2C(1-C)} .
$$
Use $F_* = \max(f(l),f(h))$. For $x>0$ drop the upper constraint $R\le1-C$, then set $C=h$ since this increases $F$ at fixed $R$ and relaxes the lower constraint on $R$. Maximization in $\sqrt R$ gives $f(h)$ if $2x^2h\le(z+t)^2(1-h)$, and $h(z-t+x^2/(z+t))$ otherwise. Taking the maximum of both endpoint values in the first case remains safe. The verifier rejects any form requiring a zero denominator.

For the middle expectation $b^*Hb$ replace $y$ by $y_+=\max(y,0)$. This only increases the expectation in the chosen conjugation, leaving $F$ unchanged. The modified matrix compressed to $a^\perp$ has trace $-2t-F$ and determinant $-(1-R-C)\Delta_+$, where $\Delta_+=x^2+y_+^2+z^2-t^2\ge0$. The determinant follows by evaluating its adjugate on $a$. The larger eigenvalue gives
$$
 b^*Hb\le m(F,L)=\frac{-2t-F+\sqrt{(2t+F)^2+4L\Delta_+}}2,
 \qquad L=1-R-C\le L_*=(1-l)/2 .
$$

A second bound uses $|b_w|^2\le1-C\le s_*=1-l$. Put $I_b=\Im(b_u\bar b_w)\ge0$. Then $|b_u|^2\ge(r^2+I_b^2)/s_*$, including when $b_w=0$. If $z+t>0$, maximizing the resulting quadratic in $I_b$ gives
$$
 b^*Hb\le (z-t)s_*+2xr-\frac{(z+t)r^2}{s_*}+\frac{s_*y_+^2}{z+t}.
$$
On an interval $r_-\le r\le r_+$ the maximum $B$ of this expression occurs at $xs_* /(z+t)$ clipped to the interval. For $z+t=0$ omit this second bound.

## Combining the bounds without fixing the trace

For $p=1,2$ we have
$$
 \operatorname{tr}(G^pH)=-2t\mu_1^p+(\mu_3^p-\mu_1^p)F
                     +(\mu_2^p-\mu_1^p)b^*Hb .
$$
The function $m(F,L)$ is nondecreasing in $L$, and increasing $F$ by $d\ge0$ lowers $m$ by at most $d$ by the reverse triangle inequality. These properties also hold for $\min(m(F,L),B)$. Because $\mu_3^p>\mu_2^p>\mu_1^p$, substituting this bound before increasing $F$ to $F_*$ and $L$ to $L_*$ gives an upper bound on each trace. In particular, the quantity
$$
 M=\min(m(F_*,L_*),B)
$$
is used in the **combined** estimate. It need not bound the middle expectation by itself at smaller $F$.

Set $(q_1,q_2,q_3)=(-2t-F_*-M,M,F_*)$. For each $q_i$ let $e_i$ be the upper endpoint of the corresponding eigenvalue interval when $q_i>0$ and the lower endpoint otherwise. Then $-\sum_i q_i e_i$ and $-\sum_i q_i e_i^2$ are lower bounds on $T,S$. They allow independent endpoint choices even though the determinant is fixed. The determinant constraint is used in the threshold $300\Delta$.

## Exact replay

Run `python3 -B round36/structure/verify.py` from the project directory. Only the Python standard library is needed. The [archive](forms.json) gives each box as $1000l,1000h,1000r_-,1000r_+$ followed by integer rows $x,y,z,t$. The search used cube shells, a proposed threshold by bisection, and greedy removal of redundant directions. The [verifier](verify.py) checks the partition and every row independently. It rounds $F_*$ and $M$ upward in units of $10^{-12}$ using integer square roots, with the sign of $x$ accounted for in the endpoint radical. It computes the clipped quadratic maximum with rational arithmetic. The strict product comparison uses integers after clearing denominators.

An unoriented axis has a representative on one of the three positive faces of a cube, normalized to the unit sphere. Start with the six unordered pairs of faces including repetitions. For a positive threshold, a single sign of $\pm(x,y,z)\cdot P\ge t\|P\|$ on the four raw corners $P$ of a patch suffices throughout by convexity. Threshold zero admits every patch. A pair must have a common form. On failure, the checker quarters the less subdivided patch and tests all four children. Reaching the depth limit without a certificate rejects the replay.

| $1000C$ | $1000r$ | Forms | Closed axis pairs | Maximum total depth |
|---|---|---:|---:|---:|
| 0–250 | −500 to 500 | 67 | 1,551 | 10 |
| 250–550 | −500 to 500 | 57 | 621 | 7 |
| 550–700 | −500 to 500 | 169 | 4,221 | 15 |
| 700–750 | −500 to −245 | 267 | 6,441 | 13 |
| 700–750 | −245 to −135 | 317 | 8,820 | 15 |
| 700–750 | −135 to 500 | 239 | 5,541 | 13 |
| **Total** | | **1,116** | **27,195** | **15** |
