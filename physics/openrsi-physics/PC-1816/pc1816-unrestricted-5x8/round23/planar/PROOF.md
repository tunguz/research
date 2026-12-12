# A free fifth basis at the perpendicular type-3 profile

Let $u,v$ be the two perpendicular anchors and $w$ their common perpendicular. The two bases through $v$ have companion pairs in $(u,w)$, and the two through $u$ have pairs in $(v,w)$. The axial tilt $t\in[0,1]$ is the absolute axial Bloch component of a companion pair. Its nearer ray to either coordinate has squared overlap $(1+t)/2$. The fifth basis is arbitrary throughout. Every viable trace-one marginal $G$ must have a positive decomposition on the selected perpendiculars of each word. Singular marginals already fail this condition. These facts hold for mixed shared states and any finite collection of Bob POVMs. [Conditional decomposition](../../round16/planes/PROOF.md)

## Aligned companions exclude every state

For any unit vector $e$, choose one ray in each of the first four bases at projector distance at most $d<1$ from $e$. Write $g_e=e^*Ge$. For each fifth ray $f$, take a positive decomposition of this five-letter word and combine its first four terms into $S_f$. Then $0\preceq S_f\preceq G$ and $S_f f=Gf$. On the perpendicular to any selected ray the squared overlap with $e$ is at most $d^2$. Each positive term, and hence their sum, obeys
$$
 e^*S_f e\le d^2\operatorname{tr}S_f\quad\Longrightarrow\quad
 e^*S_f e\le\frac{d^2}{1-d^2}\operatorname{tr}[(I-ee^*)S_f]
 \le \frac{d^2}{1-d^2}(1-g_e).
$$
Cauchy–Schwarz for $S_f$ bounds $|e^*Gf|^2\le(e^*S_f e)(f^*Gf)$. Sum over the fifth basis to obtain
$$
 g_e^2\le\|Ge\|^2\le\frac{d^2}{1-d^2}(1-g_e). \tag{1}
$$
Let $d_u^2=(1-\min(t_{u1},t_{u2}))/2$, indexing by companion plane, and similarly $d_v^2$. For $e=u,v,w$, valid distances are $d_u,d_v,\max(d_u,d_v)$, respectively. This excludes every state whenever the three nonnegative roots of the population quadratics in (1) sum to less than one. Equality also excludes. The three bounds must then saturate and $\|Ge\|=g_e$ forces $G$ diagonal. Its $w$ population equals the larger anchor population, contradicting the [Round 22 diagonal bound](../../round22/endpoint/PROOF.md).

In particular, when **all four tilts are at least $5/7$**, all $d^2\le1/7$. Formula (1) gives $g_e\le1/3$ for each coordinate, which forces equality. This excludes every marginal for arbitrary companion azimuths and every fifth basis.

## An arbitrary-eigenbasis upper bound on the common perpendicular

For each of the first four bases choose a companion whose squared $w$ overlap is at least $1/2$. The perpendicular qubit line has nonnegative expectation under $H=I-2ww^*$, and the orthogonal anchor has expectation one. The four selected perpendiculars thus have positive semidefinite compression. If $T=\operatorname{tr}(GH)<0$, viability implies, for each fifth ray $f$,
$$
 f^*[GHGHG+\sigma_2(GH)G]f\le 0. \tag{2}
$$
Indeed, conjugate the positive decomposition by $G^{-1/2}$. The fifth term is an effect on $(G^{1/2}f)^\perp$. Its pairing with $K=G^{1/2}HG^{1/2}$ is at most $T$. Interlacing gives at most one negative eigenvalue of that compression. Its smaller eigenvalue is at most $T$, while its larger is nonnegative. Its compression after shifting by $TI$ therefore has nonpositive determinant. The adjugate identity $\operatorname{adj}(K-TI)=K^2+\sigma_2(K)I$ yields (2). The same argument applies to a rank-two indefinite $H$ nonnegative on the chosen perpendiculars. [Round 22 planar version](../../round22/endpoint/PROOF.md)

Write $G=\left(\begin{smallmatrix}A&b\\ b^*&q\end{smallmatrix}\right)$ in $(u,v);w$ order and $s=\operatorname{tr}A$. The sum $B(G)$ of the three left sides of (2) obeys
$$
 B(G)=B(A\oplus q)+b^*(sI-A)b\ge B(A\oplus q).
$$
Write $x,y$ for the eigenvalues of $A/q$, and $z=x+y$. Expansion gives
$$
 B(A\oplus q)/q^3=(1-z)(1-z^2)+(1-2z)xy.
$$
For $0<z\le1/2$ this is positive. For $1/2\le z<(\sqrt{17}-1)/4$, $xy\le z^2/4$ gives the positive lower bound $(1-z/2)(1-z/2-z^2)$. In both cases $T=q(z-1)<0$, contradicting (2). Thus for **all companion geometries, fifth bases and marginal eigenbases**
$$
 g_w\le\frac{4}{3+\sqrt{17}}. \tag{3}
$$
In particular an anchor-diagonal viable marginal rescaled to $\operatorname{diag}(x,y,1)$ must have $x+y>3/4$.

## Disks from planar forms

For $P=v^\perp$, take a Hermitian $H$ supported on $P$ with one positive and one negative eigenvalue. Set $A=PGP|_P$. Cayley–Hamilton on $P$ gives $HAH=T H-\det(A)\det(H|_P)A^{-1}$ and $\sigma_2(GH)=\det(A)\det(H|_P)$. The Schur complement identity $G-GPA^{-1}PG=[\det(G)/\det(A)]vv^*$ reduces (2) to
$$
 T(Gf)^*H(Gf)+\det(G)\det(H|_P)|f_v|^2\le0. \tag{4}
$$
Use $G=\operatorname{diag}(x,y,1)$, exploiting homogeneity. On $P=(u,w)$ put $H_{uu}=-1,H_{ww}=0,H_{uw}=\zeta$. Its compression on $u^\perp$ is nonnegative and $T=-x$. In each companion basis in $P$, one ray has nonnegative expectation when
$$
 \left|-t_j+2\sqrt{1-t_j^2}\operatorname{Re}(\zeta e^{i\phi_j})\right|\ge1,
$$
where $\phi_j$ is the corresponding azimuth. Select the other ray in this basis and select $u$ twice from the bases through $u$. The failure region for pair $j$ is an open strip of width $\ell_j=1/\sqrt{1-t_j^2}$ for $t_j<1$. At $t_j=1$ it is empty, so set $\ell_j=0$. Write $U=|f_u|^2,\ V=|f_v|^2,\ W=|f_w|^2$. Equation (4) outside the strips requires
$$
 yV|\zeta|^2+2x\operatorname{Re}(\zeta\bar f_u f_w)-x^2 U\ge0. \tag{5}
$$
At $\zeta=0$ the form is negative of a projector. If this point is admissible all four selected perpendiculars annihilate $u$. Formula (2) still follows from the same compression proof. When $U,V>0$, the negative region of (5) is a disk of radius $R_u=(x/y)\sqrt{U(W+yV)}/V$.

If two open strips cover an open disk of radius $R$, their half-widths $b_i$ obey $R\le b_1+b_2$. Let $p$ be its center and $n_i,c_i$ unit normals and offsets of the strips. Maximize $|p+\sum_i\epsilon_i b_i n_i|^2-2\sum_i\epsilon_i b_i c_i$ over signs. Comparing a single sign flip shows $\epsilon_i(n_i\cdot Z-c_i)\ge b_i$ for $Z=p+\sum_i\epsilon_i b_i n_i$. Thus $Z$ is outside both strips at distance at most $\sum_i b_i$ from $p$. Empty strips can be dropped.

Set $L_u=(\ell_{u1}+\ell_{u2})/2$ and define $L_v$ similarly. Pick a fifth ray with $W\ge1/3$. For $U,V>0$, use both (5) and its anchor-exchanged version. The disk bound and arithmetic-geometric mean inequality give
$$
 L_uL_v\ge R_uR_v=\sqrt{\frac{(W+yV)(W+xU)}{UV}}
 \ge\frac{W}{\sqrt{UV}}+\sqrt{xy}\ge1+\sqrt{xy}. \tag{6}
$$
If $U=0<V$, the exchanged (5) has a nonzero linear term and no quadratic term. Its negative half-plane cannot be covered by two finite-width strips, since it contains unbounded rays nonparallel to either strip. The same holds for $V=0<U$. If $U=V=0$ the fifth basis contains $w$, which [excludes every state](../../round22/endpoint/FIFTH.md). Therefore (6) is necessary for every viable diagonal marginal and geometry.

## Unbiased and moderately tilted companions

Let $a=\min(t_{u1},t_{u2})<1$ and rotate the smaller-tilt Bloch axis to $m_1=(\sqrt{1-a^2},0,a)$. Put $d=\sqrt{(1-a)/(3-a)}$, $X=d\sqrt{(1+a)/(1-a)}$. The vectors with absolute components $(X,d,d)$ are unit. Every sign choice has absolute dot product at least $d$ with $m_1$, since $\sqrt{1-a^2}X=(1+a)d$. Align the signs with the second axis to get absolute dot product at least $d$, then change global sign to take $n_z=-d$. The form $H=n\cdot\sigma-dI$ on $P$ has diagonal $(-2d,0)$ and determinant $-(1-d^2)$. It supplies a nonnegative qubit expectation in each companion pair. Select the perpendicular ray as above. Summing (4) over $f$ gives $4d^2x^3\le xy(1-d^2)$. Hence
$$
 y\ge2(1-a)x^2,\qquad x\ge2(1-a')y^2, \tag{7}
$$
where $a'$ is the other plane's smaller tilt. The zero right side covers tilt one. [Sign construction in Round 17](../../round17/type39/PROOF.md)

Suppose **all four tilts are at most $1/2$**. Then $L_uL_v\le4/3$. Swap the anchors so $x\ge y$. By (7), $y\ge x^2$. If $x\ge1/2$, then $xy\ge1/8$. Otherwise $3/8<x<1/2$ since $x+y>3/4$ by (3), so $xy>x(3/4-x)\ge1/8$. Thus $1+\sqrt{xy}>4/3$, contradicting (6). This excludes **every anchor-diagonal marginal throughout this sector**, with independent companion azimuths and any fifth basis.

There is also a uniform open neighbourhood in joint geometry and marginal space about this entire excluded sector. The projectors, diagonal simplex and bases are compact. Word viability is closed: each of the finitely many decompositions has positive summands of trace at most one, so a converging subsequence yields decompositions with the limiting supports. This argument supplies no numerical radius. [Exact replay](verify.py)

## Extending the diagonal sector to four tilts at most 16/25

A rational subdivision combines (3), (6) and (7) with two extra diagonal forms. As above take $G$ proportional to $\operatorname{diag}(x,y,1)$ and interchange anchors so $x\ge y$. The [Round 22 anchor-population bound](../../round22/endpoint/PROOF.md) gives $x<9/10$. Denote the two smaller within-plane tilts by $a,b$ and put $\alpha=(1-a)/(1+a)$, $\beta=(1-b)/(1+b)$.

For $H=\operatorname{diag}(\alpha,\beta,-1)$, select a nearer-to-$w$ ray from every old companion pair. The orthogonal qubit ray in the first plane has squared $w$ component at most $\alpha$ times its squared $u$ component, and the second plane has the corresponding property with $\beta$. The remaining anchor has nonnegative expectation and no coupling to this qubit ray. Thus all four selected perpendiculars have positive semidefinite compression. Summing (2) requires, whenever $\alpha x+\beta y<1$,
$$
 1+\alpha^2x^3+\beta^2y^3
  +(1+x+y)(\alpha\beta xy-\alpha x-\beta y)\le0.
$$
For $H=\operatorname{diag}(-1,0,\alpha)$, select $u$ twice and the nearer-to-$u$ companion twice. The perpendicular qubit line now has squared $u$ component at most $\alpha$ times its squared $w$ component. Summing (4) requires $(x-\alpha)(x^2-\alpha)\le \alpha xy$ when $x>\alpha$. Exchange the anchors for the second planar inequality.

On each closed box for $(x,y,a,b)$, the two-disk bound uses the actual upper limits on $a,b$ and the common cap $16/25$ on the other tilt of each plane. The checker evaluates upper and lower bounds with rational arithmetic, bounding each positive square root from below by a multiple of $10^{-5}$ via integer square root. All 3,227 leaves close. Hence **any four companion tilts at most $16/25$ exclude every anchor-diagonal marginal for every fifth basis**. The compactness argument above applies to this entire larger sector as well. [Exact subdivision](tilts.py)
