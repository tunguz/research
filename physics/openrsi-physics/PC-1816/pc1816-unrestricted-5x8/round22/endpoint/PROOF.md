# Positivity with perpendicular repeated rays and an arbitrary fifth basis

Let the two repeated rays be orthogonal unit vectors $u,v$, and let $w$ span their common perpendicular. Each occurs in two of the five bases. The companion pairs can have any complex orientations and the fifth basis is free. Write $G$ for the trace-one Alice marginal. A perfect strategy would require a positive decomposition of $G$ for each word, with each summand supported perpendicular to a selected ray. This condition is necessary for mixed states, arbitrary Bob dimension and any number of finite Bob settings. Any marginal satisfying it for every word is positive definite. [Word decomposition and singular-state argument](../../round16/planes/PROOF.md)

At the four explicit reference bases, all spectra in the recorded marginal eigenbasis fail for every choice of fifth basis. Three planar matrices cover the entire normalized spectrum simplex with a joint projector-and-marginal radius $1/5000$. [All-spectrum positivity proof](FREE.md)

The following bounds test candidate marginals without specifying the fifth basis.

- **Spectral gap.** Every marginal with $\lambda_{\max}(G)/\lambda_{\min}(G)\le27/25$ is excluded. This covers the closed operator-norm ball $\|G-I/3\|_{\rm op}\le1/78$ in every marginal eigenbasis.
- **Anchor populations and coherences.** Let $g_s=s^*Gs$. If $g_u$ is the largest of $g_u,g_v,g_w$, viability requires $|u^*Gw|>g_u/20$. The same applies with $u,v$ exchanged. If the marginal is diagonal in $(u,v,w)$, viability requires $g_w>(10/9)\max(g_u,g_v)$.
- **All-state projector neighbourhood.** If the fifth basis has an outcome within projector distance $1/10000$ of $w$, or within $1/20000$ of either repeated ray, every marginal is excluded. The statement holds throughout a closed neighbourhood allowing all five bases to move from nominal bases with the two perpendicular repeated rays and the fifth through the corresponding axis. [Quantitative transfer](FIFTH.md)

## Summing positive decompositions over the free basis

In the plane $P=v^\perp$, select $u$ twice, one ray $a$ in the first companion pair through $v$ and one ray $b$ in the second. In the fifth basis vary the outcome $x$. Consider a Hermitian $H$ supported on $P$ with a positive and a negative eigenvalue on $P$. Require nonnegative compressions on the perpendiculars of $u,a,b$. Put $A=(PGP)|_P$ and $c=PGv$. If $T=\operatorname{tr}(AH)<0$, viability for all three fifth outcomes implies
$$
 T\operatorname{tr}(A^2H)+c^*HAHc\ \le\ -\det(A)\det(H|_P)\,g_v. \tag{1}
$$
All products of two-dimensional matrices in this formula use $H|_P$. The test may also be applied in $u^\perp$. Its derivation allows the three words to use different Bob measurements.

Indeed, conjugating a decomposition by $G^{-1/2}$ gives positive effects summing to $I$. Set $K=G^{1/2}HG^{1/2}$, so $\operatorname{tr}K=T$. For the effect $F$ belonging to $x$ one has $0\preceq F\preceq I$, $FG^{1/2}x=0$, and $\operatorname{tr}(KF)\le T$ since every other pairing is nonnegative. The compression of $K$ to $(G^{1/2}x)^\perp$ has at most one negative eigenvalue. Its smaller eigenvalue is at most $T$ and its larger one is nonnegative, so
$$
 x^*G^{1/2}\operatorname{adj}(K-TI)G^{1/2}x\le0.
$$
Sum over the complete fifth basis. The identity $\operatorname{adj}(K-TI)=K^2+\sigma_2(K)I$ uses the second elementary symmetric function of the eigenvalues. Here $\sigma_2(K)=\det A\det(H|_P)$ since the two nonzero eigenvalues of $K$ are those of $A^{1/2}(H|_P)A^{1/2}$. Also
$$
\operatorname{tr}(GK^2)=\operatorname{tr}(A^2HAH)+c^*HAHc .
$$
Cayley–Hamilton for the $2\times2$ matrix $AH$ gives $\operatorname{tr}(A^2HAH)=T\operatorname{tr}(A^2H)-\det(AH)\operatorname{tr}A$. Together these identities give (1).

## Two-dimensional witnesses across all companion rotations

Use the Bloch sphere in $P$ with $+z$ pointing toward $u$. For every $0<t<1/2$ the three unoriented axes of the coordinate pair and the two companion pairs admit a unit direction $n$ with each absolute dot product greater than $t$. The three bad spherical zones each have angular width $2\arcsin t$, with total less than $\pi$. Orient the common sign of $n$ so $n_z<-t$, and choose one ray in each companion pair with Bloch dot product less than $-t$. Then $H=n\cdot\sigma-tI$ on $P$, zero on $v$, has a nonnegative expectation on the perpendicular qubit line of each selection. Its full perpendicular plane compression is positive semidefinite. The direction can vary with $t$ and all inequalities below are uniform before taking $t\uparrow1/2$. [Jiang and Polyanskii, *Proof of László Fejes Tóth’s zone conjecture*](https://arxiv.org/abs/1703.10550) · [Three-zone application in Round 17](../../round17/type39/PROOF.md)

Let $m,M$ be the smaller and larger eigenvalues of $A$. By the eigenvalues $1-t,-1-t$ of $H$, $-\operatorname{tr}(AH)\ge (1+t)m-(1-t)M$ and $-\operatorname{tr}(A^2H)\ge(1+t)m^2-(1-t)M^2$. Also $c^*HAHc\ge m(1-t)^2\|c\|^2$. When $M/m<\sqrt3$, both trace bounds are strictly positive for $t$ near $1/2$. Substitution in (1) and passage to the limit give the necessary inequality
$$
 (3m-M)(3m^2-M^2)+m\|c\|^2\ \le\ 3mM g_v. \tag{2}
$$
For a global condition number $k\le27/25$, one has $M\le km$ and $g_v\le km$ by the variational principle. Dropping the nonnegative coherence term in (2) forces $(3-k)(3-k^2)\le3k^2$. The exact check at $27/25$ gives the opposite strict inequality, and the left side decreases while the right side increases on this interval. The eigenvalue bounds $1/3\pm1/78$ give ratio $27/25$.

Suppose next that $x=g_u$ is the largest population, write $y=g_w$, and set $h=|u^*Gw|$. As $t\uparrow1/2$, the lower limits of $-\operatorname{tr}(AH)$ and $-\operatorname{tr}(A^2H)$ are at least $x-\sqrt3 h$ and $x^2+h^2-\sqrt3(x+y)h$, respectively. Indeed $n_z<-t$, the horizontal component has length less than $\sqrt{1-t^2}$, and $(A^2)_{uw}=(x+y) A_{uw}$. For $h\le x/20$ their product exceeds $3x^3/4$, while the right side of (1) tends to $(3/4)\det(A)g_v\le3x^3/4$. This rules out the whole indicated coherence range.

Finally if $G$ is diagonal, the last argument gives $y>x$ for $x=\max(g_u,g_v)$ and $y=g_w$. Use (2) on the plane containing the larger anchor and $w$. If $r=y/x\le10/9$, it requires $(3-r)(3-r^2)\le 3r$, contradicted even at $10/9$. [Exact scalar and incidence replay](verify.py)
