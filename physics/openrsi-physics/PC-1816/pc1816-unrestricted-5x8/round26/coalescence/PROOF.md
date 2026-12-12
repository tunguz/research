# Coalescence of one pair of companion bases

Let the first two qutrit bases contain $u$ and the next two contain $v$, with $u\perp v$. Write $w$ for their common perpendicular. In $u^\perp$ let $\Delta\in[0,\pi/2]$ be the acute angle between the **full unoriented qubit Bloch axes** of the two bases. A zero angle means the two bases coincide up to outcome labels. The other two bases through $v$ can have any independent tilts and relative azimuth. The fifth Alice measurement can be any finite POVM.

**Theorem.** If $\tan(\Delta/4)\le3/203$, any perfect strategy on a shared qutrit state admits a perfect classical strategy. The fifth Alice POVM and every POVM in any finite collection of Bob measurements are arbitrary. Either pair of bases can supply the small angle. The bound includes both endpoints and all tilts and azimuths of the other pair.

## Midpoint chart

Match the two qubit pairs by their larger overlap. On the Bloch sphere, the matched outcomes have a common midpoint axis. The two midpoint rays form an orthonormal pair. Each actual matched ray is at Fubini–Study distance $\Delta/4$ from its midpoint. Either midpoint can be chosen nearer to $v$ at an equal-overlap tie. Rephase $v$ relative to $w$ so the nearer midpoint is proportional to $v+r w$, with $0\le r\le 1$.

Call the outcome matched to the nearer midpoint the near label in each actual basis, including cases where that outcome crosses the equal-overlap equator. Each such ray has the form $v+z w$, where
$$
 z=\frac{r+\xi}{1-r\xi},\qquad |\xi|=\tan(\Delta/4).
$$
This follows by writing the ray as the midpoint plus $\xi$ times its orthogonal unit mate, using consistent phases. Hence $|z-r|\le2|\xi|/(1-|\xi|)$. The other ray is proportional to $\bar z v-w$. In every checked first-plane cell, the two occurrences are allowed separate values of $z$ in the full complex rectangle obtained by expanding the midpoint slope interval horizontally and vertically.

The two remaining bases in $v^\perp$ have nearer rays $u+s e^{i\phi}w$ and $u+t e^{i\psi}w$ up to normalization, where $s,t\in[0,1]$. Rephase $u$ relative to $w$ so their nearer azimuths are centered at $-\alpha/2,\alpha/2$ in a chosen order. The opposite orientation is obtained by conjugating the entire strategy, including the independent $z$ values. The chart uses $b=\tan(\alpha/4)\in[0,1]$. Coordinate pairs admit any azimuth and either branch is allowed at an equatorial tie. Relabelling the two settings through $v$ interchanges $s,t$. [Midpoint construction](../../round24/structure/PROOF.md) · [Signed chart](../../round25/first_moment/PROOF.md)

## Three nominal slots and a free fifth POVM

Each partial word selects the same **label** on the two first-plane settings, and selects one outcome on each of the other two. The underlying matched rays may differ in the first two slots. For a word to be excluded for each fifth completion, its trace-one marginal $G$ must split into positive conditional operators supported on the five selected perpendiculars. With $\omega_j P_{x_j}$ the refined fifth effects, tensor each decomposition with $\omega_j P_{\bar x_j}$ and sum over $j$. This produces a decomposition of $I\otimes G$. Each of its terms is separable and hence positive under output partial transpose $\Gamma$. [Conditional operator argument](../../round25/first_moment/PROOF.md)

A Hermitian $H_W$ for this word has a nonnegative pairing with the fifth slot by the positive multiplier and contraction-kernel test. For each earlier selected label the verifier checks $K\succ0$ and the compression of $H_W-K^\Gamma$ on $\mathbb C^3\otimes y^\perp$, for all allowed rays $y$. For a label appearing twice, the same multiplier applies to the two distinct positive terms. Since each lifted term remains positive under transpose, $K^\Gamma$ has nonnegative pairing with it. The negative of the sum of the input partial traces of $H_W$ is positive definite. Consequently the nonnegative word pairings would sum to $-\operatorname{tr}(RG)<0$, with $R\succ0$. This includes singular and complex non-diagonal $G$. [Slot tests](../../round25/angles/PROOF.md)

For the first-plane near and far slots, the moving columns of the perpendicular are $\bar z v-w$ and $v+z w$, respectively, along with the fixed column $u$. These columns depend affinely on $\Re z,\Im z$. In the second plane the columns are bilinear in slope and signed phase coordinate. The nine Bernstein coefficient matrices for each rectangle are tested in Gaussian integers, using smaller closed rectangles when required. All scope and sign checks use the Python standard library. [Verifier](verify.py)

Within each cell all four projective bases may also undergo independent matched-projector perturbations of operator norm at most $10^{-6}$, including perturbations that split either repeated ray. Let $B_W$ be the largest absolute row-sum bound of the old-slot residuals $H_W-K_{W,k}^\Gamma$, taking $|\Re h|+|\Im h|$ entrywise. Projecting a unit vector on the perturbed support back to the specified support changes its residual pairing by at most $2\cdot10^{-6}B_W$. All old terms together have trace at most $\operatorname{tr}(I\otimes G)=3$. The replay checks $R-6\cdot10^{-6}(\sum_W B_W)I\succ0$. The multiplier pairing on each perturbed slot stays nonnegative because that slot is separable.

The [73 archived certificates](certificates/) cover the whole midpoint chart. The replay takes their endpoints in each of $r,s,t,b$, includes the exchanged labels $s,t$, and checks containment of every one of the 3,087 closed cells in the common subdivision. It checks 459 word forms. The common complex-slope expansion is $3/100$ in each coordinate, and $2(3/203)/(1-3/203)=3/100$ gives the angular bound.

## Four-setting corollary

At exact coalescence one of the two duplicate settings can be removed. This also rules out a four-setting strategy with two projective bases through $v$, a third projective basis containing a ray $u\perp v$, and any finite fourth POVM. A duplicated projective question would otherwise yield a strategy for the excluded five-setting problem, or equivalently one can use the individual three-setting partial words in the proof above.

For example, take $u=e_1$, $v=e_2$ and $w=e_3$. The three projective measurements can consist of the following orthogonal triples, normalizing each displayed ray. The fourth measurement is arbitrary.
$$
 \{u,3v+w,v-3w\},\qquad
 \{v,2u+w,u-2w\},\qquad
 \{v,3u+2i w,2u-3i w\}.
$$
The second and third bases have only $v$ in common. The first basis has no ray in common with either of them. Its ray $u$ supplies the perpendicular required by the corollary.
