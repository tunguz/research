# Every fifth effect has rank one and avoids the plane through the repeated eigenray

Let $v$ be the repeated ray which is an eigenvector of Alice's trace-one marginal $G$, let $u$ be the other repeated ray, and let $w$ be their common perpendicular. **Every nonzero fifth effect in a viable strategy has rank one.** Moreover, every one of its unit support rays $f$ must satisfy
$$
                      |u^*f|>1/1000 .
$$
The quantity on the left is the minimum projector distance to a ray in $u^\perp=\operatorname{span}(v,w)$. The conclusion holds at every spectrum and coherence, for all four companion bases and any finite number of Bob POVMs.

## Why a fifth effect cannot meet the plane

For a viable strategy every Alice word admits a decomposition of $G$ into positive summands annihilating the corresponding selected effects. If a fifth effect contains $f$ in its support, its summand annihilates $f$. Equivalently, one can refine the effect to include a positive multiple of $ff^*$, because the effect is bounded below on its support by its smallest positive eigenvalue. [Word decomposition](../../round16/planes/PROOF.md)

Suppose $f\in\operatorname{span}(v,w)$ and $f$ is neither coordinate ray. Take the Hermitian $J$ with only entries $J_{vw}=\zeta$ and $J_{wv}=\bar\zeta$, for $|\zeta|=1$. Its marginal trace vanishes since $G_{vw}=0$. Choose the phase so the qubit line perpendicular to $f$ has **strictly positive** expectation. This is an open semicircle of phases. Omit the finitely many phases giving zero expectation on a noncoordinate companion from either basis through $u$.

Take $v$ in both bases through $v$. In a basis through $u$ select the companion whose qubit mate has positive expectation. If the companion pair is $(v,w)$, select $v$ instead. On every selected perpendicular the compression of $J$ is positive semidefinite. Where the qubit expectation is positive, the kernel of that compression is exactly the line $u$. This applies to the fifth perpendicular as well. All five summands must have zero pairing with $J$, because their pairings are nonnegative and sum to zero. Those on a strictly positive qubit line must therefore have range in $u$. All the others are already on $v^\perp$. Their sum annihilates $v$, contradicting $v^*Gv>0$.

For $f=v$, select the same old word at any phase avoiding the old zeroes. The fifth summand already annihilates $v$. For $f=w$, testing the two phases of the zero-diagonal forms in $(u,w)$ and $(v,w)$ forces $w$ to be a marginal eigenray. Round 27 excludes it. Rank-deficient marginals already have a surviving word. This qualitative argument only needs $G_{vw}=0$, even when $G_{uv}\ne0$. Any subspace of dimension at least two meets $u^\perp$ in a nonzero vector. Thus a single rank-two or full-rank fifth effect excludes every state in the stated marginal class. A three-outcome fifth POVM must consequently be an orthonormal basis measurement, since its three rank-one columns resolve the identity. [Marked perpendicular](../../round28/disks/PROOF.md) · [Common-perpendicular theorem](../../round27/block/PROOF.md)

## Quantitative distance to the plane

Write $a=G_{uu}, b=G_{vv}, w_0=G_{ww}, c=G_{wu}$ and $D=\det G$. The repeated-eigenray assumption gives $(Gf)_v=b f_v$. Set $U=|f_u|^2,V=|f_v|^2,W=|f_w|^2$. Use planar forms in $(v,w)$ with diagonal $(-1,0)$ and coupling $z$. Their trace is $-b$. Whenever the two companion pairs admit old selections, the individual fifth-ray determinant test requires
$$
 DU|z|^2+2b^2\Re(z\bar f_v (Gf)_w)-b^3V\ge0 .
$$
If $U>0$ and $V>0$, its failure disk has radius at least $b^2\sqrt V\,|(Gf)_w|/(DU)$, by completing the square. The two companion failure strips must cover this disk. For slopes $r,s$ their half-widths sum to $L=(r+1/r+s+1/s)/4$, an upper bound for the radius of any covered disk. Both slopes exceed $1/1000$ in a viable strategy, so $L\le(1000+1/1000)/2$. The following necessary bound extends trivially to $V=0$, and the preceding argument has already excluded $U=0$.
$$
                  \sqrt V\,|(Gf)_w|\le (D/b^2)LU .
$$
[Individual-ray and two-strip argument](../../round23/planar/PROOF.md) · [Minimum viable slope](../../round26/face/PROOF.md)

The population bounds $1/10<b<6/19$ and the orientation of the larger block eigenray give $w_0>a$ and hence $w_0>1/3$. Also $D/b^2\le(1-b)^2/(4b)<81/40$. The Round 28 relative coherence bound and $a+w_0\le1$ give $|c|<4/25$. [Population bounds](../marginal/PROOF.md) · [Eigenray orientation](../spectrum/PROOF.md) · [Coherence bound](../../round28/anchor/PROOF.md)

Suppose $U\le10^{-6}$. The excluded neighbourhoods of $v$ and $w$ give $U+W>1/140^2$ and $U+V>1/236^2$. Since $V+W=1-U$, these imply $VW>1/250^2$. To check this, bound $V,W$ from below at $U=10^{-6}$ and minimize the concave product along the line of fixed sum at its two endpoints. Thus
$$
 \sqrt V\,|(Gf)_w|\ge w_0\sqrt{VW}-|c|\sqrt{UV}
 >\frac{1}{750}-\frac{4}{25000}
 >\frac{81}{40}\,\frac{1000+1/1000}{2}\,10^{-6}.
$$
This contradicts the disk bound. It gives the asserted distance for every direction in the support of a fifth effect, independently of its weight. [Repeated-ray radius](../../round28/ceiling/MARKED.md) · [Eigenray-branch perpendicular radius](../disks/PROOF.md) · [Exact verifier](verify.py)
