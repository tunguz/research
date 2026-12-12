# Bounds on the two coherences with the common perpendicular

Let two Alice bases contain the ray $u$, and two contain $v\perp u$. Let $w$ span their common perpendicular. The companion pairs can have arbitrary complex orientations, and the fifth Alice measurement can be any finite POVM. Scale a full-rank Alice marginal $G$ by its $w$ population, so that $G_{ww}=1$, and write $x=G_{uu}$, $y=G_{vv}$, $h=|G_{uw}|$. Every marginal admitting all required word decompositions satisfies
$$
 (x+1)\,[4h^2+(x-1)_+^2]\ \le\ y(x-h^2).
 \tag{1}
$$
The exchanged inequality holds for $|G_{vw}|$. In particular, each squared relative coherence with $w$ is at most $2^{2/3}/(12-3\cdot2^{2/3})<11/50$. If $v$ is an eigenray of $G$, then the stronger bound $h^2/x<101/1000$ holds. These necessary conditions apply with any finite number of Bob settings, including eight. Rank-deficient marginals already have a surviving Alice word. [Word decompositions and rank](../../round16/planes/PROOF.md)

## Geometry-independent witnesses

Write $C$ for the compression of $G$ to $(u,w)$ and $d$ for its column coupling this plane to $v$. Select $u$ from each of its two bases. A traceless Hermitian form $H$ on $(u,w)$ with $H_{ww}\ge0$, extended by zero on $v$, admits a choice from each remaining old basis. Indeed, two complementary qubit expectations sum to zero, so one is nonnegative. Select its partner. The selected perpendicular is spanned by the qubit ray of nonnegative expectation and $v$. The two copies of $u^\perp$ also have nonnegative compression.

For any admissible planar form with $T=\operatorname{tr}(CH)<0$, the necessary fifth-outcome inequality reads
$$
 T\operatorname{tr}(C^2H)+d^*HCHd\le -y\det(C)\det(H).
 \tag{2}
$$
This follows by summing the rank-two determinant bound with the fifth POVM weights. In detail, that sum gives $T\operatorname{tr}[H(C^2+dd^*)]+\det(G)\det(H)\le0$. Use $HCH=TH-\det(C)\det(H)C^{-1}$ and $\det G=\det(C)(y-d^*C^{-1}d)$ to obtain (2). [Determinant bound and its derivation](../../round23/planar/PROOF.md) · [Finite POVM refinement](../../round26/eight/PROOF.md)

Take $H$ with diagonal $(-b,b)$ and coupling $z$ for $b\ge0$ and $b^2+|z|^2=1$. Cayley–Hamilton gives $\operatorname{tr}(C^2 H)=(x+1)T$. The second term on the left of (2) is nonnegative. Choosing the phase of $z$ opposite to $G_{uw}$ gives $-T=(x-1)b+2h|z|$. Maximizing this expression on the indicated semicircle gives $\sqrt{4h^2+(x-1)_+^2}$. A positive maximum thus proves (1), and a zero maximum satisfies it trivially.

For $y\le1$ one has $y/(x+1)\le1$. If $y>1$, the exchanged inequality gives $x\ge(y+1)(y-1)^2/y$, hence
$$
 \frac{y}{x+1}\le\frac{y^2}{y^3-y^2+1}.
$$
The derivative has the sign of $2-y^3$. The maximum on $y\ge1$ is $2^{2/3}/(3-2^{2/3})$, also at least one. Dropping the nonnegative population penalty in (1) now gives
$$
 \frac{|G_{uw}|^2}{G_{uu}G_{ww}}\le
 \frac{2^{2/3}}{12-3\cdot2^{2/3}}\ \in\ (0.21931,0.21933).
$$
The same derivation exchanges the two anchors. This upper bound concerns arbitrary marginal eigenbases.

## When a repeated ray is an eigenvector

Suppose $v$ is an eigenray. In plane $(v,w)$ the block is $C=\operatorname{diag}(y,1)$ and the column to $u$ has coordinates $(0,\overline{G_{uw}})$. For a planar $H$ with $H_{vv}=-1,H_{ww}=b,H_{vw}=z$, (2) becomes
$$
 (y-b)(y^2-b)-xyb+h^2 b^2\le y(x-h^2)|z|^2,\qquad b<y.
 \tag{3}
$$

Let $P=y^2/(x-h^2)$ and $q=1/(4P)$. A sufficient exclusion condition is $P>1/2$, $q<y$, and
$$
                (y-q)(y^2-q)-xyq+h^2q^2>0.
 \tag{4}
$$
Indeed, take $p<P$ sufficiently close to $P$. Given the two companion slopes $r\le s$ in $(v,w)$, either $s^2\le1/(4p)$, when the diagonal choice $b=1/(4p), z=0$ is admissible, or some phase at $|z|^2=p$ is admissible with $b=0$. The first choice contradicts (3) by strictness of (4), and the second by $p<P$.

For the phase alternative, the projections on each direction of slope $d>0$ must lie at most $-d/2$ or at least $1/(2d)$. The first allowed arcs have half angles $L_d=\arccos(d/(2\sqrt p))$, and the opposite arc at $s$ has half angle $D_s=\arccos(1/(2s\sqrt p))$. The two relevant separations sum to $\pi$, so $2L_r+L_s+D_s\ge\pi$ suffices. For $s^2\le p$, already $3L_s\ge\pi$. Otherwise write $t=s^2\in[p,1]$. Taking cosines reduces $3L_s+D_s\ge\pi$ to $2t+1-4p\le\sqrt{(4p-t)(4p-1/t)}$. The squared left side minus the squared right side, multiplied by $t$, is $4(t+1)(t^2-3pt+p)$, nonpositive by convexity and its values at $t=p,1$. A coordinate pair ($r=0$) imposes no phase constraint. [Two-slope construction](../../round27/planar/PROOF.md)

For an exact uniform cutoff suppose $\tau=h^2/x\ge d_0=101/1000$. By (1), $y\ge k(1+x)$ with $k=4d_0/(1-d_0)$. Hence $P\ge4k^2/(1-d_0)>1/2$. Set $t=x/(1+x)$, $s=1-t$, $a=(1-d_0)/(4k^2)$. Then $y\ge k/s$ and $q\le ats$. The verifier checks on the entire closed interval $0\le t\le1$ that both first factors are positive and
$$
 (1-(a/k)ts^2)(k^2-ats^3)-at^2s^2>0.
$$
In particular $q<y$. The left side bounds $s^2[(1-q/y)(y^2-q)-xq]$ from below. Thus (4) holds even after dropping its final nonnegative term, giving the contradiction. The checker bounds each product on 512 closed rational intervals and verifies the polynomial identities used in the argument. [Exact verifier](verify.py)
