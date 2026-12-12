# Two coherent planes near the top eigenray

Let $u,v$ be perpendicular repeated rays, each occurring twice, and let $w$ span their common perpendicular. Scale the marginal to eigenvalues $5,6,10$ and choose unit eigenvectors $p,m$ for $10,6$. **The entire interval**
$$
 0\le \eta=1-|p_w|^2\le\delta=1/1400
$$
**is excluded**, for arbitrary lower eigenvectors, all four companion bases, any finite fifth Alice POVM and any finite family of finite Bob POVMs. Both repeated rays can have nonzero off-diagonal entries. The proof applies to mixed states as well.

## Marginal bounds without phase restrictions

We have
$$
 G=5I+5pp^*+mm^*,\qquad G^2=11G-30I+20pp^*,\qquad D=\det G=300.
$$
Swap $u,v$ so that $\mu=|m_u|^2\ge|m_v|^2$. Since $|m_w|^2\le\eta$, it suffices to cover $(1-\delta)/2\le\mu\le1$. Write $|p_u|^2=q\eta$ with $0\le q\le1$, arbitrary for $\eta=0$. An interval $l\le\mu\le h$ gives
$$
 1-h-\delta\le|m_v|^2\le1-l,\qquad
 \sqrt{[h(1-h-\delta)]_+}-5\delta/2\le |G_{uv}|\le M+5\delta/2,
$$
where $M=\sqrt{l(1-l)}$ for $l\ge1/2$ and $M=1/2$ otherwise. The lower bound uses that $\mu(1-\delta-\mu)$ decreases on the specified range. Also $G_{ww}\ge10-5\delta$ and $(G^2)_{ww}\ge100-75\delta$.

For either plane $i,w$ write $j$ for the other repeated coordinate. Bound $x=G_{ii}$ and $x_2=(G^2)_{ii}$ directly, and denote upper bounds for the magnitudes of the corresponding $iw$ entries by $e,e_2$. The norms of $(G-10I)w$ and $(G^2-100I)w$ are at most $5\sqrt\delta,75\sqrt\delta$. To sharpen the individual bounds, use $m^*p=0$ to obtain
$$
 G_{iw}\,p_w=(5|p_w|^2-|m_i|^2)p_i-m_i\overline{m_j}p_j,
$$
and replace $5,1$ by $75,11$ for $G^2$. Thus if $a\le G_{ii}$ is $5$ plus a lower bound on $|m_i|^2$, and $q_i,q_j$ bound the corresponding fractions of $\eta$, one may also use
$$
 e\le\big[(5-[a-5]_+)\sqrt{q_i}+M\sqrt{q_j}\big]\sqrt{\delta/(1-\delta)}
$$
as an upper estimate, and similarly for $e_2$.

## Old settings and slopes

Every word must admit a positive decomposition of $G$ on its selected perpendiculars. Take a rank-one refinement $\sum_f\omega_f ff^*=I$ of the fifth measurement. If a Hermitian $H$ with one negative eigenvalue has nonnegative compression on four selected old perpendiculars, then for $T=\operatorname{tr}(GH)<0$ we require
$$
 T\operatorname{tr}(G^2H)\le-D\sigma_2(H).
$$
For $H$ supported on the $i,w$ plane we also require, for **each** fifth ray,
$$
 T(Gf)^*H(Gf)+D\det(H|_{iw})|f_j|^2\le0. \tag{1}
$$
These implications need only the Alice marginal. [Determinant test](../../round23/planar/PROOF.md) · [Summed test](../../round28/ceiling/PROOF.md)

Use the two companion slopes $0\le r\le s\le1$ on this plane, with a nearer-to-$i$ ray written as $i+r e^{\mathrm i\phi} w$ before normalization. The following tests are independent of both azimuths.

* For the form with plane diagonal $(-1,0)$ and coupling $\zeta$, each positive slope $d$ rules out an open strip $-d/2<\Re(\zeta e^{\mathrm i\phi})<1/(2d)$. Choose a radius $\rho$ for which $(x-2e\rho)(x_2-2e_2\rho)>D\rho^2$ with both factors positive, using the lower endpoints of $x,x_2$. If the [arc or corner tests](../../round27/diagonal/PROOF.md) or the [large radius test](../../round31/planar/CAP.md) supply any admissible coupling of modulus at most $\rho$, the summed test fails.
* A common-sign variant works for $r>0$. By the [two projections construction](../../round30/fifth/PROOF.md) both $\pm\zeta$ can be made admissible with $|\zeta|^2\le(r^2+s^2)/(4r^2s^2)$. The two negative traces are $x-A,x_2-B$ with $|A|\le2e|\zeta|, |B|\le2e_2|\zeta|$. Choose the sign with $xB+x_2A\le0$. Their product is at least $xx_2-4ee_2|\zeta|^2$. If this exceeds $D|\zeta|^2$ both factors must be positive, since their weighted sum with weights $x_2,x$ is positive. Thus $4xx_2r^2s^2\le(D+4ee_2)(r^2+s^2)$ is necessary.
* The [two-slope construction](../../round26/eight/PROOF.md) with diagonal $(-1,rs)$ and coupling of magnitude $(s-r)/2$ has negative traces bounded below by $x-10rs-e(s-r)$ and $x_2-100rs-e_2(s-r)$. When both lower bounds are positive their product must be at most $D(r+s)^2/4$. If both slopes vanish the limiting negative projector gives the same contradiction directly.

Combine the two planes. If all slopes are at least $9/10$ use the [equatorial band](../../round24/band/PROOF.md). Otherwise let $R,S$ bound $r,s$ from above and let $Q$ bound both slopes on the other plane. The [two-plane form](../../round27/diagonal/PROOF.md) in order $i,j,w$ has diagonal $(A,B,-1)$, a coupling of magnitude $z$ on $i,w$ aligned with the larger slope and
$$
 A=\max(R^2+2Rz,S^2-2Sz),\qquad B=Q^2(1+z^2/A).
$$
The verifier uses $0\le z\le(S-R)/2$ and both orientations. It subtracts at most $2ez,2e_2z$ from the respective diagonal negative traces. Their product when positive in both factors must be at most $D(A+B+z^2-AB)$. For the remaining cases the verifier finds a form still having negative trace against $G$ after raising both positive entries to at least $1/J^2+2z/J$. The [padding argument](../../round29/disks/PROOF.md) forces $|f_w|^2<J^2(|f_u|^2+|f_v|^2)$.

## Conics on both planes

Rescale each fifth ray so $|f_u|^2+|f_v|^2=1$, allowed by padding. On the $i,w$ plane put $P=|(Gf)_i|$, $Z=|(Gf)_w|$, $y=|f_j|^2$, $h=|G_{iw}|$, rephasing that coupling to be nonnegative real, and $d=\Re(\overline{(Gf)_i}(Gf)_w)$. For positive slopes put
$$
 L=\min\{(r+1/r+s+1/s)/4,\ 1/(2r)+r/4\}.
$$
The [inner disk argument](../../round30/fifth/PROOF.md) applies to **each** plane because (1) involves the rest of $G$ only through $Gf$ and $D$. Specifically, at diagonal $(-1,0)$ the quadratic in $\zeta$ on the left of (1) dominates
$$
 xP^2-2E\cdot\zeta-\Lambda|\zeta|^2,\quad
 E=x(\Re c,-\Im c)+hP^2(1,0),\quad
 c=\overline{(Gf)_i}(Gf)_w,\quad \Lambda=Dy+2h(PZ-d).
$$
For $P>0$ its positive disk contains zero where $T<0$ and cannot cross $T=0$ by (1)'s left side there. Thus the two strips must cover it. A coupling zero alone can be omitted, since it is in both strips. The [disk radius bound](../../round27/strip_radius/PROOF.md) gives
$$
 P^2[xDy+(xZ+hP)^2]\le L^2[Dy+2h(PZ-d)]^2.
$$
If $\Lambda=0$ and $P>0$, replacing $\Lambda$ by arbitrarily small positive values produces unbounded radii, impossible. At $P=0$ the inequality is automatic.

Using lower $a\le x$ and $k=4eL<a$ gives
$$
 P\big(\sqrt{aDy+a^2Z^2}-kZ\big)\le LDy,\qquad
 P\le L\sqrt{Dy/[a(1-k^2/a^2)]}.
$$
The second bound minimizes the bracket over $Z\ge0$. For $y=0$ it follows from the first when $Z>0$, and from the $\Lambda=0$ case otherwise. The checker also minimizes the bracket on $Z\ge[(10-5\delta)\sqrt{|f_w|^2}-5\sqrt\delta]_+$, using the derivative at the lower endpoint. It skips this plane whenever a finite radius was unavailable or $k\ge a$.

Finally let $U=|f_u|^2$, $z=|f_w|^2$, $b=\Re(\bar f_u G_{uv} f_v)$. Both planes constrain the **same** $b$ via
$$
 |b|\le |G_{uv}|\sqrt{U(1-U)},\qquad
 x^2(1-y)+|G_{uv}|^2y+2xb\le(P+e\sqrt z)^2.
$$
For each surviving tuple of two radius bounds and one height bound, the archive supplies rational $A,B$ with $B\le0$. The checker recursively bisects $0\le U\le1$, $0\le z\le J^2$ to rule out $z\ge1/2+A(U-1/2)+Bb$ by the preceding upper bounds on $b$. Yet the weights $\omega_f(|f_u|^2+|f_v|^2)/2$ using the **original** rays sum to one and give the rescaled variables means $1/2,1/2,0$. Strict separation contradicts completeness.

## Exact reconstruction

Run `python3 -B verify.py` here. The [verifier](verify.py) covers the closed $(\mu,q)$ rectangle and reconstructs both slope partitions. Within each smaller-slope group and larger-slope bin the first surviving smaller bin maximizes the radius bound. The group endpoint capped at the larger bin's upper endpoint bounds every smaller slope there. Scanning larger bins downward retains only increases in radius, so every dropped tuple is bounded componentwise by a retained one. A bin touching zero uses a sentinel greater than every finite grid bound and disables that plane's conic test. The checker likewise retains only undominated triples after the two-plane tests. It checks the [separators](cuts.json) with rational arithmetic and outward integer square roots at precision $10^{-7}$. The replay closes 29 marginal cells with 46 separators and 10,456 fifth-ray boxes.
