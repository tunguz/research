# Two-plane fifth-outcome obstruction at low tilt

Consider the perpendicular type 3 geometry with repeated rays $u,v$. Let $v$ carry eigenvalue $5/21$ of the marginal, let the other eigenvalues be $6/21,10/21$, and write $p$ for the squared overlap of $u$ with the high block eigenvector. The verifier excludes every choice of the four companion bases and every finite fifth Alice POVM for the entire closed interval $33/5000\le p\le 2/125$. The argument applies to any finite collection of finite Bob POVMs. Swapping the names of the repeated rays gives the same result.

Scale the population at $w\perp u,v$ to one and rephase the block. In order $(u,v,w)$ the marginal has diagonal $(x,y,1)$ and a single real off-diagonal entry $G_{uw}=h>0$. With $a=1-2p/5$ these quantities and the two determinants are
$$
x=(3+2p)/(5a),\quad y=1/(2a),\quad h^2=4p(1-p)/(25a^2),
\qquad k=x-h^2=3/(5a^2),\quad D=yk=3/(10a^3).
$$
All five quantities increase on the interval. For a normalized fifth ray $f$ put $U=|f_u|^2$, $V=|f_v|^2$, $W=|f_w|^2$, $P=|(Gf)_u|$, $Q=|(Gf)_w|$ and $d=\Re(\overline{(Gf)_u}(Gf)_w)$. The necessary planar determinant test is
$$
T (Gf)^*H(Gf)+D\det(H|_{uw})V\le0,\qquad T=\operatorname{tr}(GH)<0,
$$
for every indefinite $H$ on the coherent plane admissible at the first four slots. Its sum over a complete fifth POVM gives $T\operatorname{tr}(G^2H)\le -D\sigma_2(H)$. [Planar derivation](../../round23/planar/PROOF.md) · [Summed test](../../round28/ceiling/PROOF.md)

## A disk inside each coherent-plane conic

Take $H_{uu}=-1$, $H_{ww}=0$, $H_{uw}=\zeta$, and put $c=\overline{(Gf)_u}(Gf)_w$. In the two real coordinates of $\zeta$, write $g=(\Re c,-\Im c)$ and $e=(1,0)$. The left side of the determinant test is
$$
\Phi=xP^2-2E\cdot\zeta-\zeta^TA\zeta,\qquad
E=xg+hP^2e,\quad A=DV I-2h(eg^T+ge^T).
$$
The larger eigenvalue of $A$ is $\Lambda=DV+2h(PQ-d)$. The disk $xP^2-2E\cdot\zeta-\Lambda|\zeta|^2>0$ lies in $\Phi>0$. When $P>0$ this disk contains $0$, where $T=-x$. It cannot meet $T=0$ because there $\Phi=-DV|\zeta|^2\le0$. Hence the two azimuth strips on the coherent plane must cover the disk. For ordered companion slopes $r\le s$, a disk containing $0$ in its closure and covered by the two strips has radius at most
$$L=\min\{(r+1/r+s+1/s)/4,\ 1/(2r)+r/4\}.$$
Using the radius squared $\big(xP^2\Lambda+|E|^2\big)/\Lambda^2$ and expanding the numerator gives the necessary inequality
$$
P^2\big[xDV+(xQ+hP)^2\big]\le L^2\big[DV+2h(PQ-d)\big]^2. \tag{1}
$$
If $\Lambda=0$, use $\Lambda+\epsilon$ to define the inner disk and let $\epsilon\downarrow0$. At $P=0$ the inequality is immediate. [Strip-radius theorem](../../round27/strip_radius/PROOF.md)

Pure off-diagonal forms, with both diagonals zero, are admissible at all four old slots for every phase. Maximizing $4h\Re(\zeta)\Re(c\zeta)$ over unit $\zeta$ gives $2h(PQ+d)$. Either sign realizes this product, so that whenever it is positive one can choose $T<0$. The clean-plane disk with width $M$ gives a second inequality, with $U=0,V>0$ already excluded by its half-plane case. Thus
$$
2h(PQ+d)\le DV,\qquad
y^2 V\big(Q^2+kU\big)\le M^2 k^2U^2. \tag{2}
$$
The case $U=V=0$ violates the first inequality because $h>0$. If $U=0$, the only remaining possibility would be $V>0$, already excluded. [Clean-plane proof](../../round29/disks/PROOF.md)

## A slope test that retains the sign of the coherence

For nonzero ordered slopes $r\le s$, impose absolute projection at least $a=1/(2r)$ and $b=1/(2s)$ on the two azimuth normals. Either sign of either projection then lies outside its failure strip. Choose the signs of the unit normals so their dot product $c$ is nonnegative. If $ac\ge b$, take the vector $a n_1$. Otherwise solve for the vector with projections $a,b$. Its squared norm is $(a^2+b^2-2abc)/(1-c^2)\le a^2+b^2$, since $c<b/a$ and $b\le a$. A common sign flip gives $\Re\zeta\le0$, which forces $-T\ge x$ and $-\operatorname{tr}(G^2H)\ge x^2+h^2$. The summed test now requires
$$
4x(x^2+h^2)r^2s^2\le D(r^2+s^2). \tag{3}
$$
The cutoff is monotone in both slopes after division by $r^2+s^2$.

Another useful cutoff uses a radius $R\ge1/\sqrt2$ satisfying
$$
(x-2hR)(x^2+h^2-2h(x+1)R)>D R^2,
$$
with both factors positive. In this case every phase at radius $R$ violates the summed inequality whenever admissible. For $s\ge1/(2R)$ the admissible arcs always overlap for some phase. Indeed their half-angle criterion is $2L_r+L_s+D_s\ge\pi$, with $L_r=\arccos(r/(2R))$ and $D_s=\arccos(1/(2Rs))$. Since $r\le s$, it suffices that $3L_s+D_s\ge\pi$. This function is concave in $s$: its derivative on the open interval is $-3/\sqrt{4R^2-s^2}+1/(s\sqrt{4R^2s^2-1})$, which decreases. The endpoint values are at least $\pi$. Thus a viable pair has $s<1/(2R)$. [Companion arcs](../../round26/eight/PROOF.md)

The checker combines these tests with the earlier one-plane slope filters, the equatorial band, and the two-plane forms with diagonal $(a,b,-1)$ and a single coupling of modulus $z$. For a coupling on the coherent plane the verifier lower-bounds the two negative traces by $1-ax-by-2hz$ and $1-ax^2-by^2+(1-a)h^2-2h(x+1)z$. The same bounds without the phase terms apply when the coupling is on the clean plane. A padded negative-trace form also forces $W/(U+V)<j^2$ when its two positive diagonal entries can be raised to at least $1/j^2+2z/j$. Padding works for every positive rational $j$ by Cauchy-Schwarz on the fifth perpendicular. [Slope filters and padding](../../round29/disks/PROOF.md) · [All-state equatorial band](../../round24/band/PROOF.md)

## Convex-hull replay

Use coordinates $t=U/(U+V)$, $z=W/(U+V)$ and $b=\Re(\bar f_u f_w)/(U+V)$. Then $|b|\le\sqrt{tz}$. Each fifth ray has $z<1024$: if $z\ge1024$, then $d/(U+V)=h(xt+z)+(x+h^2)b\ge hz-(x+h^2)\sqrt z>0$. This last lower bound increases above $1024$, and the verifier checks $4h(1024h-32(x+h^2))>D$ over each tilt interval. Since $PQ\ge d$, this contradicts (2).

Each remaining box of slopes supplies three upper bounds $(L,M,J)$, with $z\le J$. The archive gives a rational separating plane for this triple. The checker intersects $z\ge1/2+A(t-1/2)+Bb$ with $0\le t\le1$, $0\le z\le J$, $b^2\le tz$, then subdivides until (1) or (2) fails on each box. It also uses $y^2(1-t)\le M^2kt$, obtained from the clean-plane inequality and $U>0$. All ray tests are homogeneous, so $P^2,Q^2,d,U,V,W$ can be divided by $U+V$ during evaluation. The positive weights $p_f(U+V)/2$ from $\sum p_f ff^*=I$ sum to one and give means $\mathbf E t=\mathbf E z=1/2$ and $\mathbf E b=0$. Consequently, strict separation for every fifth ray contradicts completeness.

Run `python3 verify.py`. The replay needs only Python's standard library. All slope tests use fractions, and all fifth-ray inequalities use outward-rounded integer intervals in units of $2^{-26}$ with integer square roots. [Verifier](verify.py) · [Separating planes](planes.json)
