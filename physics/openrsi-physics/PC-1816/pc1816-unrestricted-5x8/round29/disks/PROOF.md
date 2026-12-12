# A quantitative gap above zero coherence for the repeated-eigenray marginal

In the perpendicular type-3 profile suppose the repeated ray $v$ is a marginal eigenvector. In the $(u,v,w)$ frame rescale and rephase the marginal to
$$
 G=\begin{pmatrix}x&0&h\\0&y&0\\h&0&1\end{pmatrix},\qquad h\ge0 .
$$
For every four companion bases, every finite fifth Alice POVM and any finite collection of Bob measurements, a viable marginal must satisfy **$h>3/400$**. Thus the exclusion includes genuinely coherent marginals and all their eigenvectors in the $(u,w)$ plane. Singular marginals already fail. Round 27 gave an existence proof of a positive uniform gap. Here the size follows from a rational cover and an explicit bound on each possible fifth outcome. [Previous gap](../../round27/block/PROOF.md) · [Exact verifier](verify.py)

Write a rank-one refinement of the fifth POVM as $\sum p_f ff^*=I$, with each $f$ unit and $p_f>0$. Put $U=|f_u|^2,V=|f_v|^2,W=|f_w|^2$. A matrix $H$ is admissible on the first four slots when each can select an outcome with nonnegative compression of $H$ to its perpendicular. For a planar indefinite admissible $H$ with $T=\operatorname{tr}(GH)<0$, every fifth outcome obeys
$$
 T(Gf)^*H(Gf) + \det(G)\det(H|_P) |f_{P^\perp}|^2\le0. \tag{1}
$$
Summing over the weights gives $T\operatorname{tr}(G^2H)\le-\det(G)\sigma_2(H)$. The summed inequality also holds for admissible three-dimensional $H$ with one negative eigenvalue. [Fifth-ray determinant inequality](../../round23/planar/PROOF.md) · [Summed inequality](../../round28/ceiling/PROOF.md)

## The disk on each plane

Write $k=1-h^2/x>0$ and $\eta=h/x$. In the coherent plane $(u,w)$ take $H_{ww}=0$, $H_{uw}=z$ and $H_{uu}=-(1+2\eta\Re z)$. The choice makes $T=-x$ for every complex $z$. Select $u$ twice and a companion from each other basis. Put $P=(Gf)_u$. Substitution of $(Gf)_w=\eta P+k f_w$ in (1) shows that an admissible $z$ requires
$$
                 ykV|z|^2+2k\Re(z\bar P f_w)-|P|^2\ge0. \tag{2}
$$
The point $z=0$ can be omitted and recovered by continuity of the geometric inequalities whenever needed. For either companion pair of slope $d>0$, write its nearer ray as $u+d e^{i\phi}w$ before normalization. When $D_z=1+2\eta\Re z>0$, that pair fails to supply a nonnegative perpendicular exactly in
$$
             -D_z d/2 < \Re(z e^{i\phi}) < D_z/(2d)
$$
with the azimuth chosen according to the phase convention. When $D_z\le0$ the two complementary expectations sum to a nonnegative number, so the pair always supplies a choice. A slope of zero is excluded by the near-coordinate theorem. [Companion strips](../../round23/planar/PROOF.md) · [Near-coordinate theorem](../../round26/face/PROOF.md)

For $V>0$ and $P\ne0$, the region where (2) fails is a disk containing zero with radius
$$
 R=\frac{|P|\sqrt{kW+yV}}{y\sqrt k\,V}.
$$
Every point of this disk has $|z|\le2R$. Each failing strip is therefore contained in its original strip enlarged about zero by a factor $1+4\eta R$. If the original pair of strips covers no origin-containing disk of radius larger than $L$, this gives $R\le L(1+4\eta R)$. The bound used for ordered positive slopes $r\le s$ is
$$
 L=\min\left((r+1/r+s+1/s)/4,\,1/(2r)+r/4\right).
$$
It allows arbitrary azimuths. Thus for $4\eta L<1$ the effective width is $L_0=L/(1-4\eta L)$. At $P=0$ the resulting upper bound is immediate. If $V=0$ and $P\ne0$, the region violating (2) is a half-plane or the whole plane. It contains arbitrarily large disks tangent to the origin, contradicting the same radius bound. [Strip radius proof](../../round27/strip_radius/PROOF.md)

In the clean plane $(v,w)$ use diagonal $(-1,0)$ and coupling $z$, so $T=-y$. Completing the square in (1) gives the necessary inequality
$$
 y^2V\big(|f_w+h f_u|^2+(x-h^2)U\big)\le M^2(x-h^2)^2U^2 ,
$$
where $M$ is the same strip-radius bound on this plane. For $U=0$ and $V>0$ the violated set is again a half-plane or the whole plane, since $(Gf)_v=y f_v\ne0$. Condition (1) and the two finite-width strips therefore exclude this boundary. At $V=0$ the clean inequality is immediate. Since $2h\sqrt{UW}\le (h/\sqrt x)(W+xU)$, enlarge $M$ to $M_1=M/(1-h/\sqrt x)$. The two bounds now yield
$$
 \begin{aligned}
 (\sqrt U-\eta\sqrt W)_+^2(W+yV)&\le (yL_0/x)^2V^2,\\
 V(W+xU)&\le (x M_1/y)^2U^2 . \tag{3}
 \end{aligned}
$$
Here the positive part in the first line follows from $|P|\ge x(\sqrt U-\eta\sqrt W)_+$ and $k\le1$.

## A height bound for every fifth ray

For ordered companion slopes in the two planes, let $s,t$ be upper bounds on their two larger slopes and $r$ an upper bound on the smaller slope of the first pair. An available form has diagonal $(a,b,-1)$ with an $uw$ coupling of magnitude $z$. The admissible choices include $(a,b,z)=(s^2,t^2,0)$, and
$$
 a=\max(r^2+2rz,s^2-2sz),\qquad b=t^2(1+z^2/a).
$$
The phase points along the actual larger slope. The same construction applies on exchanging the two planes. These forms have positive anchor block and negative Schur complement. Increasing either positive diagonal preserves the four positive compressions. [Construction on the four bases](../../round27/diagonal/PROOF.md)

For each positive integer $j$ tested, pad both positive diagonals to at least $1/j^2+2z/j$. If this form still has strictly negative trace against $G$, every viable fifth outcome must have $W< K(U+V)$ for $K=j^2$. Indeed when $W\ge K(U+V)$, any vector $s'\perp f$ satisfies $|s'_w|\le\|s'_{uv}\|/j$. The padded form is positive semidefinite on $f^\perp$ as well, contradicting the word decomposition with negative trace. The test also uses $H=\operatorname{diag}(1,1,-1)$ independently of the slopes. In particular $U+V>0$ for every retained ray.

There are two ways to combine (3).

1. The clean inequality gives $V/U\le x M_1^2/y^2$ at $U>0$. Thus $W/U\le K(1+xM_1^2/y^2)$, and a valid width in the first plane is $L_1=L_0/(1-\eta\sqrt{K(1+xM_1^2/y^2)})$ when its denominator is positive. Now (3) implies the two diagonal-case inequalities with widths $L_1,M_1$. Here $U=0$ was excluded by the clean disk or by the height bound. At $V=0$, positivity of the denominator forces $P\ne0$ and the half-plane argument applies. The verifier uses both the width-product test and the two convex-hull polynomials from the diagonal proof. [Diagonal disk criteria](../../round27/disks/PROOF.md)
2. Normalize instead by $U+V$, writing $z'=U/(U+V)$, $b'=1-z'$ and $q=W/(U+V)$. POVM completeness gives mean $(z',q)=(1/2,1/2)$ with respect to the probability weights $p_f(U+V)/2$. For every bin $l\le z'\le r$ the clean disk gives $q\le\min(K,B r^2/(1-r)-xl)$ with $B=(xM_1/y)^2$, omitting the rational term if $r=1$. Given any upper bound $Q\ge q$, the first inequality in (3) improves it to
$$
             q\le \frac{(yL_0/x)^2(1-l)^2}{l(1-\eta\sqrt{Q/l})^2}-y(1-r)
$$
when $l>0$ and the parenthesis in the denominator is positive. Five iterations suffice for the archive. A bin with negative upper bound is impossible. The checker asks for a common real $m$ such that $Q<1/2+m(z'-1/2)$ at both endpoints of every remaining bin. Such a line contradicts the two exact POVM means. The upper and lower endpoints for $m$ are rational.

## Coverage and trace tests

The previously proved spectral bounds $\lambda_{\min}>1/20$ and $\lambda_{\max}<59/100$ give $x,y>1/12$. If either anchor has population at least $1$ and is largest, its coupling to $w$ must exceed $1/13$ of its population. This is impossible for $v$ and for $u$ with $h\le3/400$. The remaining population square is $[1/12,1]^2$. The common-perpendicular trace test already excludes $x+y\le3/4$. [Spectral bounds](../../round28/README.md) · [Largest-anchor inequality](../../round27/planar/PROOF.md) · [Small-sum inequality](../../round23/planar/PROOF.md)

For the one-plane slope filters, consider $H$ with diagonal $(-1,b)$ and coupling $z$ on a companion plane. Denote its anchor population by $a$ and the other anchor's population by $c$. The clean plane has $-T=a-b$ and $-\operatorname{tr}(G^2H)=a^2-b(1+h^2)$. On the coherent plane use lower bounds $a-b-2h|z|$ and $a^2-b(1+h^2)-2h(a+1)|z|$ respectively. Always $\det G\le ac$. For slopes $r\le s$ one admissible choice has $b=rs$, $|z|=(s-r)/2$ and $b+|z|^2=(s+r)^2/4$. Another uses $b=0$ and the admissible arc or four-corner constructions from Round 27. The checker chooses a squared radius strictly less than $a_-^2/c_+$ on the clean plane. On the coherent plane this is first multiplied by $(1-2h_{\max}Z/a_-)_+(1-2h_{\max}(a_++1)Z/a_-^2)_+$ with $Z\ge a_-/\sqrt{c_+}$. The product of the two true negative traces divided by $ac$ then exceeds the chosen radius for any coupling up to that radius when it is positive. Radius zero yields no arc or corner rejection. The two-plane trace tests follow by multiplying the two negative trace lower bounds and comparing with $\det(G)(a+b+z^2-ab)$ for the padded or unpadded diagonal $(a,b,-1)$. [Arc, corner and two-plane witnesses](../../round27/diagonal/PROOF.md)

Each retained slope group stores the upper bounds on its two slopes and on its strip radius, and the group lower bound on its smaller slope. Within a group, at each larger slope bin the smallest surviving smaller bin gives the largest width. Checking these representatives in decreasing order of the larger slope and retaining only newly larger widths dominates every discarded case within the group. For bins starting at zero the upper radius 1000 follows from the prior $1/1000$ slope cutoff. If both smaller slopes are at least $9/10$, the entire geometry is already in the all-state $19/181$ axial Bloch band. The verifier bisects population cells, bounds all square roots by integer square roots rounded upwards, and checks every cell with rational arithmetic. [Equatorial band](../../round24/band/PROOF.md) · [Archive](cells.json)

In trace-one normalization, every viable marginal on this branch therefore obeys $|G_{uw}|>1/400$. If $w$ has the largest coordinate population then $G_{ww}\ge1/3$, and otherwise the largest-anchor bound gives $|G_{uw}|>1/39$. A fifth support ray at projector distance $\delta$ from $w$ requires $|G_{uw}|\le (59/100)\delta$. Indeed choose the purely off-diagonal $uw$ form of unit coupling and phase opposite to $G_{uw}$. Its old compressions are nonnegative, and its compression to the marked perpendicular has at most one negative eigenvalue, bounded below by $-2\delta$. The marked conditional summand has operator norm at most $\lambda_{\max}(G)<59/100$. This excludes the whole repeated-eigenray case if a fifth effect has a support ray within $1/236$ of $w$. [Rank-one refinement and transfer argument](../../round28/ceiling/MARKED.md)

A separate zero-trace argument now excludes any fifth effect of rank two or three on this entire marginal branch. [Fifth support theorem](../fifth/PROOF.md)

Finally, let $\lambda_+\ge\lambda_-$ be the two eigenvalues on the plane complementary to the repeated eigenray. At trace one their separation is $\sqrt{(G_{uu}-G_{ww})^2+4|G_{uw}|^2}>1/200$. Also $(\lambda_+-\lambda_-)/(\lambda_++\lambda_-)\ge2h/(x+1)$. If $x\le1$, this is greater than $3/400$. If $x>1$, either $u$ is the most populated coordinate and $h>x/13$, or $v$ is the most populated coordinate, which is excluded. Thus the scale-free spectral gap **$\lambda_+/\lambda_->403/397$** holds independently of the eigenvalue carried by $v$.
