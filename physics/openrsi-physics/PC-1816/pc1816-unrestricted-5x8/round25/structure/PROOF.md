# Three-word exclusions with one unrestricted companion basis

Let the repeated rays be perpendicular unit vectors $u,v$, and let $w$ be their common perpendicular. In each basis through $u$, write the nearer-to-$v$ ray before normalization as $v+r e^{i\phi}w$, $0\le r\le1$. Exchange $u,v$ for a basis through $v$. Its qubit Bloch vector has axial component $Z(r)=(1-r^2)/(1+r^2)$ toward the other anchor and transverse magnitude $X(r)=2r/(1+r^2)$.

**Each of the following excludes every shared state, every finite fifth Alice POVM and any finite collection of Bob POVMs.**

* Any three of the four slopes are at most $2/5$. The fourth basis and both azimuth separations are unrestricted.
* Both slopes in one plane are at most $9/20$, and one slope in the other plane is at most $1/4$. The remaining basis and both azimuth separations are unrestricted.

For example the two pairs $(2/5,2/5)$ and $(2/5,1)$ qualify at arbitrary obtuse azimuths. The Round 24 disk required the squared maxima to sum to at most $4/9$, and its one-plane result required both slopes in that plane to be at most $1/3$. [Earlier regions](../../round24/README.md)

A further criterion constrains only the azimuth in the second plane. In each row all four slopes vary independently up to the two specified caps. Write $\alpha\in[0,\pi]$ for the smaller separation of the oriented nearer-ray azimuths in the second plane. At a tie either nearer ray can be chosen. A coordinate pair admits any azimuth.

| Both first-plane slopes at most | Both second-plane slopes at most | $\tan(\alpha/4)$ at most |
|---:|---:|---:|
| $3/8$ | $1$ | $6/13$ |
| $2/5$ | $3/4$ | $5/8$ |
| $9/20$ | $3/4$ | $6/11$ |
| $1/2$ | $13/20$ | $6/11$ |

The second row reaches $128.0^\circ$ and the two last rows reach $114.4^\circ$. The first-plane azimuth is free in every row.

## A sufficient condition on one Bloch direction

Suppose both slopes through $u$ are at most $p$, and set $e=p^2$. In the second plane $v^\perp=(u,w)$ let $+z$ point to $u$, and let $m_1,m_2$ be the two nearer-ray Bloch vectors. It suffices to find a unit Bloch direction $n$ such that
$$
 n_z\ge s=(1+p^2)(1+t)-1,\qquad |n\cdot m_1|,|n\cdot m_2|\ge t .
$$
The four pairs $(p,t)$ used below are $(3/8,47/100)$, $(2/5,39/80)$, $(9/20,13/25)$ and $(1/2,11/20)$. They all have $0<t\le s<1$.

Write $+,-$ for the orthogonal qubit rays of $n$. For a trace-one marginal $G$, put $a=g_+$, $b=g_-$, $q=g_v$, $z_w=g_w$ and $c=|G_{+-}|^2$. Set $D=(1+t)/(1-t)$ and $k=1/D$. Three words furnish the forms
$$
 H_A=-D P_++P_-,\qquad H_B=k(I-P_-)-P_-,\qquad H_C=-P_v+eP_w.
$$
For $H_A$ select $u$ in its two bases. Its $w$ expectation is nonnegative by $n_z\ge t$. Each other basis supplies a ray with squared $+$ overlap at least $(1+t)/2$, so its mate has nonnegative $H_A$ expectation. For $H_B$ select the nearer-to-$w$ ray in the first two bases. Its squared $-$ overlap is at least $(1+s)/(2(1+e))=(1+t)/2$. Both other bases also supply such a ray. This overlap guarantees positive compression of $H_B$ on the selected perpendicular. For $H_C$ select the nearer-to-$v$ ray in the first two bases and $v$ in the other two. The slope bound ensures positive compression in each slot.

For each of these words the fifth measurement gives an old-slot operator between $G^2$ and $G$. If $\operatorname{tr}(HG)<0$, it also gives the cubic inequality $\operatorname{tr}(G^2HGH)+\sigma_2(GH)\operatorname{tr}G\le0$. Both necessary conditions hold for arbitrary complex marginals because they sum over a resolution of the identity by the refined fifth effects. [Quadratic necessity](../../round23/sandwich/PROOF.md) · [Cubic necessity](../../round23/fifth/PROOF.md)

The three quadratic inequalities give $Da^2\le b$, $b^2\le k(1-b)$ and $q^2\le e z_w$. In particular $b<2/3$. When $q>e$, we have $q>e z_w$ and the rank-two cubic for $H_C$ gives $q^3+e^2 z_w^3\le e q z_w$. Substitution gives $z_w\ge q^2/e+q^5/e^2$. The other two forms give
$$
\begin{aligned}
Da>b &\implies D^2a^3+b^3-Dab +[(Da-b)(D-1)+Dq]c\le0,\\
b>k(1-b)&\implies b^3+k^2(a^3+q^3+aq)-kb(1-b)\le0 .
\end{aligned}
$$
For the rank-two expansion the discarded quadratic in the entries coupling the plane to its exterior equals $h^*H_A(G|_{(+,-)})H_Ah\ge0$. For $H_B$, pinching the positive block and using $b<2/3$ and $b>k(1-b)$ gives the second inequality. The proof of the pinching works for every $0<k<1$. The verifier rechecks the polynomials on all 165 polarizing triples for each of the four parameter choices. [Block expansions and signs](../../round24/one_plane/PROOF.md)

The inclination of $n$ improves the marginal test. The $w$ expectation in the rotated basis obeys
$$
 z_w\le b+\frac{1-s}{2}\max(a-b,0)+\sqrt{1-s^2}\sqrt c,
 \qquad z_w\le\max(a,b)+\sqrt c .
$$
Indeed its two diagonal weights are $(1-n_z)/2,(1+n_z)/2$ and the absolute coefficient of $G_{+-}$ is bounded by $\sqrt{1-n_z^2}$. Thus a lower bound on $z_w$ forces a lower bound on $c$. The rational checker eliminates closed boxes of $(a,q)$ using $b=1-a-q$. It uses this lower bound on $c$ only on boxes with $Da>b$, where the multiplying coefficient is nonnegative. The four covers have respectively 449, 318, 194 and 135 leaves. All terminal contradictions are strict. [Exact replay](verify.py)

## Directions for arbitrary azimuths

Let $b_0$ be the slope cap on just one basis in the second plane and $R$ the other slope there. Orient the transverse $x$ axis toward the $R$ ray. Write $n_+(h)=(X(h),0,Z(h))$ and $n_-(h)=(-X(h),0,Z(h))$. Use the following constants.

| $p$ | $b_0$ | cutoff $R_0$ | $h$ | $l$ |
|---:|---:|---:|---:|---:|
| $2/5$ | $2/5$ | $4/5$ | $3/20$ | $5/13$ |
| $9/20$ | $1/4$ | $22/23$ | $3/11$ | $11/36$ |

For $R\le R_0$ use $n_+(h)$. Its projection on the limited ray is at least $Z(h)Z(b_0)-X(h)X(b_0)\ge t$. On the other ray the projection is at least the lesser of $Z(h)$ and $Z(h)Z(R_0)+X(h)X(R_0)$, both at least $t$. The latter endpoint bound follows by concavity of $Z(h)\cos\theta+X(h)\sin\theta$ for $0\le\theta=2\arctan R\le\pi/2$.

For $R\ge R_0$, give the transverse component of $n_\pm(l)$ the sign making its dot product with the limited ray's transverse component nonnegative. The limited ray has projection at least $Z(l)Z(b_0)\ge t$. For the plus sign the other ray has projection at least $\min(Z(l),X(l))\ge t$. For the minus sign its projection is at most $-[X(l)X(R_0)-Z(l)Z(R_0)]\le-t$ by monotonicity. Both directions obey $n_z\ge s$. These endpoint comparisons are rational, including at $R=0,1$.

## Directions for the mixed-tilt angular criterion

For the four $p$ values in table order, choose respectively $h=7/16,15/38,11/36,7/39$ and point the transverse component of $n$ along the azimuth bisector of the second pair. Its axial component is $Z(h)\ge s$. For each actual slope $r$, the dot product is $Z(h)Z(r)+X(h)X(r)\cos(\alpha/2)$. If the maximum allowed slope is $Q$ and the maximum allowed $\tan(\alpha/4)$ is $V$, it suffices to check
$$
 Z(h)Z(Q)+X(h)X(Q)Z(V)\ge t .
$$
Indeed $Z(V)$ lower-bounds $\cos(\alpha/2)$, and after clearing $1+r^2$ the desired dot-product inequality is concave quadratic in $r$. The other endpoint $r=0$ gives $Z(h)\ge t$. This last formula certifies a continuum of slope/angle tradeoffs for each of the four $p$ values as well as the displayed examples.
