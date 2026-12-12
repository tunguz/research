# Sharp radius of an origin-containing disk covered by two companion strips

At the two companion slopes $0<r\le t\le1$, let their planar obstructions give the open strips
$$
 -d/2< n_d\cdot Z <1/(2d),\qquad d\in\{r,t\},
$$
where $Z$ is a real two-vector and each $n_d$ is a unit normal with arbitrary orientation. **If an open disk of radius $R$ is covered by these two strips and contains the origin in its closure, then**
$$
                         R\le \frac{1}{2r}+\frac r4. \tag{1}
$$
For fixed $r$ the bound is sharp, already for $t=r$. Two equatorial pairs therefore give radius at most $3/4$. The proof retains the offsets of the strips. It applies to every fifth-ray negative disk that contains the origin, including the disks obtained from an anchor-block marginal. It can be combined with the unrestricted sum-of-half-widths bound by taking the smaller bound. For a zero slope its failure strip is empty and the remaining strip alone bounds the radius by its half-width. [Companion strips and negative disks](../../round23/planar/PROOF.md)

## The unrestricted inscribed disk

First consider equal half-width $B$ with nonparallel normals separated by acute unoriented angle $2\theta$. Translate the intersection of the central lines to the origin, then orient their normals $(c,s)$ and $(c,-s)$, where $s=\sin\theta$, $c=\cos\theta$ and $0<s\le1/\sqrt2$. The complement consists of the right, left, upper and lower closed wedges. The right one is $cX\ge B+s|Y|$ and the upper one is $sY\ge B+c|X|$.

The largest inscribed disk has its center on an axis. Indeed every disk has radius at most $2B$ by the two-strip width bound. A disk with radius greater than $B$ meets both strips, since either strip alone has half-width $B$. Its center is within $3B$ of both central lines, so the set of possible centers for such disks is bounded. The distance to the closed complement is continuous and the central disk has radius $B/c>B$; hence a maximum exists. Reflect a maximizing center into the first quadrant. If both its coordinates are positive, the right wedge is strictly closer than the left, by reflecting a closest point. Likewise the upper wedge is strictly closer than the lower. The distance to a closed convex wedge is differentiable outside it, with unit gradient pointing from the unique projection to the center. A single active distance could increase along its gradient. If both the right and upper distances are active, their gradients must be opposite, since otherwise their sum is a direction increasing both. The projection hyperplanes then separate the two wedges by exactly the diameter of the disk. These adjacent wedges have minimum distance $2B$: their facing boundaries differ by $2B$ in the unit-normal direction $(c,-s)$, and unbounded parallel rays attain that distance. Hence the radius would be $B$, contradicting maximality.

On the $X$ axis the radius is at most $B/c$. On the nonnegative $Y$ axis, at height $v$, the upper wedge has distance $B/s-v$ for $0\le v\le B/s$. The distance to the right wedge starts at $B/c$ and increases. Direct projection onto its edge or vertex gives
$$
 d(v)=
 \begin{cases}
 \sqrt{(B/c)^2+v^2},&0\le v\le Bs/c^2,\\
 B+sv,&v\ge Bs/c^2 .
 \end{cases}
$$
The maximum of $\min(d(v),B/s-v)$ occurs at their intersection. It is on the edge branch exactly when $s\le1/2$. Evaluating that intersection gives the exact unrestricted inradius
$$
 R_{\max}=
 \begin{cases}
 2B/(1+s),&0<s\le 1/2,\\
 B/(2s(1-s^2)),&1/2\le s\le1/\sqrt2 .
 \end{cases}
$$
Both dominate the $X$-axis bound: in the second range $2sc\le1$, and in the first $1+s\le2c$. In particular $R_{\max}\le3B/2$ for $s\ge1/3$. On $[1/2,1/\sqrt2]$ this uses $3s(1-s^2)\ge1$, verified at its two endpoints by concavity.

## Including the origin and the offsets

Set $B=(1/r+r)/4$, $C=(1/r-r)/4$. Both original strips have half-width at most $B$ and the absolute offsets of their centers from the origin are at most $C$. First enclose each by a strip of half-width $B$ preserving its central line. For $s>0$ the unrestricted inradius just computed applies after translation. Another enclosure, without translation, uses centered strips of common half-width $D=B+C$. In these coordinates the disk center $(u,v)$ may be reflected into the first quadrant, and $u^2+v^2\le R^2$ by the origin condition. The right wedge of the centered enclosure has vertex $(D/c,0)$. Also $u\le D/(2c)$ since that vertex is outside the open disk and the origin is in its closure. If the projection of the center lies on the upper edge, its wedge distance is $D-cu+sv\le D+sR$, so $R\le D/(1-s)$. If it lies at the vertex, the edge projection condition is $v\le(D/c-u)s/c$, giving distance at most $(D/c-u)/c\le D/c^2\le D/(1-s)$. The parallel case $s=0$ satisfies $R\le D$ directly by the centered enclosure.

For $0<s\le1/3$ the two enclosures therefore give
$$
 R\le \min\big((B+C)/(1-s),\ 2B/(1+s)\big).
$$
The first term increases and the second decreases. They meet at $s=(B-C)/(3B+C)\le1/3$ with value $(3B+C)/2$. For $s\ge1/3$ the unrestricted bound gives $R\le3B/2$. Since $(3B+C)/2=1/(2r)+r/4$, this proves (1).

To see sharpness, choose two slopes equal to $r$ and put $s=(B-C)/(3B+C)$, $R=(3B+C)/2$. Take normals $(c,s)$ and $(-c,s)$ with offset $C$ in their original orientations. The central lines meet at $(0,C/s)$. The disk centered at $(0,-R)$ has radius $R$ and contains the origin on its boundary. In the translated frame its distance along the symmetry axis is $v=R+C/s\ge Bs/c^2$, so the two nearest side edges are at distance $B+sv=B+C+sR=R$. The nearer vertical wedge is at distance $B/s-v=(B-C)/s-R=R$. Consequently the open disk lies in the union of the open strips. Moving its center slightly toward zero and decreasing its radius by $s$ times that displacement yields disks containing zero strictly, with radii approaching $R$. [Exact arithmetic checks](verify.py)
