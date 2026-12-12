# All marginals diagonal in the repeated-ray frame are excluded

Let $u,v$ be perpendicular qutrit rays and let $w$ span their common perpendicular. Take two projective Alice bases through $u$ and two through $v$, with arbitrary complex companion pairs. For **every** marginal diagonal in $(u,v,w)$, **every finite fifth Alice POVM**, and **any finite collection of finite Bob POVMs**, some Alice word survives. Thus these settings and states cannot give a perfect quantum strategy for a game without a perfect classical strategy. The result includes unequal populations of the two repeated rays, all four independent companion slopes and both azimuths.

A singular marginal already has a surviving word. For a full-rank diagonal marginal, scale its $w$ population to one and exchange the anchor labels if necessary, obtaining $G=\operatorname{diag}(x,y,1)$ with $x\ge y>0$. For each old word $W$ and each outcome of a rank-one refinement of the fifth POVM, a perfect exclusion would give a positive decomposition of $G$ supported on the five selected perpendiculars. These are necessary conditions regardless of how many Bob settings are used. Rank-one refinement preserves them and its ray projectors sum to the identity with positive weights. [Conditional operators and singular marginals](../../round16/planes/PROOF.md) · [Weighted fifth refinement](../../round26/eight/PROOF.md)

## Two unequal populations in the trace identities

Take a Hermitian $H$ having one negative eigenvalue and nonnegative compressions on the four selected old perpendiculars. Whenever $\operatorname{tr}(GH)<0$, the fifth-ray determinant bound, summed with the positive weights, requires
$$
 \operatorname{tr}(GHGHG)+(1+x+y)\sigma_2(GH)\le0 .
$$
This also applies to the negative of a rank-one projector when all selected compressions vanish. Here $\sigma_2$ is the sum of the three principal minors of order two. [Determinant argument](../../round23/planar/PROOF.md)

Use the plane $(u,w)$ and select $u$ from both bases through $u$. Write each near and far companion from the other two bases as $u+r e^{i\phi}w$ and $r u-e^{i\phi}w$ before normalization. Order their slopes as $0\le r\le s\le1$. For the form with diagonal $(-1,0,b)$, $H_{uw}=\zeta$ and no other couplings, the necessary trace inequality is
$$
 (x-b)(x^2-b)\le xy(b+|\zeta|^2),\qquad b<x. \tag{1}
$$
Admissibility of the old slots depends only on the slopes and phases. Three choices from the planar construction give the following tests. [Arc and two-slope constructions](../../round26/eight/PROOF.md)

- Set $b=rs$ and $\zeta=-(s-r)e^{-i\phi_s}/2$. Then $b+|\zeta|^2=(r+s)^2/4$. In an interval box one may upper-bound $rs,r+s,xy$ in (1) and lower-bound $x,x^2$ when the two lower factors are positive.
- Set $b=0$ and $|\zeta|^2=P<x^2/y$. Such a form violates (1). Its phase can be chosen for every pair of azimuths provided $4P\ge1$, $4Ps^2\ge1$, and
$$
  2r^2+1-4P\le\sqrt{(4P-s^2)(4P-1/s^2)}.
$$
This follows by intersecting the allowed arcs of phases. The right side increases with $s\le1$. For a marginal cell with endpoints $x_-,x_+,y_-,y_+$ choose the single rational value $P=(1-10^{-9})x_-^2/y_+$. At $x_-=0$ the arc test does not apply.
- Set $b=0$ and choose among $\zeta=(\pm1/(2s)\pm i/2)e^{-i\phi_s}$ when $s>0$. Both real signs pass the larger slope. Some corner has transverse projection at most $-1/2$ in the smaller pair's frame, so also passes that pair. Equation (1) requires $4x^2s^2\le y(1+s^2)$. This inequality is automatic at $s=0$.

The same tests apply to the $(v,w)$ plane with $x,y$ exchanged.

For the two-plane form with diagonal $(a,b,-1)$ and $H_{uw}=z e^{-i\phi_s}$, $z\ge0$, the trace test becomes
$$
 1+a^2x^3+b^2y^3+(1+x+y)abxy
 \le (1+x+y)(ax+by)+xy z^2,\qquad ax+by<1 . \tag{2}
$$
If $R,S$ bound the smaller and larger slopes in $(u,w)$ and $Q$ bounds both slopes in $(v,w)$, set
$$
 a=\max(R^2+2Rz,S^2-2Sz),\qquad b=Q^2(1+z^2/a).
$$
Selecting the nearer-to-$w$ ray in each pair gives the requisite four nonnegative compressions. The uncoupled choice $z=0$, $a=S^2$, $b=Q^2$ is also valid. All moving forms use upper endpoints $S,Q>0$. The coupled tests choose $z=j(S-R)/32$ for $1\le j\le16$ when $R<S$. The exact checker interpolates both trace expansions on an integer grid exceeding the separate degrees in each variable. [Compression and Schur complement](../../round26/eight/PROOF.md)

## The marginal triangle

Put $p=x+y$. When $p\le3/4$, use $(a,b,z)=(1,1,0)$ in (2). The left side minus the right side is $(1-p)(1-p^2)+(1-2p)xy$. For $p\le1/2$ this is positive. For $1/2\le p\le3/4$ the upper bound $xy\le p^2/4$ gives the positive lower bound $(1-p/2)(1-p/2-p^2)$.

When $x\ge5/6$, the Round 26 larger-anchor coherence test excludes $G_{uw}=0$. Explicitly, set $P=104/125$ and $b=1/(4P)$. If $s\le1/(2\sqrt P)$, take $\zeta=0$ and this $b\ge s^2$. Dividing (1) by $x^2$ gives the necessary inequality $(x-b)(1-b/x^2)\le b$ since $y\le x$. The left side increases with $x\ge5/6$ and already exceeds $b$ there. If $s\ge1/(2\sqrt P)$, the two allowed arcs instead permit $b=0$ and $|\zeta|^2=P$. For $s\le\sqrt P$ the first-arc half angles satisfy $L_r\ge L_s\ge\pi/3$ and the opposite arc at $s$ exists. For $s\ge\sqrt P$, all three half angles $L_r,L_s,D_s$ are at least $\pi/4$ because $2P^2>1$ and $s\le1$. Both cases give $2L_r+L_s+D_s\ge\pi$ and $P<5/6\le x^2/y$. [Larger-anchor bound and definitions of the arcs](../../round26/eight/PROOF.md)

It remains to cover the closed triangle $0\le y\le x\le5/6$. The disk tests below apply to positive populations. Zero populations have already been excluded by the rank argument.

## Eliminating the fifth measurement and covering both slope pairs

For positive slopes $(r,s)$ in a plane, let $L=(r+1/r+s+1/s)/4$ bound the sum of its two strip half-widths. Write $L,M$ for upper bounds on these widths in $(u,w)$ and $(v,w)$. A necessary condition is $LM\ge1+\sqrt{xy}$. In addition, put $A=(y/x)^2 L^2$ and $B=(x/y)^2 M^2$. Viability requires
$$
 A>y,\quad B>x,\quad
 B(A-y)^3+y(A-y)\ge A+x(A-y)^2
$$
and the analogous cubic with $(A,y)$ and $(B,x)$ exchanged. These conditions follow from the two disks at every fifth ray and the weighted completeness of the POVM. The fifth outcome $w$ and the other coordinate exceptions are treated separately in the disk proof, including the point $x=y=1/2$. For an entire cell use the upper ratio $y_+/x_-$ in $A$ and $x_+/y_-$ in $B$. Given any such upper bounds, the same necessary inequalities hold with the true $x,y$. Positive and negative terms are bounded separately. A slope bin starting at zero can contribute an unbounded width, in which case its width tests are skipped. The other inequalities remain available. [Disk hull and coordinate cases](../disks/PROOF.md)

The archive records one slope partition per population cell. For each plane separately, divide both slope axes into $n$ equal intervals. In a fixed larger-slope bin $j$ and a group of smaller-slope bins, apply the three one-plane tests to each possible smaller bin $i\le j$. The width upper bound decreases as $i$ increases, so the first surviving bin gives an upper bound on the width of the entire group at $j$. Use the whole group's upper slope $R$ for the smaller slope. Decreasing $j$ across this group, retain an entry only if its width exceeds every earlier one. Every dropped entry has both width and larger slope bounded by a retained entry with the same $R$. This procedure is valid separately in the two planes, including both possible orderings of the settings in each. Every pair of retained entries must fail a disk test, (2), or its exchanged version. The azimuths enter only in selecting a permitted witness, and give no restrictions on the chart.

The verifier reconstructs the triangle from its 55 initial closed cells of side $1/12$, recursively quartering each missing cell and keeping the part on $y\le x$. A child touching the diagonal only at a corner is covered by its neighbour on the diagonal. It replays all **1,472 closed leaves**, with finest population side $1/1536$ and finest individual slope bin $1/320$. It rejects missing, duplicate and extraneous cells. All arithmetic uses Python integers and rational numbers. [Exact verifier](verify.py) · [Population cells](cells.json)
