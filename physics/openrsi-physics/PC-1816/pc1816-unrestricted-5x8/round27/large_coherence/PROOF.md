# A large anchor coherence with the common perpendicular as an eigenray

Normalize the Alice marginal by its $w$ population, choose the larger anchor population first, and suppose its only possibly nonzero off-diagonal pair joins $u$ and $v$. Thus
$$
 G=\begin{pmatrix}x&c&0\\ \bar c&y&0\\0&0&1\end{pmatrix},\qquad
 x\ge y>0,\qquad e=|c|/\sqrt{xy}.
$$
**If $e\ge1/5$, every geometry of the four companion bases is excluded.** Every finite fifth Alice POVM and every finite collection of Bob POVMs are allowed. Singular marginals, including $e=1$ and zero $w$ population, already fail the word decomposition test. [Rank argument](../../round16/planes/PROOF.md)

## Coherence corrections

All the old-slot compressions in the diagonal proof concern the geometry alone. Each of its one- and two-plane forms therefore applies to the present marginal whenever its trace is negative. The trace against $G$ is independent of $c$, since the forms have $H_{uv}=0$. Writing $D=|c|^2$, the left side minus the right side of the planar trace inequality acquires the positive correction $D(x+|\zeta|^2)$. Thus
$$
 (x-b)(x^2-b)+D(x+|\zeta|^2)\le xy(b+|\zeta|^2),\qquad b<x.
$$
For $b=0$ this requires
$$
 |\zeta|^2\ \ge\ \frac{x^2/y+e^2 x}{1-e^2}.
$$
The squared-radius arc test and the four-corner tilt test can use this stronger threshold. For the $b=rs$ form, with $r\le s$ the two actual slopes, the correction is $D[x+(s-r)^2/4]$. [Old-slot choices in the two planes](../diagonal/PROOF.md)

For the two-plane form with diagonal $(a,b,-1)$ and $|H_{uw}|=z$, the necessary inequality is
$$
 1+a^2x^3+b^2y^3+(1+x+y)abxy
 +D\{a^2x+b^2y+ab(x+y-1)+z^2\}
 \le (1+x+y)(ax+by)+xy z^2,\qquad ax+by<1 .
$$
For nonzero couplings to both anchors, replace $z^2$ everywhere in the two-plane expression by $|H_{uw}|^2+|H_{vw}|^2$. To see the cancellation, let $C$ be the upper $2\times2$ block of $G$ and $L=(H_{uw},H_{vw})^T$. In the trace expansion all contributions involving $L$ sum to $L^*[C^2-(x+y)C]L=-\det(C)\lVert L\rVert^2$ by Cayley–Hamilton. This works for arbitrary relative phases of $c$ and the two couplings.

Both single-coupling formulas follow by expanding $\operatorname{tr}(GHGHG)+(1+x+y)\sigma_2(GH)$. The only off-diagonal pairs in $G,H$ join $u$ to two different coordinates, so independent rephasing makes both entries real for this expansion. The verifier multiplies the matrices directly and checks the polynomial identities on a full integer interpolation grid of sufficient degree.

## A two-plane witness directed along the azimuth bisectors

The same trace test that bounds the slopes constrains their azimuths. Fix any squared test radius $P$ strictly below the critical planar ratio above and put $q=1/(4P)$ when $P>0$. Suppose the actual larger slope satisfies $s^2>q$. Both the first admissible arc at $r$ and the opposite arc at $s$ exist, with half angles
$$
 L_r=\arccos(r/(2\sqrt P)),\qquad D_s=\arccos(1/(2s\sqrt P)).
$$
At $r=0$ the first pair puts no restriction, and the allowed opposite arc at $s$ already gives an exclusion. Otherwise let $\alpha\in[0,\pi]$ be the smaller separation of the two nearer-ray azimuths. The distance between the two indicated arc centers is $\pi-\alpha$. Overlap would give a strict planar obstruction. Hence $\pi-\alpha>L_r+D_s\ge2D_s$, yielding
$$
 \cos(\alpha/2)>\sqrt{1-q/s^2}.
$$
Choose a coupling with magnitude $z$ and phase directed along the midpoint of the nearer-ray azimuths. For either slope $0\le d\le s$, the companion perpendicular to the nearer-to-$w$ outcome has nonnegative qubit compression whenever its anchor diagonal is at least $d^2-2dz\cos(\alpha/2)$. Convexity in $d$ bounds this requirement by the larger of zero and its value at $s$. If $s\le S$ and $S^2>q$, the sufficient diagonal is therefore
$$
 a_0=\max(q,S^2-2z\sqrt{S^2-q}).
$$
Indeed for $s^2\le q$ use $d^2\le q$. Otherwise the function $v-2z\sqrt{v-q}$ is convex for $q\le v\le S^2$ and is bounded by its endpoint maximum. The checker takes a rational lower bound $g$ on $\sqrt{S^2-q}$ by integer square root at scale $10^8$, uses $z=i g/16$ for $1\le i\le8$, and replaces the square root by $g$ in the sufficient diagonal. It can also use the single-plane form directed along the larger slope's azimuth as in the diagonal proof. [Slope-aligned form](../diagonal/PROOF.md)

Make these choices independently in the two planes, giving nominal diagonals $a_0,b_0>0$, couplings $z_u,z_v$ in magnitude, and respective larger-slope bounds $S,T$. For the full three-dimensional perpendiculars it suffices to take
$$
 A\ge a_0+S^2z_v^2/B,\qquad B\ge b_0+T^2z_u^2/A .
$$
These are the two Schur complements on an anchor and the selected qubit perpendicular. For example, choose $A=a_0+S^2z_v^2/b_0$ and then $B=b_0+T^2z_u^2/A$. The checker also tries the reverse order. This gives a single admissible $H$ with diagonal $(A,B,-1)$ and squared coupling norm $z_u^2+z_v^2$ throughout each indicated geometry. Since the upper block is positive definite, $H$ has exactly one negative eigenvalue.

## Uniform signs over the full coherence interval

For each population cell $[x_-,x_+]\times[y_-,y_+]$ put $E=(1/5)^2$. In the arc and tilt tests choose a squared radius $(1-10^{-9})(x_-^2/y_++E x_-)/(1-E)$. In the $rs$ test use $D\ge E x_-y_-$ and a lower bound for $(s-r)^2$. When the interval for $x^2-rs$ crosses zero the negative lower endpoint is multiplied by an upper bound for $x-rs$. The two-plane checker bounds the coefficient of $D$ from below. When that lower bound is nonnegative it uses $E x_-y_-$. Otherwise it uses $x_+y_+$, which bounds $D$ from above by positivity. These tests include all phases of $c$ and of the two selected coupling directions.

The large-population tail $x\ge5/6$ is already excluded by the larger-anchor bound since $G_{uw}=0$. For $p=x+y\le3/4$, take $H=\operatorname{diag}(1,1,-1)$. The trace test has strictly positive left side minus right side, equal to $(1-p)(1-p^2)+(1-2p)(xy-D)$. For $p\le1/2$ use $xy-D\ge0$. Otherwise use $xy-D\le p^2/4$, yielding the lower bound $(1-p/2)(1-p/2-p^2)>0$. [Large-population tail](../../round26/eight/PROOF.md)

The verifier partitions the remaining ordered population triangle into **546 closed cells**, with finest side $1/1536$. Each leaf divides the two slope axes of each plane independently and filters with the two planar trace choices and the tilt test. For each group of smaller slopes it retains the largest possible larger slope. These two upper endpoints suffice for both the diagonal and tilted two-plane forms, and every pair of retained groups from the opposite planes is tested. All tests are integer inequalities. The exclusion uses no fifth-ray strip or disk condition. [Exact replay](verify.py) · [Population cells](cells.json)
