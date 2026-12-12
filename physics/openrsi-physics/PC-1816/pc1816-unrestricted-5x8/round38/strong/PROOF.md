# A uniform upper bound of 5/9 for the largest eigenvalue

In perpendicular type 3, a perfect strategy without a perfect classical strategy must have
$$
 \boxed{\lambda_{\max}(G)<5/9}
$$
for Alice's trace-one marginal $G$. This sharpens [59/100](../../round28/ceiling/PROOF.md). The result permits all eigenbases, complex companion bases, mixed states, a finite fifth Alice POVM and any finite family of finite Bob POVMs. In particular it excludes the boundary at $5/9$ for $5\times8$.

Assume there is no perfect classical strategy. We use the [necessary positive decompositions](../../round16/planes/PROOF.md) of the marginal for every Alice word. They already exclude singular marginals. In the repeated-ray frame rephase the coordinates and swap the anchors if necessary so that
$$
 G=\begin{pmatrix}a&c&h\\\bar c&b&g\\ h&g&w\end{pmatrix},
 \qquad a\ge b,\quad h,g\ge0,\qquad p=a+b=1-w .
$$
Here $w$ denotes the population of the common perpendicular. Write $C$ for the two-by-two anchor block, $z\ge v$ for its eigenvalues, $A=\det C$, $D=\det G$, $d=(h,g)^T$ and $Q=h^2+g^2$. Set
$$
 k=d^*\operatorname{adj}(C)d/Q\in[v,z]
$$
when $Q>0$ and take $k=v$ otherwise. Then $D=wA-kQ$.

## Restricting the two anchor eigenvalues

The [joint ellipsoid bound](../single/PROOF.md) in trace-one units gives
$$
 \lambda_{\max}(G)<p+\min(p/16,\sqrt A/8). \tag{1}
$$
Each [equatorial phase test](../../round28/disks/PROOF.md#phase-tests-on-three-coordinate-planes) gives $4\Re(\overline{G_{ij}}(G^2)_{ij})\le D$. In particular
$$
 4(a+w)h^2+4E\le D,\qquad 4(b+w)g^2+4E\le D,
 \qquad E=hg\Re c .
$$
Since $kQ=bh^2+ag^2-2E$, adding the two tests and rearranging the first one give
$$
 (2-k)Q\le wA,\qquad 2(1+w)h^2+(2a-k)Q\le wA .
$$
The second coefficient $2a-k$ is nonnegative by $2a\ge p\ge k$. Thus
$$
 Q\le wA/(2-z),\qquad h^2\le wA/[2(1+w)]. \tag{2}
$$

Suppose $\lambda_{\max}(G)\ge L=5/9$. For $w,z<L$, the Schur complement of $LI-C$ gives
$$
 (L-w)(L-z)(L-v)\le (L-k)Q .
$$
Multiplying by $(2-k)/(L-k)$ and using its monotonic increase in $k$ yields
$$
 (L-w)(L-z)(2-v)\le wA . \tag{3}
$$
When $w<L\le z$, (3) also holds because its left side is nonpositive. No choice of the orientation of $d$ remains in this test.

For the anchor pair, $4p|c|^2+4E\le D$ implies $4p|c|^2\le wA$, since $bh^2+ag^2+2E\ge0$ by positivity of $C$. Consequently
$$
 ab\le\min\{p^2/4,A(4-3w)/(4p)\},\qquad a=p/2+\sqrt{p^2/4-ab}. \tag{4}
$$

## The companion slope alternative

Set $\rho=71/100$ and $\beta=1/(4\rho^2)$. Because $\rho^2\ge1/2$, the [two-slope lemma](../../round27/planar/PROOF.md#a-two-slope-alternative) on the plane of the larger anchor and the common perpendicular gives either
$$
 H_1=\begin{pmatrix}-1&0\\0&\beta\end{pmatrix}
 \quad\text{or}\quad
 H_2=\begin{pmatrix}-1&\zeta\\\bar\zeta&0\end{pmatrix},\qquad |\zeta|=\rho .
$$
Here the form is extended by zero on the remaining coordinate. One companion in each of the two bases on this plane has nonnegative expectation. Selecting its mate and the larger anchor twice therefore gives four nonnegative perpendicular compressions. The [summed determinant bound](../../round31/padded/PROOF.md#the-necessary-trace-inequality) requires the product of $-\operatorname{tr}(GH_i)$ and $-\operatorname{tr}(G^2H_i)$, when both are positive, to be at most $D\beta$ and $D\rho^2$, respectively.

The following lower bounds on the two factors suffice.
$$
\begin{array}{c|cc}
 &-\operatorname{tr}(GH_i)&-\operatorname{tr}(G^2H_i)\\\hline
 1 &a-\beta w &a^2-\beta(w^2+Q)\\
 2 &a-2\rho h &a^2-2\rho(a+w)h-\rho^2 Q
\end{array}
$$
In the second row use $|(G^2)_{uw}|\le(a+w)h+|c|g$ and $|c|^2-2\rho|c|g\ge-\rho^2 g^2$. The code uses lower $a$ and upper $h,w$ in this row. In particular, when its first lower factor is positive, the second expression is increasing in $a$ on the whole permitted interval. Both rows must give a strict contradiction to discard a box.

## Exact replay

Run `python3 -B round38/strong/verify.py` from the project directory. [The verifier](verify.py) quarters the unit square in $w$ and $t=(z-v)/2$. It intersects the upper $t$ endpoint with $p_{\max}/2$, then uses
$$
 z=p/2+t,\qquad v=p/2-t,\qquad A=p^2/4-t^2 .
$$
For (1) it uses upper $p,A$. For (3) it requires the upper $w$ endpoint below $L$ and takes upper $w,z,v,A$. A positive left side for the box then guarantees $z<L$. For the slope tests it uses (4) to bound $a$ below, (2) to bound $h,Q$ above and $D\le wA$. Square roots are directed to multiples of $10^{-8}$. All other comparisons use rational arithmetic.

| Reason | Closed leaves |
|---|---:|
| Outside the ordered eigenvalue range | 3 |
| Joint ellipsoid | 423 |
| Coupling sum | 2,853 |
| Both slope alternatives | 541 |
| **Total** | **3,820** |

The finest square has side $1/16384$. The proof does not require the [independent convex-hull criterion](PURITY.md).
