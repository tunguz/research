# A population and coupling bound at every spectrum

Let Alice's first four bases each contain one of two perpendicular repeated rays $u,v$, with two occurrences each. Allow arbitrary complex companion bases, any finite fifth POVM, any finite family of finite Bob measurements, and pure or mixed shared states. Let $w_0$ complete the frame. Scale the Alice marginal $G$ to $G_{w_0w_0}=1$ and choose phases so that
$$
 G=\begin{pmatrix}x&c&h\\\bar c&y&g\\ h&g&1\end{pmatrix},
 \qquad h,g\ge0 .
$$

**Theorem.** If a perfect quantum strategy has no perfect classical strategy, then
$$
           x\ge y,\quad x\ge 16/25 \quad\Longrightarrow\quad h<9/100 .
$$
The implication applies after exchanging the anchors as well, including both orientations when $x=y$. The proof uses only the companion pairs in the $(u,w_0)$ plane and the fact that $u$ is repeated twice. There is no spectral restriction.

In particular every marginal satisfying $x,y\ge0.64$ and $h,g\ge0.09$ is excluded. This contains the **closed radius $1/100$ box** about $(x,y,h,g,\Re c,\Im c)=(0.65,0.65,0.10,0.10,0,0)$ in the maximum norm. The conclusion holds for every $c$ allowed by positivity. The center has eigenvalues $(12,13,21)/20$ in this normalization, as follows by splitting off $(u-v)/\sqrt2$.

## Reduction to eighteen rectangles

By the [word decomposition](../../round16/planes/PROOF.md) a viable marginal is positive definite. Suppose $x\ge y$, $x\ge16/25$ and $h\ge9/100$. The [Round 38 bounds](../../round38/plane/PROOF.md) give $x<3/4$ and $h<x/5$. Indeed $h\ge x/5$ would imply
$$
 (21/25)x\ge(21/25)y>x^2+9h^2\ge (34/25)x^2,
$$
impossible since $(34/25)(16/25)>21/25$. Put $w=1/x$, $r=h/x$, $Y=y/x$. It suffices to exclude the region
$$
       4/3\le w\le25/16,\qquad (9/100)w\le r\le1/5,\qquad Y\le1 .
$$
The [verifier](verify.py) covers its $(w,r)$ projection by 18 closed rectangles in units of $1/10000$. For each of the 11 strips cut out by the $w$ endpoints, the $r$ intervals of the rectangles spanning that entire strip must cover $[9w_-/100,1/5]$, where $w_-$ is the strip's left endpoint. This includes the sloping lower boundary.

The same cover directly proves the radius statement without invoking the earlier population and coupling bounds. Inside the radius box choose the larger anchor as $x$. Then $x\le0.66<3/4$ and $h\le0.11<x/5$ already.

## Why only two variables suffice

In $(u,w_0,v)$ order let
$$
 M=G/x=\begin{pmatrix} C&b\\ b^*&Y\end{pmatrix},\qquad
 C=\begin{pmatrix}1&r\\ r&w\end{pmatrix},\qquad
 D=\det M=(w-r^2)Y-b^*\operatorname{adj}(C)b .
$$
On a rectangle use $M_*=w_+-r_-^2$ to bound $(w-r^2)Y$ above. This is the [unpenalized plane test](../../round38/plane/PROOF.md#certifying-both-old-axes-on-a-nonempty-cell) with $\eta=0$.

For clarity, consider a block $F$ on $(u,w_0)$, extended by zero on $v$, with $F_{w_0w_0}\ge0$ and $\det F=-\Delta<0$ on its plane. Choose $u$ in each basis through $u$. For both bases through $v$ require a companion with nonnegative expectation of $F$ and select its mate. With $T=-\operatorname{tr}(CF)>0$, the summed determinant test requires
$$
 T[-\operatorname{tr}(C^2 F)]\le \Delta(w-r^2)Y-b^*FCF b\le \Delta M_* .
$$
This proves the trace test uniformly in $b$. For a refined fifth ray $f$, let $z$ be the projection of $Mf$ onto $(u,w_0)$. The individual determinant test requires $D|f_v|^2\ge -T z^*F z/\Delta$. The [sphere checker](../../round38/plane/cover.cpp) combines these inequalities for the same $z$. On each surviving pair of old-axis patches it proves a Hermitian lower bound $K$ with
$$
 D|f_v|^2>z^*Kz\quad(z\ne0),\qquad
 \operatorname{tr}(C^2K)>M_*,\qquad K+\operatorname{adj}(C)\succeq0 .
$$
At least one projection is nonzero by completeness and invertibility. Summing with the fifth POVM weights gives
$$
 D>\operatorname{tr}(C^2K)+b^*Kb>M_*-b^*\operatorname{adj}(C)b\ge D ,
$$
a contradiction. Thus this step too allows the entire coupling column $b$.

The checker encloses $1+r^2,w^2+r^2,(1+w)r$ at the two endpoints and uses outward rounding in millionths. It reuses the [closed patches and integer checks](../../round38/plane/PROOF.md#exact-replay) unchanged. Run `python3 -B round39/point/verify.py` from the project directory.

The reference run checked 2,175,207 axis leaves, including 1,109,898 pointwise leaves, at maximum combined depth 20.
