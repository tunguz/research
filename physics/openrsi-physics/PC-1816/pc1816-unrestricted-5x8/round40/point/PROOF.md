# A linear population and coupling bound at every spectrum

Alice has two qutrit bases through each of the perpendicular rays $u,v$, with arbitrary complex companions. Write $w_0$ for their common perpendicular. Allow a finite fifth Alice POVM, any finite family of finite Bob measurements and pure or mixed shared states. Scale the Alice marginal so $G_{w_0w_0}=1$ and rephase to write
$$
 G=\begin{pmatrix}x&c&h\\ \bar c&y&g\\ h&g&1\end{pmatrix},\qquad h,g\ge0 .
$$

**Theorem.** A perfect quantum strategy with no perfect classical strategy requires
$$
                     x\ge y\quad\Longrightarrow\quad 8x+20h<7 .
$$
Exchange the anchors to get the corresponding implication for $y,g$. Both apply at a tie. There is no spectral assumption and no further condition on $c$ or the opposite coupling.

At $x=y=3/5$ both couplings must therefore be strictly less than $11/100$. In particular the point $x=y=3/5$, $h=g=4/35$, $c=0$ fails. Its eigenvalues are $(19,21,37)/35$, by separating the antisymmetric repeated coordinate. The **closed maximum-coordinate box of radius $3/980$** about this point in $(x,y,h,g,\Re c,\Im c)$ also fails. Indeed the left hand side for the larger anchor is at least
$$
 8\cdot\frac35+20\cdot\frac4{35}-28\cdot\frac3{980}=7 .
$$
The conclusion still holds when $c$ is unrestricted within the positive cone.

## Reduction to a compact strip

By the [word decomposition](../../round16/planes/PROOF.md), a viable marginal is positive definite. Assume $x\ge y$ and $8x+20h\ge7$. The [joint ellipsoid bound](../../round38/single/PROOF.md) gives $x\ge(x+y)/2>8/17>11/25$. The [population and coupling bounds](../../round38/plane/PROOF.md) yield $x<3/4$ and, if $h\ge x/5$,
$$
 x^2+9h^2\le x^2+9h^2+\tfrac25|c|^2<\tfrac{21}{25}y\le\tfrac{21}{25}x .
$$
Set $w=1/x$, $r=h/x$, $Y=y/x$ and $j(w)=(7w-8)/20$. It follows that
$$
 w>4/3,\qquad r\ge j(w),\qquad Y\le1,\qquad
 r<1/5\ \text{or}\ 1+9r^2<(21/25)w .
$$
At $w=15/8$, $j(w)=41/160>1/5$ and $1+9j(w)^2-(21/25)w$ is positive with positive derivative. This quadratic is convex and increasing thereafter. Thus $w<15/8$.

The [verifier](verify.py) takes the 66 closed rectangles of [cells.txt](cells.txt) in units of $1/10000$. Their columns give lower and upper $w$ followed by lower and upper $r$. The endpoints cut $[4/3,15/8]$ into 26 strips. For a strip $[a,b]$, start at $j(a)$ and extend the covered interval using rectangles spanning that entire strip. Its upper endpoint $e$ must satisfy
$$
                    e\ge1/5,\qquad 1+9e^2\ge (21/25)b .
$$
Every possible $r$ on the strip is then covered. This includes the boundary $r=j(w)$.

## Exact exclusion of each rectangle

Use the [Round 38 plane test](../../round38/plane/PROOF.md#certifying-both-old-axes-on-a-nonempty-cell) in its unpenalized form. In $(u,w_0,v)$ order put
$$
 M=G/x=\begin{pmatrix}C&b\\ b^*&Y\end{pmatrix},\qquad
 C=\begin{pmatrix}1&r\\r&w\end{pmatrix},\qquad
 D=\det M=(w-r^2)Y-b^*\operatorname{adj}(C)b .
$$
For a rectangle use $M_*=w_+-r_-^2\ge(w-r^2)Y$, with subscripts for interval endpoints. The [sphere checker](../../round38/plane/cover.cpp) uses the two companion pairs in $(u,w_0)$ and selects $u$ twice in the other bases. Its trace tests use $C$ and $C^2$ alone since the omitted column contributes a positive semidefinite cost. The pointwise tests project $Mf$ to $z$ in the same plane for each refined fifth ray $f$. For each pair of axis patches requiring a pointwise test, the checker proves the existence of a common Hermitian $K$ satisfying
$$
 D |f_v|^2>z^*Kz\quad (z\ne0),\qquad
 \operatorname{tr}(C^2K)>M_*,\qquad K+\operatorname{adj}(C)\succeq0 .
$$
The weighted sum over the refined fifth POVM yields $D>\operatorname{tr}(C^2K)+b^*Kb>D$. At least one projection is nonzero by completeness and invertibility. The [same argument](../../round39/point/PROOF.md#why-only-two-variables-suffice) applies for arbitrary $b$.

The verifier rounds the entries of $C,C^2$ outward in millionths and rounds the cost up. The [closed patches, rounding rules and integer ranges](../../round38/plane/PROOF.md#exact-replay) are unchanged. Run `python3 -B round40/point/verify.py` from the project directory. The reference run used 8,508,075 axis leaves, including 4,136,494 pointwise leaves, with maximum combined depth 21.
