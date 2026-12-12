# A trace witness for every pair of companion axes

Let $u,v$ be the perpendicular repeated rays and $w$ their common perpendicular. Suppose $v$ is a marginal eigenray with eigenvalue $6/21$. Scale the marginal by 21 and denote the result by $G$. Its restriction $C$ to $P=\operatorname{span}(u,w)$ has eigenvalues $5,10$, and $D=\det G=300$. There are two bases through each repeated ray. The proof permits arbitrary complex companions, a finite fifth Alice POVM, and any finite family of Bob POVMs.

## The necessary trace inequality

If each of the four old bases can select a ray on whose perpendicular $H$ has positive semidefinite compression, any viable strategy must satisfy
$$
   TS\le-D\,\sigma_2(H),\qquad T=\operatorname{tr}(GH)<0,\qquad S=\operatorname{tr}(G^2H),
$$
for $H$ with one negative eigenvalue. Here $\sigma_2$ is the sum of its three principal minors of order two. [Earlier trace theorem](../../round28/ceiling/PROOF.md)

Indeed, for each fifth ray $f$ in a rank-one refinement, viability of the word gives positive summands of $G$ annihilating their respective selected rays. This is necessary for mixed and pure states by conditioning on Bob's measurement. If $X$ is the fifth summand and $K=G^{1/2}HG^{1/2}$, then $G^{-1/2}XG^{-1/2}$ is a positive contraction on $(G^{1/2}f)^\perp$. Its pairing with $K$ is at most $T$ because all other summands pair nonnegatively with $H$. The compression of $K$ has at most one negative eigenvalue, so its smaller eigenvalue is at most $T$ and its larger one is nonnegative. The determinant of the compression of $K-TI$ is therefore nonpositive. Summing the cofactor expression for this determinant with the fifth POVM weights gives $\operatorname{tr}[G\operatorname{adj}(K-TI)]\le0$. In dimension three $\operatorname{adj}(K-TI)=TK+\operatorname{adj}K$. The trace of the two terms against $G$ is $TS+D\sigma_2(H)$. This argument also covers singular $H$. [Word decomposition](../../round16/planes/PROOF.md) · [Fifth-outcome inequality](../../round23/fifth/PROOF.md)

## Admissible choices in all four bases

In the plane $P$ take the north Bloch pole to be $w$. Rephase the coordinates so that $C_{uw}$ is real and nonnegative. If $p$ is the squared overlap of $u$ with the top eigenray of $C$, put
$$
 e=(2\sqrt{p(1-p)},0,1-2p),\qquad C=(15I+5e\cdot\sigma)/2.
$$
Choose $H|_P=n\cdot\sigma-tI$, set $H_{vv}=B$ and set the cross entries with $v$ to zero. Take $t\ge0$ and $\Delta=\|n\|^2-t^2>0$, so the block has one negative eigenvalue. In each basis through $v$ the companions form a qubit basis with unoriented Bloch axis $A$. When $|n\cdot A|\ge t$ one companion's expectation is nonnegative. Select its orthogonal mate. The full perpendicular compression has the two nonnegative diagonal entries $B$ and the mate's complement expectation.

The two bases through $u$ supply the other selections in either of the following ways.

- If $n_z\ge t$, set $B=0$ and select $u$ in both bases. The compression to $(v,w)$ is diagonal with entries $0,n_z-t$.
- If $-n_z>t$, put $J=-n_z-t=H_{uu}>0$ and $B=(25/72)\Delta/J$. Eliminating the positive $u$ entry leaves the Schur complement $\operatorname{diag}(B,-\Delta/J)$ on $(v,w)$. In each of these two qubit bases the nearer-to-$v$ companion $g$ has $|g_w|^2/|g_v|^2\le25/72$ by the clean-plane slope lemma. Its Schur-complement expectation is nonnegative, so $H$ is positive semidefinite on $\operatorname{span}(u,g)$. Select the companion orthogonal to $g$. Equality in the slope cap is included. [Slope lemma and exact check](../planar/CAP.md)

The second choice allows negative $H_{ww}$ while preserving admissibility. Write $s=n\cdot e$. Since $C^2=(125I+75e\cdot\sigma)/2$, the negative traces and determinant cost are
$$
    -T=15t-5s-6B,\qquad -S=125t-75s-36B,\qquad
    -D\sigma_2(H)=300(\Delta+2tB).
$$
Whenever both negative traces are positive and their product exceeds the cost, this choice of $H$ excludes the strategy.

## Exact cover of the tilted block and the two axes

Write $\beta=\sqrt{p/(1-p)}$. On a closed interval $l\le\beta\le h$ the checker uses
$$
 s\le\max_{(a,b)\in\{(l,l),(l,h),(h,h)\}}
       \frac{(1-ab)n_z+(a+b)n_x}{1+ab}.
$$
Substitute $\beta=(l+hy)/(1+y)$ for $y\ge0$ in $s=[(1-\beta^2)n_z+2\beta n_x]/(1+\beta^2)$. The coefficients of the resulting quadratic denominator are $1+l^2,2(1+lh),1+h^2$, all positive. The ratio is a convex combination of the three displayed coefficient ratios, including the endpoint limit $y\to\infty$. Thus the upper bound supplies simultaneous lower bounds on both negative traces for every tilt in the interval.

The verifier tries every integer normal with $\max_i|n_i|=5$ and thresholds $t=j/16$ up to $|n_z|$. For each normal it keeps the first threshold that strictly violates the trace inequality throughout the interval. A qubit axis can be oriented to meet a positive face of the unit cube. On a closed face patch the checker verifies the same signed inequality $\pm n\cdot x\ge t\|x\|$ at all four raw corners $x$. Linearity and convexity extend it to the full patch after normalization. Threshold zero admits every axis.

The cover starts from all six unordered face pairs, including two axes on the same face. Each pair must have a common admissible form. On failure the checker quarters the less subdivided patch and visits every child. Reaching the depth limit without a witness fails the replay. All trace and inclusion decisions use integer or rational arithmetic. [Standalone verifier](verify.py)

| Closed $\beta$ interval | Certified patch pairs | Pairs certified using $B>0$ |
|---|---:|---:|
| $[0,1/10]$ | 2,265 | 1,853 |
| $[1/10,1/5]$ | 1,335 | 989 |
| $[1/5,3/10]$ | 2,199 | 1,328 |
| $[3/10,2/5]$ | 894 | 407 |
| $[2/5,1/2]$ | 294 | 71 |
| $[1/2,2/3]$ | 216 | 26 |
| **Total** | **7,203** | **4,674** |

## The rest of the tilt range

At $\beta=2/3$ one has $p=4/13$. For $4/13\le p\le1/2$, use $t=B=0$ and $n=(-1,0,0)$. Every old qubit axis admits it, and the two negative traces have product $1500p(1-p)\ge54000/169>300$. For $1/2\le p\le1$ take $n=-e$ and $t=B=0$. Here $n_z\ge0$, $s=-1$, and the product is $375>300$. Both witnesses have $\Delta=1$. These two analytic inequalities include the join and the endpoint $p=1$. [Endpoint checks](verify.py)
