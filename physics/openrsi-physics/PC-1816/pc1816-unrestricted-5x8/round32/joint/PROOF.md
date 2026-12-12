# Combining the two companion planes

Write $G$ for 21 times the Alice marginal. Its eigenvalues are $5,6,10$. The first two bases contain $u$, the next two contain $v$, and $u,v,w$ form an orthonormal frame. All four companion bases may be complex. This proof allows an arbitrary finite fifth Alice POVM and an arbitrary finite family of finite Bob POVMs.

Let $a,b$ be eigenvectors for $10,6$, $C=|a_w|^2$ and $Z=|b_w|^2$. Use $C\ge41/50$ here. The [other tests](../README.md) cover all smaller $C$. Rephase $u,v$ so $h_i=G_{iw}\ge0$ for $i=1,2$ indexing $u,v$. Phases of zero entries may be arbitrary.

## Result

For $0\le h_1,h_2\le1/2$, order the two repeated rays by the Schur-complement share $p$ defined below, putting the smaller share first. Every surviving strategy must have
$$
 h_1<11/40,\qquad h_2>3/10,\qquad h_2-h_1>7/40,
 \qquad 1/20<p<2/5.
$$
The [remaining boxes](residual.txt) give the tighter joint restriction. In particular **both couplings at most $3/10$ exclude all companion geometries**. In trace-one units the corresponding cutoff is $1/70$.

Let $s=1-C$. Since $G=5I+5aa^*+bb^*$, the squared norm of $(G-10I)w$ is $25s-9Z$. Thus
$$
 h_1^2+h_2^2\le25s.
$$
For $s\le1/100$ the chart necessarily applies. For $s\le9/2500$ both couplings are at most $3/10$. This proves the full closed band $2491/2500\le C\le1$.

## Necessary trace condition

For a strategy with no perfect classical strategy, every word on Alice's settings must be excludable. Conditioning on a Bob setting excluding that word gives a decomposition of $G$ into positive summands annihilating the respective selected rays. Refining the fifth POVM into rank-one effects preserves this necessary condition. If $H$ has one negative eigenvalue and each of the first four bases can select a ray with nonnegative compression of $H$ to its perpendicular, a necessary inequality is
$$
 TS\le-300\sigma_2(H)\quad\text{when }T=\operatorname{tr}(GH)<0,
 \qquad S=\operatorname{tr}(G^2H).
$$
Here $\sigma_2$ is the sum of the three principal minors of order two. The [summed determinant proof](../../round31/padded/PROOF.md) uses the fifth completeness relation and $\det G=300$. It permits different selections for different $H$ and applies to mixed states.

## Two kinds of witness

In plane $(i,w)$ take the Bloch north pole at $w$. For $n=(x,y,z)$ use the form
$$
 F=\begin{pmatrix}-z-t&x+\mathrm i y\\x-\mathrm i y&z-t\end{pmatrix},\qquad t\ge0.
$$
For either companion basis in this plane, with unoriented Bloch axis $A$, some member $g$ has nonnegative expectation exactly when $|n\cdot A|\ge t$. The selected ray is the orthogonal mate of $g$. Its perpendicular is spanned by $g$ and the other repeated ray.

* For $z\ge t$, extend $F$ by zero on the other repeated ray. Select $i$ twice in the bases containing $i$. The condition $H_{ww}\ge0$ ensures both compressions are positive semidefinite. The cost $-300\sigma_2$ is $300(\|n\|^2-t^2)$, required positive.
* For $z<-t$, divide by $t-z$ to get $L_i=\left(\begin{smallmatrix}a_i&z_i\\\bar z_i&-1\end{smallmatrix}\right)$ with $a_i=(-z-t)/(t-z)\in(0,1]$ and $z_i=(x+\mathrm i y)/(t-z)$. This is a local form. It requires a partner in the other plane.

Given one local form for each plane, put $d_i=|z_i|^2/a_i$ and $F_0=1+d_1+d_2$. Use
$$
 H=\begin{pmatrix}
 a_1(1+d_2)&-z_1\bar z_2&z_1\\
 -\bar z_1 z_2&a_2(1+d_1)&z_2\\
 \bar z_1&\bar z_2&-1
 \end{pmatrix}.
$$
The anchor block has determinant $a_1a_2F_0>0$ and positive diagonal. Together with $H_{ww}=-1$ this gives exactly one negative eigenvalue. **Eliminating the other repeated coordinate $j$ gives the Schur complement $F_0 L_i/(1+d_i)$ on $(i,w)$.** Thus nonnegative expectation on $g$ implies positive semidefinite compression of $H$ on $\operatorname{span}(j,g)$. This works simultaneously for all four bases. The two other principal minors of order two are $-a_i F_0$, so
$$
 -300\sigma_2(H)=300F_0(a_1+a_2-a_1a_2).
$$

## Marginal bounds from three scalar coordinates

Write $W=G_{ww}=10-k$, $d=W-5$, $v=h_1^2+h_2^2$. Then $k=5s-Z$, $0\le Z\le s$ and
$$
 v=k(5-k)-4Z,\qquad k(4-k)\le v\le k(5-k).
$$
Here $k\le9/10$, so the increasing branches yield
$$
 5/2-\sqrt{25/4-v}\le k\le 2-\sqrt{4-v}.
$$
The Schur complement of $d$ in $G-5I$ is positive of rank one. Its trace is
$$
 r=1+k-v/d=1+4Z/d\in[1,5/d].
$$
Let $p$ be its smaller diagonal divided by $r$. Its diagonal entries are $rp,r(1-p)$ with $0\le p\le1/2$ and its off-diagonal magnitude is $r\sqrt{p(1-p)}$. Either order is allowed in a tie. Thus
$$
 X_i=G_{ii}=5+h_i^2/d+r p_i,\quad(p_1,p_2)=(p,1-p),\qquad
 \max(0,\sqrt{p(1-p)}-h_1h_2/d)\le|G_{12}|\le 5\sqrt{p(1-p)}/d+h_1h_2/d.
$$
Direct multiplication gives
$$
 (G^2)_{ii}=X_i^2+h_i^2+|G_{12}|^2,\qquad (G^2)_{ww}=W^2+v,\qquad
 (G^2)_{iw}=(21-X_j)h_i+G_{ij}h_j,
$$
and $|(G^2)_{12}|\le(11+k)|G_{12}|+h_1h_2$. All formulae allow arbitrary complex phase of $G_{12}$.

For $M=G$ or $G^2$ take $m_i$ and $e_i$ with $|M_{iw}-m_i|\le e_i$. Use $(m_i,e_i)=(h_i,0)$ or $((21-X_j)h_i,|G_{12}|h_j)$ respectively. The ordinary negative trace is bounded below by
$$
 (z+t)M_{ii}-(z-t)M_{ww}-2xm_i-2e_i\sqrt{x^2+y^2}.
$$
For the paired form a lower bound is
$$
 M_{ww}-\sum_{i=1}^2\left[a_i(1+d_j)M_{ii}+2m_i\Re z_i+2e_i|z_i|\right]
 -2|M_{12}|\,|z_1|\,|z_2|.
$$
In each case take signed endpoints over the marginal box. Both lower bounds must be positive and their product must strictly exceed the cost. Rounding $a_i$ up is safe for the cost because $a_1+a_2-a_1a_2$ is nondecreasing in each argument on the unit square.

## Exact replay

Run `python3 -B verify.py` in this directory. The [driver](verify.py) uses standard-library Python and a C++17 compiler with signed 128-bit integers. Set `JOBS=1` for serial replay. The [archive](cells.txt) gives six endpoints in units of $1/10000$, in the order $h_1,h_2,p$, then the starting side, direction resolution, depth limit and reference score. The score is just a search parameter. The [checker](verify.cpp) reconstructs all forms. No inference about a companion uses a reference score.

Each unoriented axis has a positive cube face representative. On a square patch, the same sign of $n\cdot x$ must give $\pm n\cdot x\ge t\|x\|$ at each raw corner. Convexity gives the entire normalized patch. At threshold zero every axis is allowed. For all six unordered face pairs the checker looks for one common form, quartering the larger patch on failure. Both plane covers must finish. On any two terminal pairs, either an ordinary form already excludes the configuration, or the local forms must work together. The checker rechecks the ordinary trace tests and the **full Cartesian product** of the local forms used on the two sides.

Marginal and local bounds use directed integer rounding in units of $10^{-7}$. Every square root is checked against the adjacent integer squares. For $h_i,p\le1/2$ the upper bounds on $k,X_i,|G_{12}|,|(G^2)_{12}|,(G^2)_{ii}$ are below $0.14,6.1,0.57,6.6,38$ respectively. Direction components are at most $262144$, and local $d_i\le0.38$. With $Q=10^7$, the paired negative trace numerators are below $30Q^2$ and $250Q^2$ in magnitude. After division by $Q$ the product fits signed 64-bit integers. The large planar products, squared projections and scaled radicands use signed 128-bit arithmetic.

The replay covers 1,573 overlapping marginal boxes, 100,169,454 closed pairs of patches and 109,844,710 local combinations. The driver sweeps the first two coordinates, then merges intervals in the third. It reconstructs all 155 residual boxes and checks their bounds. The complement of the certified finite union is relatively open, so every missed point is in the closure of a missed full-dimensional cell. Conversely any internal supporting plane of the residual bounds is covered, giving the strict inequalities above. The residual file includes boundaries conservatively. The uncovered coordinate volume is $2902439/50000000$ of this particular cube. This fraction has no interpretation as a probability on marginal eigenbases.
