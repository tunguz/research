# The four-ray path and the five-ray pentagon

Every complex qutrit realization of **5×8 type 19** has a word surviving any finite collection of Bob POVMs at **every shared state**. For **5×8 type 13**, the same conclusion holds whenever Alice's trace-one marginal satisfies $\|G-I/3\|_{\mathrm{op}}\le1/39$. These types account for 276,187 and 1,566,647 archived projective skeletons, respectively. The proofs start from pairs of shared rays meeting four of the five bases. [Incidence census](../../round12/shared_ray_exclusions/aa_sharing_census_r11.json)

## Three words from a pair of shared rays

If a Bob setting excludes a word, the Alice marginal decomposes into positive operators, each annihilating one ray in that word. This follows by grouping the positive conditional states on Alice's side according to a selected ray on which their Born probability is zero. It holds for mixed shared states as well. A common viable marginal must permit such a decomposition for every word. [Marginal and word reduction](../../round16/planes/PROOF.md)

Suppose $r,t$ together meet four bases. Choose them wherever available, and let $x$ run over the three unit rays of the fifth basis. For any positive multiple $Q$ of a viable marginal the $3\times3$ Gram matrix for $(r,t,x)$ in the form $Q$ has a **positive semidefinite comparison matrix**. This matrix keeps the diagonal entries and takes the negative absolute values of the off-diagonal entries. To see this, group the positive decomposition into three matrices, each annihilating its assigned ray. In the resulting three Gram matrices a row and its column vanish, leaving only a positive $2\times2$ block. Negating the absolute value of its off-diagonal entry preserves positivity. Each pair of labels appears in only one such block, so the three comparison matrices sum to the comparison matrix for $Q$. The construction also works when two labels coincide.

Write $g_u=\langle u,Qu\rangle$, $q_{uv}=\langle u,Qv\rangle$ and $h_{uv}=\langle u,Q^2v\rangle$. At $Q=I$ the nonnegative determinant says
$$
 1\ \ge\ |\langle r,t\rangle|^2+|\langle t,x\rangle|^2
       +|\langle x,r\rangle|^2
       +2|\langle r,t\rangle\langle t,x\rangle\langle x,r\rangle|.
$$
Summing over $x$ and using the triangle inequality on the resolution of $\langle t,r\rangle$ shows that $5|\langle r,t\rangle|^2\le1$. In both census types, two neighbouring shared rays lie in the same basis and are orthogonal. Every pair of non-neighbours meets four bases. The four shared rays of the path have three non-neighbour pairs, so their frame operator $S=\sum_u uu^*$ would satisfy $\operatorname{tr}S^2\le4+6/5<16/3$. This contradicts $\operatorname{tr}S^2\ge(\operatorname{tr}S)^2/3$. The analogous pentagon estimate is $\operatorname{tr}S^2\le5+10/5<25/3$.

## A uniform marginal neighbourhood for the path

In path order the four shared rays are $r_0,r_1,r_2,r_3$, with census labels $2,0,1,3$. Use $r_1,r_2$ as the first two coordinate axes. The remaining component of $r_0$ outside $r_2$ and that of $r_3$ outside $r_1$ both lie on the third axis. Consequently
$$
 |\langle r_0,r_3\rangle|^2
 = (1-|\langle r_0,r_2\rangle|^2)(1-|\langle r_1,r_3\rangle|^2).
$$
Some non-neighbour pair has absolute overlap at least $8/13$. Otherwise the left side's square root would be at least $1-(8/13)^2>8/13$.

Set $Q=3G$ and $e=1/13$. On the claimed ball, $\|Q-I\|_{\mathrm{op}}\le e$ and $\|Q^2-I\|_{\mathrm{op}}\le2e+e^2$. Sum the three nonnegative comparison determinants over $x$. The sum of the $g_x$ is 3 and $\sum_x |q_{ux}|^2=h_{uu}$. The triangle inequality gives $\sum_x|q_{rx}q_{xt}|\ge|h_{rt}|$. Dividing the determinant sum inequality by the positive $g_rg_t$ yields
$$
 3\ \ge\ \frac{3|q_{rt}|^2+2|q_{rt}h_{rt}|}{g_rg_t}
             +\frac{h_{rr}}{g_r}+\frac{h_{tt}}{g_t}.
$$
Each of the last two terms is at least $1-e$ by $Q^2\succeq(1-e)Q$. For the pair with overlap at least $b=8/13$, we have $|q_{rt}|\ge b-e$, $|h_{rt}|\ge b-2e-e^2>0$, and $g_r,g_t\le1+e$. Thus viability requires
$$
 (1+e)^2(1+2e) \ \ge\ 3(b-e)^2+2(b-e)(b-2e-e^2).
$$
The right side exceeds the left by $49/2197$. This proves the exclusion on the entire closed ball.

## A compact chart for all complex pentagons

Order the shared rays cyclically. Each consecutive pair is orthogonal and its unique common perpendicular supplies the third ray of its basis. The census order is $0,1,3,4,2$. For their frame operator, $\operatorname{tr}S^2\ge25/3$ implies that one of the five non-neighbour pairs has squared overlap at least $1/3$. Relabel it as $(r_0,r_2)$ with intermediate neighbour $r_1$. Choose $r_0,r_1$ as the first two coordinate axes. Two independent relative phases of the three coordinates make $r_2$ and $r_4$ real and nonnegative, since each uses only the third coordinate and one other coordinate. Up to normalization they take the form
$$
 r_0=(1,0,0),\quad r_1=(0,1,0),\quad
 r_2=(2,0,3a),\quad r_4=(0,1-b,b),
 \qquad 0\le a,b\le1 .
$$
Indeed the third-to-first coordinate ratio of $r_2$ is at most $\sqrt2<3/2$. The directions $r_2,r_4$ are independent throughout this rectangle. Take $r_3=r_2\times r_4$ and $r_{5+i}=r_i\times r_{(i+1)\bmod 5}$ for $0\le i<5$. Consecutive rays are nonzero and orthogonal, so all ten polynomial representatives are nonzero even on the chart boundary. Every complex realization is unitarily equivalent to one in this chart. The certificates below still test all complex marginals and all complex positive conditional operators.

## A separator for an entire closed cell

Enumerating the $3^5$ words gives 21 distinct inclusion-minimal sets of selected rays, consisting of ten triples, ten quadruples and one quintuple. Let $H_w$ be a real symmetric matrix for each such word. For every ray $r$ selected by $w$ the verifier proves, throughout the cell, that
$$
 r^\top[(\operatorname{tr}H_w)I-H_w]r>0,\qquad
 r^\top\operatorname{adj}(H_w)r>0.
$$
Dividing by $\|r\|^2$ gives the trace and determinant of the Hermitian compression to the complex plane $r^\perp$. Hence each compression is positive definite. A decomposition of any marginal $G$ for that word must give $\operatorname{tr}(H_wG)\ge0$. The integer matrices also satisfy $\sum_w H_w\prec0$, checked by the alternating signs of its three leading principal minors. Their sum pairs strictly negatively with every trace-one positive $G$. This contradicts simultaneous decomposability for all 21 words, including at singular marginals.

Each entry of $rr^\top$ has bidegree at most $(4,4)$. The verifier evaluates these entries at a $5\times5$ rational interpolation grid, changes to the tensor degree-four Bernstein basis, and clears a single positive denominator. For each midpoint subdivision the one-dimensional child controls are positive multiples of the de Casteljau controls. Explicitly the left coefficients are $\binom{i}{k}2^{4-i}$ for $k\le i$ and the right coefficients are $\binom{4-i}{k-i}2^i$ for $k\ge i$. The omitted common divisor is 16 per axis. Contracting the integer controls against the trace and adjugate forms proves strict positivity at every point of a closed cell because Bernstein basis functions are nonnegative and sum to one.

The exact quadtree has 742 leaves at depth five and 1,128 at depth six. The verifier starts at the full square, visits all four children of every internal node, checks each leaf against an archived integer dual, and rejects missing, repeated or unreachable cells. There are 1,870 leaves and 1,471 archived dual records. Their joint bound covers every point of the square and every marginal. [Certificate archive](duals.json.gz) · [Exact chart arithmetic](chart.py)

## Replay

Run the standalone verifier with Python 3.9 or later.

    python3 -B verify.py

The replay checks the pinned census, the path inequality, the chart labels, and every integer separator throughout its assigned cells. Numerical search is optional. Its script uses NumPy, CVXPY and Clarabel and can write a fresh archive to a supplied path. [Standalone verifier](verify.py) · [Discovery script](discover.py)
