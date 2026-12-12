# An unbiased shared ray for the full complex order-three orbit

Let $R$ be a qutrit unitary of order three with three distinct eigenvalues, and designate one eigenray $r$. Take any seed basis $E$ unbiased to $r$, meaning that all three squared overlaps with $r$ are $1/3$. The five Alice settings are $E,RE,R^2E$ and **any two complex bases containing $r$**. Let $\delta$ be the maximum matched projector displacement from this reference configuration. For any finite Bob POVMs and any shared state with trace-one Alice marginal $G$, a word survives whenever
$$
 3\|G-I/3\|_{\mathrm{op}}+2\delta\le 1/250 .
$$
The other two Alice bases may break the order-three symmetry. Complex perturbations may split the two occurrences of $r$. This sector includes unitaries with arbitrary complex eigenvectors on $r^\perp$. [Exact verifier](unbiased.py) · [Certificate](unbiased_cells.json)

## Full eigenmode chart

Express everything in the seed basis. Rephase its three coordinates to obtain $r=(1,1,1)/\sqrt3$, and multiply $R$ by a scalar phase so that $Rr=r$. In the real basis $u=(1,-1,0)/\sqrt2$, $v=(1,1,-2)/\sqrt6$ of $r^\perp$, take the usual Pauli matrices, extended by zero on $r$. For a unique real unit vector $(x,y,z)$,
$$
 R=\frac{3P_r-I}{2}+\frac{i\sqrt3}{2}
         (x\sigma_x+y\sigma_y+z\sigma_z).
$$
This is the spectral decomposition on the two other modes, whose eigenvalues are $(-1\pm i\sqrt3)/2$. Inversion exchanges the two nontrivial orbit settings and negates all three coordinates. Simultaneous complex conjugation on Alice's space sends $(x,y,z)$ to $(-x,y,-z)$. Swapping the first two seed coordinates negates $u$ and fixes $v$, sending $(x,y,z)$ to $(-x,-y,z)$. These operations generate all independent coordinate sign changes and preserve the claim. We therefore need only $x,y,z\ge0$.

Use the closed quarter disk $s,t\ge0$, $s^2+t^2\le1$ with
$$
 (x,y,z)=\frac{(2s,1-s^2-t^2,2t)}{1+s^2+t^2}.
$$
This includes the bounding arcs and the pole. For $U=\sqrt2\,u$, $V=\sqrt6\,v$ and $d=1+s^2+t^2$, the checker uses the real and imaginary parts of $12d R$,
$$
 \begin{aligned}
 \operatorname{Re}(12dR)&=6d(\mathbf1\mathbf1^T-I)+3(1-s^2-t^2)(UV^T-VU^T),\\
 \operatorname{Im}(12dR)&=6s(UV^T+VU^T)+2\sqrt3\,t(3UU^T-VV^T),
 \end{aligned}
$$
where $\mathbf1=(1,1,1)^T$. A further factor $1/16$ keeps the interval projections small and preserves every sign. The columns and conjugated rows respectively represent the two transformed bases.

## Exact word tests

On each certified cell a Gaussian-integer Hermitian $H$ has positive definite compression to one coordinate plane and positive adjugate expectation on $r$, on one column of $R$ and on one conjugated row. Interlacing and the perpendicular-plane determinant identity establish positive definite compressions for each. Choosing the matching coordinate outcome from $E$ and both copies of $r$ gives the full word. These comparisons use outward integer interval arithmetic on the entire closed cell. The covering tree contains 4,362 certified leaves, 421 leaves disjoint from the disk, and 123 witness matrices. [Compression argument and interval convention](PROOF.md)

Let $N$ be the largest absolute row sum of $H$ when each complex entry is bounded by the sum of the absolute values of its real and imaginary parts. Then $\|H\|_{\rm op}\le N$, $\|H\|_1\le3N$ and its spectral diameter is at most $2N$. Every archived matrix satisfies $\operatorname{tr}H/3<-N/250$. Perturbing the marginal gives
$$
 \operatorname{tr}(HG)<N(-1/250+3\|G-I/3\|_{\rm op}).
$$
Excludability of the actual word, by projecting each conditional eigenvector to its reference perpendicular plane, would give $\operatorname{tr}(HG)\ge-2N\delta$ as in the real-orbit proof. The strict trace bound contradicts this even on the stated boundary. The same proof works if any positive number of bases containing $r$ are used alongside the three orbit settings.
