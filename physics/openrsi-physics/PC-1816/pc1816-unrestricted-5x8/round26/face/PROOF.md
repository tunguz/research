# A near-coordinate basis with three free companion bases

Let two qutrit bases contain the ray $u$, and two others contain the perpendicular ray $v$. Write $w$ for their common perpendicular. In each basis, the companion nearer to the opposite anchor $h$ is proportional to $h+r e^{i\phi}w$, with $0\le r\le1$. A coordinate basis has $r=0$.

**Theorem.** If at least one of the four companion slopes satisfies $r\le1/1000$, every shared state admits a surviving Alice word for any finite fifth Alice POVM and any finite collection of finite Bob POVMs. The other three slopes and both relative azimuths are free. This includes the entire face $r=0$.

## Coordinates and the boundary

Relabel the two anchors and the settings so that the small slope is in the first basis through $u$. The other basis through $u$ has slope $a$. Order the slopes through $v$ as $b\le c$. The geometry of an exact coordinate basis is independent of its azimuth, which leaves only four parameters on this face.

Rephase $v$ relative to $w$ to make the $a$ companion real. Independently rephase $u$ to center the phases of the $b,c$ companions at $-\alpha/2,+\alpha/2$, where $0\le\alpha\le\pi$ is the smaller azimuth separation. Complex conjugation of the entire strategy covers the opposite ordering of the phases. Use $t=\tan(\alpha/4)\in[0,1]$. At a slope of zero the associated phase can be chosen freely, and at slope one either nearer representative can be used. These rephasings leave the phase of the small first slope unrestricted.

If $a\le33/100$, both slopes through $u$ are at most $1/3$. If $c\le33/100$, both slopes through $v$ are at most $1/3$. In these two regions the one-plane exclusion applies. Its replay is invoked by the verifier. [One-plane proof](../../round24/one_plane/PROOF.md)

There is an incidence formulation at exact alignment. If a ray occurs in three of four projective settings and the fourth setting shares a different ray with one of those three, the shared basis is precisely the coordinate basis for these two perpendicular rays. Take the fourth setting as its partner through the second ray and the remaining two through the first ray. The face exclusion therefore applies regardless of all rotations about the shared rays.

## Separating all marginal eigenbases

For a partial word $W$ through the four bases, assume all fifth completions can be excluded. Refine the fifth measurement into weighted rank-one effects $\omega_j P_{x_j}$. For each $j$ the Alice marginal $G$ admits a decomposition into positive operators, one on each selected old perpendicular and one on $x_j^\perp$. Tensor these operators with $\omega_jP_{\bar x_j}$ on a conjugate input copy and sum over $j$. At every partial word the result sums to $I\otimes G$. Each term is separable and positive under output partial transpose $\Gamma$. The fifth term has support in the kernel of $C|i,k\rangle=\mathbf{1}_{i=k}$. This argument includes mixed states, zero Born probabilities and singular marginals. [Conditional operators and first moment](../../round25/first_moment/PROOF.md)

For each word the archive supplies a Hermitian $H_W$ and positive multipliers $J_W,K_{W,s}$ for the fifth and old slots. Exact compression checks give $H_W-J_W^\Gamma\succ0$ on $\ker C$ and $H_W-K_{W,s}^\Gamma\succ0$ on each corresponding old support. Each term therefore pairs nonnegatively with $H_W$. But $-\sum_W\operatorname{Tr}_{\rm in}H_W\succ0$, contradicting the nonnegative sum of the word pairings for any trace-one $G$. No Bob setting budget is used. [Old-slot multipliers](../../round25/angles/PROOF.md)

Use coordinate indices $0,1,2$ for $u,v,w$. The near and far old perpendiculars of a first basis of slope at most $p$ are spanned by $u$ and $w+zv$ or $v+zw$, respectively, with $|z|\le p$. The matrices check each slot over the whole square $[-p,p]+i[-p,p]$. Cut this square into quadrants and let $Q$ be the tensor of the two spanning columns with the input identity. As a function of the two real parameters it is the bilinear interpolation of its four corner matrices. The nine sums of ordered corner products $Q_{ij}^*(H_W-K^\Gamma)Q_{kl}$ grouped by $(i+k,j+l)$ are the Bernstein coefficients up to positive factors. Positive definiteness of each sum proves positivity throughout the closed square. The other three companion supports use the same exact coefficient test on slope and azimuth, with the real $a$ companion fixed at phase zero.

The archive contains 109 four-parameter certificates. The coverage check reads the actual endpoints from the verified matrices and forms their common four-dimensional subdivision. The 1,496 cells intersecting $b\le c$ outside the two analytic regions must each be contained in a checked rectangle. At intersections consisting only of $b=c$ the verifier tests that common endpoint. All checks use Gaussian integers and fraction-free positive-definiteness tests with Python's standard library. [Verifier](verify.py) · [Certificates](certificates/)
