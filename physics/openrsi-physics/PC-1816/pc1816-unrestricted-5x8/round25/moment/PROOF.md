# Two-copy exclusions when the nearer rays have almost opposite azimuths

At the four Round 24 slopes $(2/5,9/10,1/2,3/4)$, allow an independent change of $3/100$ in every slope. In each companion plane let $\alpha$ be the separation in $[0,\pi]$ of the oriented azimuths of the two nearer rays. **Every shared state is excluded when the two separations independently lie between $\pi-4\arctan(1/10)$ and $\pi$.** This includes the coplanar endpoint in each plane and both relative orientations. In Round 24's $t=\tan(\alpha/4)$ coordinates, the azimuth domain is exactly $[9/11,1]^2$. An arbitrary finite fifth Alice POVM and any finite collection of Bob POVMs are allowed.

Put $b=\tan((\pi-\alpha)/4)$. In each row below the two $b$ values vary independently, including the endpoints. Each listed slope interval applies independently to one of the two ordered slopes in the indicated plane. Either ordering of the planes is allowed. The last column gives an additional matched projector operator distance allowed independently on each of the first four bases.

| Slopes in the first plane | Slopes in the second plane | $b$ in each plane | Projector radius |
|---|---|---|---|
| $[.37,.43],\ [.87,.93]$ | $[.47,.53],\ [.72,.78]$ | $[0,.10]$ | $1/1300000$ |
| $[.40,.45],\ [.85,.95]$ | $[.45,.46]\cup[.52,.55],\ [.70,.80]$ | $[0,.05]$ | $1/1500000$ |
| $[.55,.60],\ [.75,.80]$ | $[.55,.60],\ [.75,.80]$ | $[0,.05]$ | $1/150000$ |
| $[.60,.65],\ [.70,.75]$ | $[.60,.65],\ [.70,.75]$ | $[0,.12]$ | $1/150000$ |
| $[.65,.68],\ [.68,.71]$ | $[.65,.68],\ [.68,.71]$ | $[0,.10]$ | $1/150000$ |

## The frame at obtuse separations

For anchor $a$, let $h$ be the other repeated ray and $w$ their common perpendicular. Write the nearer and farther companions at slope $r$ and phase $\phi$ as $h+r e^{i\phi}w$ and $rh-e^{i\phi}w$, before normalization. Write $\beta=\pi-\alpha$ and choose phase origins so that the azimuths of the two nearer companions are $-\beta/2$ and $\pi+\beta/2$, or their negatives. A diagonal unitary centers both planes independently. The sign of the $w$ coefficient reverses in the second slot.

All word forms below are real. For a fixed slot, negating its centered azimuth conjugates its compression matrix. Positivity is preserved. This gives independent choices of orientation in the two planes, and covers $\beta=0$ without taking a limiting argument.

## The matrix contradiction

Refine the fifth measurement into effects $\omega_j P_{x_j}$ and write $G$ for the trace-one marginal, potentially complex and nondiagonal. The common moment is $T=\sum_j\omega_j P_{\bar{x}_j}^{\otimes2}\otimes G=EVE^*$ with $\operatorname{Tr}_1 T=I\otimes G$. The embedding $E$ uses the six unnormalized symmetric coordinates of the first two copies. For a word $W$ on the four given bases, conditional exclusion at every fifth completion forces $V$ to be a sum of positive old-slot terms on $\mathbb C^6\otimes y^\perp$ for the selected rays $y$, plus a fifth term $V_{W,5}$ on the kernel of the contraction of the first and last qutrit. The fifth term is a sum of positive products across $\mathbb C^6\otimes\mathbb C^3$. Thus its transpose on the last factor, $V_{W,5}^\Gamma$, is positive. [Moment construction](../../round24/tilted/PROOF.md) · [Fifth-slot partial transpose](../../round24/band/PROOF.md)

Each archived word supplies Hermitian matrices $H_W,J_W$ with $J_W\succ0$. The verifier tests $H_W-J_W^\Gamma$ on the contraction kernel after subtracting any additional input-transpose correction. When a certificate contains $K_W\succ0$, this correction is $D_W=E^*((E K_W E^*)^{\Gamma_1}) E$. Its pairing with the fifth slot is nonnegative because the physical fifth term is separable across the two input qutrits and the output. The final kernel compression is strictly positive. The fifth pairing $\operatorname{tr}(H_W V_{W,5})$ is nonnegative by these two signs. On each selected old-slot plane, $H_W$ has positive compression throughout the parameter intervals. Consequently $\operatorname{tr}(H_W V)\ge0$ for every selected word. The $9\times9$ matrix $M$ in the same file satisfies
$$
 E^*(I\otimes M)E-\sum_W H_W\succ0,\qquad -\operatorname{Tr}_1 M\succ0 .
$$
Pairing the first matrix with $V$ gives a negative upper bound on the sum of the nonnegative word pairings. The second sign holds on the full three-dimensional marginal space.

For each moving companion, a spanning matrix for its perpendicular is bilinear in $r$ and in the signed phase coordinate $\pm b$, after multiplying by a common denominator. The nine Bernstein coefficient matrices of its quadratic compression can be tested by Gaussian-integer elimination. If that positivity test fails on the full rectangle, the verifier bisects an interval and checks both closed children. For perturbed bases the lower bound on the word pairing can lose at most $2\delta\lVert H_W\rVert\operatorname{tr}(V)$. The verifier subtracts this cost from the moment residual using certified row-sum bounds. All proof signs are exact. [Continuous support and perturbation bounds](../../round24/tilted/PROOF.md) · [Exact verifier](verify.py) · [Integer certificates](certificates/)
