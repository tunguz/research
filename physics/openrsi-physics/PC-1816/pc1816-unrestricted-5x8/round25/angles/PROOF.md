# Varying both azimuths at four unequal slopes

Let $u,v$ be the repeated perpendicular rays. As in the [centered chart](../first_moment/PROOF.md), order the nearer-ray amplitude slopes within each anchor plane. The four closed slope intervals in this sweep are

| Plane | Smaller slope | Larger slope |
|---|---|---|
| Through $u$ | $[39/100,41/100]$ | $[89/100,91/100]$ |
| Through $v$ | $[49/100,51/100]$ | $[74/100,76/100]$ |

**Every pair of azimuth separations in $[0,\pi]^2$ is excluded for every shared state throughout these four slope intervals.** The fifth Alice measurement may be any finite POVM and Bob may use any finite collection of finite POVMs.

The two angle coordinates are $t_u,t_v$, with $t=\tan(\alpha/4)$ and $\alpha$ the separation in $[0,\pi]$ of the oriented transverse directions of the two nearer rays in a plane. Each slope and each angle varies independently. Rephasing $u$ and $v$ relative to their common perpendicular centers each pair of phases. Fix the sign of the first plane and use a distinct certificate for each sign in the second. Simultaneous complex conjugation covers the other two sign assignments, with the same limiting formulas at $\alpha=0,\pi$.

## Using the separability of each slot

For each partial word $W$, excluding its fifth completions requires positive operators $V_k$ that sum to $I\otimes G$, where $G$ is the original trace-one qutrit marginal. Each $V_k$ is a sum of positive products across the input and output qutrits because it has the form $\sum_b \omega_bP_{\bar x_b}\otimes F_{b,k}$. Consequently its output transpose $V_k^\Gamma$ is positive semidefinite. In an old slot selecting $r$, the output of $V_k$ is supported on $r^\perp$. The fifth slot lies in the kernel of contraction. These properties hold for an arbitrary finite fifth Alice POVM and arbitrary shared states. [Derivation](../first_moment/PROOF.md)

Each four-setting word has a Hermitian form $H_W$. The fifth restriction uses a positive matrix and a kernel check as in the first-moment proof. For each selected earlier label we may also choose a positive matrix $K_{W,k}$. The verifier checks the compression of $H_W-K_{W,k}^\Gamma$ to $\mathbb C^3\otimes r^\perp$. This suffices because its pairing with $V_k$ is nonnegative and $\operatorname{tr}(K_{W,k} V_k^\Gamma)\ge0$. The sum of the input partial traces of the $H_W$ is strictly negative definite. Thus all the nonnegative slot pairings would sum to a negative number for every positive trace-one $G$.

## Continuous coverage

The basis columns for each moving perpendicular depend bilinearly on its slope and phase parameter. For every slot rectangle, the exact replay checks the nine Bernstein coefficient matrices of its compression, bisecting the closed parameter intervals if needed. A floating-point sign at the corners alone can pass even when the interior fails this test. The archive contains the rounded integer forms that passed the continuous test. The verifier divides $[0,1]^2$ into 100 closed angular cells. For each cell and each orientation it checks that one verified rectangle contains the entire cell and all four stated slope intervals. The 42 certificates archived per orientation cover both boundary axes, the fully opposed corner and every interior point. [Exact replay](verify.py) · [Certificate files](certificates/)
