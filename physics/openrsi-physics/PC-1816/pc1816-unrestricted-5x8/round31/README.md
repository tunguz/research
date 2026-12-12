# Round 31 — The repeated ray carries 6/21

**At marginal spectrum $(5,6,10)/21$, the perpendicular type 3 profile is excluded at every tilt when either repeated ray carries $6/21$.** This holds for every choice of the four complex companion bases, every finite fifth Alice POVM, and any finite number of finite Bob POVMs. It includes mixed and pure shared states with the stated marginal.

Let $v$ be the repeated eigenray, $u$ the other repeated ray and $w$ their common perpendicular. The two qubit bases in $(v,w)$ have a necessary constraint independent of tilt. In each basis, the companion nearer to $v$ has squared amplitude slope $|g_w/g_v|^2\le25/72$. With this bound, a Hermitian witness on $(u,w)$ can take a positive value on $v$ that makes the required compressions in both $(v,w)$ bases positive semidefinite. The trace inequality then excludes the remaining possibilities for the two companion axes in $(u,w)$. [Slope proof](planar/CAP.md) · [Trace proof and interval counts](padded/PROOF.md)

Write $p$ for the squared overlap of $u$ with the $10/21$ eigenray. Six closed tilt intervals cover $0\le p\le4/13$ using **7,203 closed pairs of companion-axis patches**. Two analytic choices of witness cover $4/13\le p\le1$. Run `bash round31/verify_all.sh` from the project directory to check the digests, the slope bound, the patch cover and both analytic endpoints. The new replay uses only standard-library Python. [Combined replay](verify_all.sh) · [Standalone patch verifier](padded/verify.py)

## Consequence for this spectrum

| Eigenvalue carried by the repeated ray | Exclusion |
|---|---|
| $5/21$ | Round 30 covered all tilts. [Round 30 theorem](../round30/README.md) |
| $6/21$ | Round 31 covers all tilts. [Round 31 proof](padded/PROOF.md) |
| $10/21$ | The repeated ray has the largest coordinate population. Round 27 requires such a ray to have nonzero coupling to $w$, while an eigenray has zero coupling. [Largest-population bound](../round27/planar/PROOF.md) |

Thus any surviving perpendicular type 3 configuration at this spectrum would have to have **neither repeated ray as a marginal eigenvector**. That case and the unrestricted $5\times8$ problem remain open.
