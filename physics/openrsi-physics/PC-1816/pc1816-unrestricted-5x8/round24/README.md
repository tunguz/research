# Round 24 — Tilted companion bases at the perpendicular type-3 profile

**The second-moment test now excludes all four independently tilted companion bases whenever every axial Bloch component has magnitude at most $19/181$ (about $0.105$), at every azimuth.** Another exact cover reaches the entire tilt range when the two nearer-ray azimuths in each plane are within $4\arctan(1/10)$ of one another. Both results include every complex marginal, every finite fifth Alice POVM and any finite collection of Bob POVMs. The unrestricted perpendicular profile remains open. [Uniform band](band/PROOF.md) · [Full tilt range in an angular sector](tilted/PROOF.md)

Let $u,v$ be the repeated perpendicular rays and let $w$ span their common perpendicular. A setting through $u$ contains a qubit pair in $(v,w)$. The nearer ray to $v$ can be written, before normalization, as $v+r e^{i\phi}w$ with $0\le r\le1$. Its squared overlap with $v$ is $1/(1+r^2)$, and the magnitude of its axial Bloch component is $(1-r^2)/(1+r^2)$. Exchange $u$ and $v$ in the other plane. Each of the four slopes may differ. At a tie either outcome can be chosen as nearer. A coordinate pair allows any phase convention.

## What the second moment adds

Refine the fifth measurement into effects $\omega_jP_{x_j}$ and keep its outcomes together in $T=\sum_j\omega_j P_{\bar x_j}^{\otimes2}\otimes G$. Its first marginal is $I\otimes G$. An excluding strategy would have to decompose the same $T$ on the appropriate perpendiculars for every four-setting word. The part assigned to the fifth slot is a sum of positive product operators. It therefore stays positive under partial transpose on an input copy or the output. The new witnesses use these extra matrix inequalities. To cover a continuum of tilted bases, the verifier tests positive definiteness of the nine coefficient matrices for a polynomial of degree two in the slope and two in the angular coordinate. All signs are decided with integer arithmetic. [Derivation and exact replay](band/PROOF.md)

For the all-azimuth band, the two chart coordinates use the acute separation between *unoriented* transverse Bloch lines within each plane. Thirteen certificates cover all 1,764 closed unit cells in the enclosing chart. Different regions admit larger tilts. In Round 23 the uniform axial limit was $29999/449970001$, about $0.0000667$. [Previous latitude certificate](../round23/arcs/latitude/PROOF.md)

| Maximum axial magnitude independently allowed in all four bases | Angular cells certified |
|---|---:|
| $19/181$ | 1,764 of 1,764 |
| $15/113$ | 1,667 |
| $13/85$ | 1,511 |
| $7/25$ | 400 |
| $5/13$ | 25 |

The large-tilt theorem uses the **oriented transverse directions of the nearer rays**. Fifteen certificates cover all 256 cells of the four-dimensional slope cube when both oriented separations are at most $4\arctan(1/10)$, about $22.84^\circ$. The result survives independent matched projector perturbations of the first four bases by $1/8000$. Separate certificates cover some opposed directions and intermediate separations. [Intervals and orientation conventions](tilted/PROOF.md)

## Two ways to leave angles unrestricted

- If $p$ and $q$ are the maximum nearer-ray slopes in the two planes, **$p^2+q^2\le4/9$** excludes every state, with unrestricted azimuths. The disk survives matched projector perturbations of radius $1/12000$ on the four prescribed bases. [Disk proof](tilted/PROOF.md)
- If **both** companion bases in just **one** plane have slope at most $1/3$, equivalently squared overlap at least $9/10$ with the opposite anchor, the other plane's two bases and the fifth measurement are completely free. A direction chosen on the other plane's Bloch sphere yields three word obstructions. Their quadratic and cubic inequalities retain a lower bound on the off-diagonal marginal entry. The checker eliminates the remaining populations in 1,455 closed rational boxes. [One-plane proof and verifier](one_plane/PROOF.md)

Two additional analytic exclusions treat different geometry. For the acute separations $\Delta_u,\Delta_v$ between the **full** qubit Bloch axes, $\tan(\Delta_u/4)+\tan(\Delta_v/4)\le1/8$ suffices at any latitude. If one companion basis in **each** plane has slope at most $1/250$, the two remaining companion bases are completely free. [Matched-pair and four-setting arguments](structure/PROOF.md)

## Marginal coherences and a mixed-tilt test

A necessary condition independent of the four tilts is $g_i\le c$ and $|G_{ij}|+(g_i+g_j)/2\le c$ for each distinct pair in the anchor frame, with $c=4/(3+\sqrt{17})$. Applying the old population obstruction to balanced superpositions and optimizing their phase gives the latter inequality. Some angular witnesses use the resulting diagonal cap after averaging over transformed strategies. The disk and large-tilt sector also have certificates that test a full $3\times3$ marginal inequality directly. [Coherence bounds](band/PROOF.md) · [Full matrix test](tilted/PROOF.md)

A separate certificate treats a mixed interior geometry. The two slope pairs are $(2/5,9/10)$ and $(1/2,3/4)$ at the center, with ordered phase parameters $\tan(\alpha/4)=3/5$ and $1/2$. The partial-word test retains the full complex marginal and gives an independent half-width of $1/1000$ in each of these six coordinates. Separate certificates cover both relative phase orientations. [Signed chart, bounds and verifier](interior/PROOF.md)

## Scope and replay

The exclusions overlap. The 1,764 and 256 cell counts refer to two different charts and describe the domains specified above. General intermediate tilts and azimuths outside these regions can still require a geometry-dependent non-diagonal marginal. The full type-3 profile and the unrestricted $5\times8$ problem remain open. No sub-45 game was found.

From the project directory run `bash round24/verify_all.sh`. The replay verifies the archived digests, the two partial-transpose constructions, the continuous covers, the analytic reductions and the interior certificate with the Python standard library. [Combined replay](verify_all.sh) · [File digests](SHA256SUMS)
