# Round 23 — Exceptional geometries and marginal eigenbases in type 3

**The entire equatorial subfamily of perpendicular type 3 is excluded at every shared state.** Each of the four companion bases may rotate independently in its equator. The fifth Alice measurement can be any finite POVM. For every finite collection of Bob POVMs, some deterministic Alice word survives. The conclusion persists when the first four bases move independently by matched projector operator distance at most **$1/1{,}000{,}000$**, including movements that separate repeated rays. The unrestricted perpendicular profile and the sub-45 problem remain open. [Interval proof and exact checker](arcs/PROOF.md)

The repeated rays are perpendicular unit vectors $u,v$, each occurring in two of the first four bases. Write $w$ for their common perpendicular. In a basis through $u$, the other two rays form a qubit basis in $(v,w)$. It is equatorial when both rays have squared overlap $1/2$ with both $v$ and $w$. Reversing $u$ and $v$ gives the definition for the other two bases. The equatorial theorem places no restriction on the marginal spectrum or its eigenbasis.

## All equatorial rotations

Each deterministic word chooses one ray from each Alice setting. A Bob setting that excludes that word gives a positive decomposition of the same marginal $G$ on the perpendicular planes of the selected rays. To keep all outcomes of the free fifth measurement in this test, refine it into effects $\omega_b P_{x_b}$ and form the common second moment
$$
 T=\sum_b\omega_b P_{\bar x_b}\otimes P_{\bar x_b}\otimes G .
$$
Tracing out its first factor gives $I\otimes G$. Each word on the four prescribed bases restricts how this same $T$ can decompose. The fifth term always lies in the kernel of the contraction that pairs the first and third factors. The tensor on the first two factors is symmetric, so the exact certificates require matrices of order 18.

A common diagonal rephasing leaves two independent acute angular separations $\alpha_0,\alpha_1$ between the companion Bloch axes. In coordinates $100\tan(\alpha_k/4)$, **14 integer matrix certificates** cover the entire physical square. The replay checks each matrix on the endpoints and the mixed coefficient of a quadratic polynomial on each interval. It then checks that the closed rectangles and their transposes cover **1,764 of 1,764** unit cells of the enclosing square $[0,42]^2$. This is an interval proof for the continuum. Round 22 required an unbiased fifth basis on this family. [Full angle proof](arcs/PROOF.md) · [Round 22 phase theorem](../round22/geometry/PHASES.md)

With the repeated rays held fixed, a separate bivariate interval check allows all four axial Bloch components to vary independently up to $29999/449970001$ in magnitude, throughout the entire angle square. [Latitude proof](arcs/latitude/PROOF.md)

There are two shorter or stronger checks on parts of that square. The Pauli endpoint, where both separations are $90^\circ$, admits a standalone certificate with two necessary word lists and their symmetry images, and projector radius $1/100000$. If both angle coordinates are at most 29, the guaranteed radius grows to $1/15000$. [Pauli proof](pauli/PROOF.md) · [Closed angle block](arcs/robust/PROOF.md)

## All-state exclusions away from the equator

| First four bases or fifth ray | All-state conclusion |
|---|---|
| In each companion basis the ray nearest to the opposite anchor has squared overlap at least $100/129$ with it | Every fifth basis fails, with independent companion tilts and phases. At nominal overlap at least $4/5$, the conclusion persists under first-four projector perturbations of radius $1/12000$. [Cubic proof](fifth/PROOF.md) |
| First four bases near the Round 21 Gaussian reference or the Round 22 spectrum-test reference | Any fifth basis and any marginal eigenbasis fail. The radii on the first four bases are $1/100$ and $1/500$, respectively. [Partial-word proof](sandwich/PROOF.md) |
| Near-equatorial axes with both equatorial projected separations at most $60^\circ$ | Axial Bloch components up to $1/250$ in magnitude are allowed. When both projected separations satisfy $\cos(\alpha/2)\ge9/10$, the tilt allowance increases to $1/25$. Every fifth basis fails. [Rotating-pair proof](sandwich/PROOF.md) |
| A fifth ray $x\in u^\perp$ with $357/365\le \lvert v^*x\rvert<1$ | Every state fails if both companion axes through $u$ have a nonzero normal component to the Bloch plane of $v,x$. The statement also holds with $u,v$ exchanged. An explicit robust sector allows projector perturbations of radius $1/2000$. [Plane proof with the transversality and radius conditions](support/PROOF.md) |

The reference result follows by choosing a partial word on the first four settings. For each fifth outcome, group the terms assigned to the first four slots. Averaging these positive operators with the fifth Born weights gives an operator $S$ in the old word cone with $G^2\preceq S\preceq G$. Completing the square eliminates $G$ from this necessary condition. This removes the eigenbasis restriction in the earlier free-fifth reference result. [Exact certificates](sandwich/verify.py)

## Restrictions on exceptional marginal eigenbases

- Across **all** companion orientations and fifth bases, a viable trace-one marginal must satisfy $w^*Gw\le4/(3+\sqrt{17})$. Each fifth outcome $f$ must have $f^*Gf\le51/100$. The latter bound strengthens to $1/2$ when one of its anchor-frame components vanishes or when all three have equal magnitude. The global column bound uses 4,556 rational chart cells. [Population proof](planar/PROOF.md) · [Column certificates](planar/COLUMNS.md)
- Write the axial tilt of a companion axis as $|z|$, where its nearest coordinate overlap squared is $(1+|z|)/2$. If all four tilts are at most $16/25$, every marginal diagonal in $(u,v,w)$ fails, for arbitrary fifth basis. The subdivision checks 3,227 rational boxes. [Tilt constraints](planar/PROOF.md) · [Exact subdivision](planar/tilts.py)
- If $x\in u^\perp$ and $0<|v^*x|<1$, the transverse case forces **$v^*Gx=0$**. This rules out all spectra with eigenray $v$, $w$, or $x$ and gives an explicit test for any proposed eigenbasis. Even without transversality, the compressed marginal must lie in a three-generator positive cone. In particular, $v$ or $x$ cannot be a maximal eigenray and $w$ cannot be a minimal eigenray. [Eigenbasis tests](support/PROOF.md)

A uniform single-outcome bound of $1/3$ cannot prove the remaining cases. There is a rational example at $w^*Gw=10/29>1/3$ where **all 81** four-setting prefixes completed by $w$ admit positive decompositions at the same $G$. Other fifth outcomes are essential to any conclusion about that measurement. [Example and exact replay](fifth/COLUMN.md)

## Scope and replay

General non-equatorial companion bases with a non-diagonal marginal that depends on the geometry remain unresolved outside these exclusions. This round adds no whole type to the maximal-entanglement census. It still has three unresolved $5\times8$ types and 32 unresolved $6\times7$ types. [Census scope](../round22/README.md)

From the project directory run `bash round23/verify_all.sh`. The replay uses the Python standard library. It checks the file digests, reconstructs the support restrictions, and replays the angular cover, rational inequalities, subdivisions and prior population and spectral bounds used here. [Combined replay](verify_all.sh) · [Digests](SHA256SUMS)
