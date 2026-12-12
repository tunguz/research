# Round 19 — Two whole-type exclusions and the exact Hesse extension

**Types 5 and 6 at \(5\times8\) are excluded for arbitrary finite Bob POVMs at maximal entanglement.** Both results cover every complex realization of Alice's incidence type, allow mixed states with the certified marginal, and persist when shared rays split. Together they account for **1,730,804** archived projective skeletons. Three \(5\times8\) types remain open at maximal entanglement: **1, 2 and 3**. With the 32 outstanding \(6\times7\) types this leaves **35 of the original 68**. The unrestricted sub-45 problem remains open. [Round 18 baseline](../round18/README.md)

## The two new whole-type results

Let \(G\) be the trace-one Alice marginal and \(\delta\) the largest operator distance between corresponding rank-one projectors of the actual and reference Alice bases. A common unitary and relabellings can be used for alignment.

| Alice type | Certified closed region | Archived skeletons |
|---|---|---:|
| 5, a central basis with three spokes and a free basis | \(\|G-I/3\|_{\rm op}+2\delta\le 1/4608\) | 219,016 |
| 6, three shared rays forming a path between four settings, plus a free basis | \(\|G-I/3\|_{\rm op}+2\delta\le 1/6000\) | 1,511,788 |

**Type 5.** Choose the coordinate opposite the most tilted spoke. The free basis must have an outcome of squared weight at least \(1/3\) on that coordinate. After choosing this outcome, the verifier tries each of the three central outcomes. Only two spokes can still need an outcome. Two real constraints on a Hermitian matrix supply those outcomes, leaving enough freedom to cover the free ray too. The exact interval proof checks all 136 ordered cells for the free amplitudes, all remaining spoke rotations and every complex phase. [Whole-type proof and verifier](star_global/PROOF.md)

**Type 6.** Let \(p\) be the squared overlap of the two repeated rays that meet disjoint pairs of settings. At \(I/3\) the common parent ray forces \(p\ge1/6\), whereas averaging over the free basis forces \(p<2/15\). An independent inequality with explicit slack proves the full closed region in the table. Projection of each conditional operator back to its nominal ray's perpendicular plane handles independent movements of repeated occurrences. [Overlap contradiction and exact tabulation](pairs/PROOF.md)

## Results beyond the marginal neighbourhoods

For type 5, if the free basis is real in central coordinates and each spoke has purely imaginary relative phase in those coordinates, **every shared state is excluded**. All three mixing angles and the real orthogonal free basis vary independently. The argument uses an average of Hermitian word witnesses, followed by their equality conditions, and allows a complex marginal. For unrestricted phases, an analytic bound also gives the larger marginal Frobenius radius \(1/39\) for balanced spokes and \(1/300\) if all three larger squared coordinate overlaps are at most \(9/16\). [All-state sector](star/REAL_FREE.md) · [Analytic angle bound](star/PROOF.md)

For type 6, **every shared state** fails whenever the two disjoint repeated rays have absolute overlap at most \(1/70000\). This supplies an explicit projector-angle range at the orthogonal endpoint, where Round 18 gave existence of a neighbourhood by compactness. [Endpoint bound](pairs/ENDPOINT.md)

## What remains at 5×8

| Type | Result and remaining scope |
|---|---|
| 1 | For the four Hesse bases plus **any** fifth basis sharing a Hesse ray, \(I/3\) is the only viable marginal and **twelve** is the exact minimum number of Bob settings. The rest of type 1 is open. |
| 2 | The type-5 and type-6 perturbation bounds apply to type-2 configurations obtained by splitting shared rays near those families. General type 2 remains open. |
| 3 | Viability at \(I/3\) now requires \(p<2/15\), improving the previous \(p\le1/5\). Low overlap outside the certified neighbourhoods remains open. |

For the Hesse extension, 32 traceless word inequalities on a single symmetry chart force \(G=I/3\). Eleven different measurement supports are then forced by eleven repeated-ray words. At least one further word escapes those supports at every fifth-basis angle, and the twelve original Hesse settings attain the bound. Every shared state also needs at least nine settings within projector distance \(1/506\) of this family, and at least eleven within distance \(1/755\). [Exact minimum, stability proof and verifiers](hesse/PROOF.md)

The perturbation results reach the residual types because the repeated-ray incidences of types 5 and 6 form forests on the five settings. Retain selected edges and apply a separate arbitrarily small common unitary to each connected component they define. The retained equalities persist, and generic choices separate all previously shared rays across components: each accidental equality excludes a proper closed set of relative unitaries. Keeping one or two edges in type 5 gives types 1 and 2. In type 6 it also gives type 3 when the two retained edges are disjoint. All projectors can be kept inside the certified radii. [Exact incidence check](star_global/verify.py)

## Replay

From the project directory run **bash round19/verify_all.sh**. The replay checks the file hashes, both continuum exclusions, the Hesse optimum and perturbation bounds, the special state and angle ranges, and the earlier four-state certificate used by the new inequalities. It uses standard-library Python 3.9 or later and a C++17 compiler. [Combined replay](verify_all.sh)
