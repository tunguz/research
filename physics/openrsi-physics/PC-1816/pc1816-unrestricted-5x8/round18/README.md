# Round 18 — The ten remaining 5×8 shared-ray types

**Five of the ten types are excluded at maximal entanglement.** For type 19, the pentagon, the exclusion holds at every shared state. The other four have explicit marginal neighbourhoods about the maximally mixed state. These five types account for **3,319,215** archived projective skeletons. In each case some deterministic Alice word survives any finite collection of Bob POVMs. The unrestricted sub-45 problem remains open. [Round 17 baseline](../round17/README.md)

## Whole-type exclusions

Here $G$ is the trace-one Alice marginal. Each result holds uniformly over all complex qutrit realizations of the specified five projective Alice bases.

| Alice type | Shared states covered | Projective skeletons |
|---|---|---:|
| 4 | Frobenius distance from $G$ to $I/3$ at most 7/80 | 75,536 |
| 7 | Operator-norm distance at most 1/3000 | 999,231 |
| 8 | Frobenius distance at most 7/80 | 401,614 |
| 13, the four-ray path | Operator-norm distance at most 1/39 | 1,566,647 |
| 19, the five-ray pentagon | Every shared state | 276,187 |

For types 4 and 8, one ray covers three settings. Averaging the three-outcome exclusion inequality over the remaining two settings applies the earlier repeated-ray inequality and yields the stated radius. In type 7, retaining the contribution of a known outcome in each of two averages forces two distinct rays to coincide at maximal entanglement. [Three types and marginal bounds](transversals/PROOF.md)

For type 13, two shared rays can cover four settings. Summing over the fifth gives an upper bound on their overlap, while the geometry of the path gives an incompatible lower bound. On the pentagon the same test first excludes $I/3$. A change of coordinates then puts every complex pentagon in a two-real-parameter square. Each of 1,870 closed cells has integer Hermitian witnesses showing that 21 selected words cannot all be excluded at a common marginal. This includes complex, nondiagonal and singular marginals. [Path proof, pentagon chart and exact certificates](pentagon/PROOF.md)

The pentagon result also holds when each of the fifteen Alice projectors moves by operator-norm distance at most **1/30,000** from any exact pentagon realization. Shared occurrences may split under the perturbation. The stability verifier checks those perturbation margins on 2,023 closed cells. [Uniform all-state neighbourhood](pentagon/STABILITY.md)

## The five types still open with arbitrary Bob POVMs

| Type | Restriction at maximal entanglement or stronger |
|---|---|
| 1 | For the four Hesse bases plus **any** fifth basis sharing one of their rays, 11 Bob settings are necessary on the closed marginal Frobenius ball of radius 1/89. At $I/3$, exactly 11 cover the 27 words that repeat the shared ray, and 12 cover all 243. |
| 2 | If a ray from a third setting has absolute overlap at least 993/1000 with a repeated ray, some word survives at $I/3$, for every choice of the last two bases. |
| 3 | The squared overlap of the disjoint repeated rays must be at most 1/5 at $I/3$. Additional inequalities restrict the free basis even when the repeated rays are orthogonal. Nearly parallel repeated rays are excluded at all states. |
| 5 | Every squared central-to-free basis overlap must be at most 3/5. For every two spoke rotations with larger squared coordinate overlaps $x,y$, one must have $x+y+4xy\le3$. A symmetric example that passes the scalar four-state test is excluded at **all states**, throughout a closed projector ball of radius 1/1100. |
| 6 | The disjoint-pair and free-basis restrictions of type 3 apply. At every shared state, neighbourhoods of both orthogonal and coincident repeated rays are excluded. The orthogonal-end radius is established by compactness and has no numerical value here. |

The Hesse example explains why single-word tests alone cannot finish this census. All 243 words are individually excludable at $I/3$, including after the fifth basis is appended. The lower bound comes from 55 certificates for pairs of words that cannot share a Bob setting. [Hesse extension](hesse_extension/PROOF.md)

The approximate-repetition test applies to every type with a repeated ray. The all-state cap test applies whenever four settings meet one cap of projector radius 2/327. For repeated rays on disjoint pairs of settings this gives an explicit neighbourhood of coincidence. [Overlap tests](overlaps/PROOF.md) · [Four-ray cap and type 6 endpoints](endpoints/PROOF.md) · [Free-basis restrictions and symmetric type 5 example](transversals/PROOF.md)

## Projective Bob measurements

At $I/3$, for each of the ten types there is an open dense, full-measure set of Alice realizations on which exact word weights rule out eight projective Bob settings. For the five still open with general Bob POVMs the respective lower bounds are **21, 17, 19, 13 and 14** (types 1, 2, 3, 5 and 6). For each fixed realization of any of the ten types and each prescribed full-rank nonmaximal pure-state Schmidt spectrum, an open dense, full-measure set of orientations requires **16–21** projective Bob settings, depending on type. Explicit equations identify the exceptional orientations. Nine specified exceptional orthogonality graphs at $I/3$ have separate exact projective bounds. [Proof, exact witnesses and complete table](projective/PROOF.md)

The remaining shared-ray census at maximal entanglement has **37 of the original 68 types**: five at 5×8 and the 32 previously open at 6×7. This count uses only whole-type exclusions with arbitrary finite Bob POVMs.

## Replay

From the project directory run `bash round18/verify_all.sh`. The replay uses standard-library Python 3.9 or later, verifies the input hashes, checks all pentagon cells and replays the earlier exact four-state certificate used for the additional overlap restrictions. Each track has its own verifier and proof. [Combined replay](verify_all.sh)
