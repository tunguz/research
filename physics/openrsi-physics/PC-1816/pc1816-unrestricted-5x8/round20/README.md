# Round 20 — Generic exclusions for the last three shared-ray types at 5×8

**Eight Bob settings fail for almost every complex Alice realization of each remaining type at maximal entanglement, even with arbitrary finite Bob POVMs.** The lower bounds are 11 settings for type 1 and 10 each for types 2 and 3. Almost every means an open dense set whose complement has measure zero in the space of realizations of that type. Exceptional configurations remain open in all three types. The combined census therefore still has 35 open whole types out of 68, and the unrestricted sub-45 problem remains open. [Round 19 baseline](../round19/README.md) · [New proof and exact verifier](supports/PROOF.md)

## Sharing a Bob measurement across words

If a Bob measurement excludes several deterministic Alice words, each of its positive conditional operators must have support perpendicular to a selected ray in every one of those words. In three dimensions this restricts each rank-one term to a plane or a specific line. The conditional operators must also add to the same Alice marginal. Enumerating these possible supports bounds how much weight a single setting can cover.

| Type | Total word weight | Upper bound per setting | Lower bound on settings |
|---|---:|---:|---:|
| 1. One ray repeats | 162 | 15 | 11 |
| 2. Two repeated rays in a central basis | 504 | 54 | 10 |
| 3. Two rays repeat in disjoint pairs of bases | 114 | 12 | 10 |

For fixed Alice geometry with just the forced coplanarities, the same bounds hold for almost every orientation of **each prescribed nonscalar marginal spectrum**. Any exception must put the common marginal in one of a finite list of proper matrix subspaces specified by the word supports. At maximal entanglement, an exact rank calculation excludes $I/3$ from all the relevant spaces for generic Alice geometry. For each such geometry there is an open marginal neighbourhood with the same lower bound. Earlier generic results in this census required Bob's measurements to be projective. [Support spaces, exceptional rank conditions and word weights](supports/PROOF.md) · [Previous projective bounds](../round18/projective/PROOF.md)

## Results on specific families

Write $G$ for the trace-one Alice marginal and $\delta$ for the largest operator distance between corresponding Alice projectors after alignment. The following results include configurations with special symmetries or additional coincidences.

- **Type 1, order-three orbits.** Let the three free bases be $E,RE,R^2E$, where $R$ fixes the shared ray $r$. For a real seed and real $120^\circ$ rotation, viability requires $r^*G r<3/10$, even within projector distance $1/5000$. For a complex order-three unitary with three distinct eigenvalues and a seed unbiased to $r$, all states satisfying $3\|G-I/3\|_{\rm op}+2\delta\le1/250$ fail. Both bases through $r$ are otherwise arbitrary and may be complex. [Real orbits](single/PROOF.md) · [Complex unbiased-axis orbits](single/UNBIASED.md)
- **Type 2, two free bases.** When both free bases are unbiased to the central basis, a surviving word exists throughout $\|G-I/3\|_{\rm op}+2\delta\le1/144$. Their complex phases vary independently and the two spokes are unrestricted. For any choice of free bases, viability at $I/3$ requires their distance, measured by the best matching of the three rays, to be at least $0.19746515\ldots$. At distance at most $1/360$, every shared state fails. [Unbiased free bases](fork/PROOF.md) · [Separation of free bases](fork/NEARBY.md)
- **Type 3, two disjoint pairs.** Viability requires the squared overlap $p$ of the two repeated rays to satisfy **$p<1/8$**, improving $p<2/15$. The new bound holds throughout $\|G-I/3\|_{\rm op}+2\delta\le1/120000$. In either repeated ray's perpendicular plane let $c$ be the larger squared overlap of the two companion pairs. At $I/3$, $(5-3p)c\le4+2p$, so both pairs must have $c<34/37$, and at $p=0$ both must have $c\le4/5$. If the fifth basis is unbiased to an orthonormal frame formed by one repeated ray, the component of the other perpendicular to it, and the normal to their span, every value of $p$ is excluded throughout $\|G-I/3\|_{\rm op}+2\delta\le1/1440$. [Companion angles](disjoint/PROOF.md) · [Unbiased fifth basis](disjoint/FOURIER.md)

Two restrictions apply across incidence types. If a repeated ray has absolute overlap at least $491/500$ with an outcome of a third Alice setting, the remaining two settings cannot rescue a five-setting configuration at $I/3$. If all Alice bases, in any finite number, match one of three reference bases within projector distance $1/266$, every shared state fails. [Repeated-ray cutoff](fork/NEARBY.md) · [Three-reference-basis theorem](disjoint/PROOF.md)

## Replay

From the project directory run `bash round20/verify_all.sh`. The replay checks the pinned inputs, enumerates the support intersections, verifies the orbit and angle certificates, and replays the four-state theorem used in the overlap bounds. It requires standard-library Python 3.9 or later and a C++17 compiler. [Combined replay](verify_all.sh)
