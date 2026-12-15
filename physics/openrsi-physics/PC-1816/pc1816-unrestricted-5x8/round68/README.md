# Round 68 · Progress report through 14 December 2026

**The unrestricted minimum is still between 25 and 45.** No smaller game was found. Neither unrestricted 5×8 nor unrestricted 6×7 has been excluded. The major change in the lower bound came in [Round 66](../round66/README.md), which proved that four inputs require at least twelve on the other side. That removed every four-input candidate below 45.

Since then we have learned more about what a counterexample would have to look like. The strongest new conclusions concern arbitrary shared states and finite measurements. The two most extensive searches in this round address narrower classes. The size of those searches gives no estimate of how much of the unrestricted problem remains.

## What changed in Rounds 67 and 68

| Necessary condition | 5×8 | 6×7 |
|---|---:|---:|
| Reduced-state purity | $<0.4551$ | $<0.4731$ |
| Least eigenvalue of the marginal | $>0.0484$ | $>0.0280$ |
| Minimum distinct rays on the two sides, in input-count order | 10 and 9 | 9 and 9 |
| Minimum distinct rays if each side spans all Hermitian matrices | 13 and 12 | 12 and 12 |
| Minimum distinct rays on a side of projector span dimension five, if present | 12 or 10, respectively | 10 on either side |
| Maximum total rank-one slots in a reduced representative | 37 and 64 | 46 and 55 |

The [purity and spectral bounds](../round67/state/PROOF.md) apply to the reduced state of a pure strategy. In an obstruction any vector in the shared state's support must have full Schmidt rank, which also forces the state to be pure. The [slot bounds](../round67/covers/PROOF.md) allow changing the weights and shared state. The lower bounds on distinct directions apply to each rank-one refinement, with proportional directions counted once across all inputs on that side.

### Results that apply beyond special coordinates

* [Five independent input distributions](covers/PROOF.md). A ray is a one-dimensional direction. List the probabilities of all distinct rays for each input, putting zero wherever a ray is absent. The five resulting vectors must be affinely independent. A dependence would allow choices from two inputs to be repeated on others, reducing the test to a family of triples whose average violates the three-ray inequality. If the projectors span $r$ real dimensions this forces at least $r+4$ distinct rays on the five-input side. The separate conic argument supplies the stronger row at $r=5$.
* [Repeated rays and two free inputs](pin/PROOF.md). A physical ray present on all but two inputs must have marginal population at most $1/5$. This includes three appearances on the five-input side and four on the six-input side. Equality forces the spectrum $(1,2,2)/5$, with the repeated ray on the least eigenvalue. The constant is attained for the restricted test in which the repeated answers are fixed. At five projective inputs the full game requires strict inequality. The latter step uses [Jiang and Polyanskii’s zone theorem](https://arxiv.org/pdf/1703.10550#page=2).
* The same proof constrains a choice of answers on all but two inputs even if they differ. The ranges of the opposite effects they forbid must span at least a plane. If the least marginal eigenvalue exceeds $1/5$, they must span all three dimensions.

### What the restricted results cover

* [Real conics](covers/PROOF.md#arcs-on-a-real-conic). At projector span dimension five the rays must lie on a real conic by [Round 67](../round67/conic/PROOF.md). A cyclic ordering with four consecutive arcs each meeting every input is impossible by a spherical length argument. Exact enumeration gives the conic counts in the table. A twelve-ray pattern passes the combinatorial tests and defeats this argument at five inputs. It has no known physical realization.
* [Circular conics](circle/PROOF.md). At five or six inputs, two angular tests together exclude arbitrary finite POVMs on the circle for the whole axial line of real marginal parts and a small neighborhood. [Rotating and averaging](circle/ORBITS.md) removes the state restriction for supports invariant as a family under a third-turn rotation, including every projective basis family on this circle. For general circular POVMs the same proof excludes all other marginal entries when the axis population is at most 0.0466 or at least 0.1628 for five inputs, and at most 0.0329 or at least 0.2025 for six inputs. The opposite party may have any finite number of inputs.
* [Projective 5×8 at maximal entanglement](projective/PROOF.md). At least three Bob bases must each contain an Alice ray. At least two Bob bases must each contain at most one Alice ray. At most three Bob bases can be copies of entire Alice bases. The [previous restrictions](../round67/proj/PROOF.md) also require three distinct shared rays with at least two nonorthogonal pairs. The enumeration leaves other sharing patterns open.

## Assessment

The purity and repeated-ray tests and the independence proof give verifiable restrictions for the unrestricted problem. A candidate with many distinct rays and high projector span can still pass all of them. At maximal entanglement a generic set of five or six disjoint bases already avoids the repeated-ray restrictions. The conic and projective results have more limited reach. There is no reduction placing all candidates in either of those families.

The unresolved issue is how many different choices of answers **one opposing measurement can block simultaneously**. A word selects one answer at each input. If every word can be blocked separately, that alone gives no reason that eight or seven fixed measurements suffice. Even Cabello's five inputs pass such individual tests while requiring [nine opposing measurements](../README.md). A general lower bound on the number needed to cover all words, or a smaller explicit construction, would change the answer. Rounds 67 and 68 do neither.

## Verification

From the directory containing the rounds, use standard-library Python 3.9 or later with assertions enabled, and a C++17 compiler such as Clang or GCC.

~~~sh
(cd round67 && shasum -a 256 -c SHA256SUMS)
(cd round68 && shasum -a 256 -c SHA256SUMS)
sh round67/verify_all.sh
sh round68/verify_all.sh
~~~

The rational and integer checks cover the arithmetic bounds, identities and finite enumerations. The accompanying proofs contain analytic steps requiring mathematical review. The projective searches reuse the earlier diagram and cover code, with Cabello's nine bases as a positive control. They use no unfinished search results. The proofs specify exactly where the earlier rounds and the zone theorem enter.
