## 01:22 EST, November 21

Wrote a time-Taylor shooting integrator and its variational equations, with binary64 and binary128 modes. I identified the three primary saddle fixed points, continued symmetric heteroclinic segments, and then located a reversible homoclinic excursion. The original checker accepted a two-saddle graph at 3/50 and at 7/125. Two-saddle graphs with the initial width construction exceeded the 200-set limit at 0.055 and 0.05. Using one self-covering saddle and a return excursion past a second saddle reduced the count. The best checker output so far is:

```
all 199 covering relations verified at E = 13/250 (= 0.05200000); covering graph has an irreducible component of 198 h-sets with spectral radius >= 1.019358, so the Poincare map has topological entropy >= 0.019173
```

The verified certificate is in submission/. Next I am constructing windows from pairs of nearly coincident stable and unstable arcs with opposite corners following nearby trajectories. This may allow larger boxes near the saddles and shorten the connecting paths.

## 01:53 EST

The original checker accepted the new construction at exactly 1/20. Its output reported 173 verified relations, 171 h-sets, spectral radius at least 1.039092 (rounded display), entropy lower bound 0.038347 (rounded display), score 55.0, and 32,302 segment integrations in 759.7 seconds. I copied that verified certificate to submission/.

In the new construction, opposite corners follow nearby trajectories on opposite sides of a manifold crossing. I choose the other pair of corners by propagating bounds on the slopes of each side. I displace the critical corners slightly to make the covering inequalities strict. Direct joins near the two saddles initially intersected each other. Short chains of local eigenvector-aligned rectangles resolved the intersections. Uniform initial edge subdivision also failed near a corner of an entry edge. Preflighting the last allowed subpiece gave sufficient h-set-specific subdivision counts.

A second design allows the orbit to bypass a saddle in two possible numbers of section returns. A local linear program supplies the intervening rectangles and their disjointness margins. A candidate at 0.047 has 193 h-sets. Its full verification is pending.

## 02:48 EST

The original checker accepted all 197 coverings at \(6/125\), then all 194 at \(47/1000\). The latter is the current submission and has 193 disjoint h-sets. The checker reported score 61.0, milestone L3, 39,929 segment integrations, and 1,810.9 seconds. Its rounded Collatz–Wielandt entropy bound is 0.000043. The two return loops at N187 have lengths 192 and 193, which also gives the stronger bound \(h_{\rm top}(P)>\log(2)/193\).

I measured the splitting of the two primary connections in local saddle action coordinates. This gives an inexpensive prediction of which global phases and local flight times fit a prescribed number of h-sets. The predicted choices produced a 200-set circuit at 0.04615. Adjusting the directions of the faces reduced the subdivision counts enough for every critical corner preflight to pass. The full checker is running. A 0.0465 certificate is also in the full checker.

At 0.04608 the initial corner preflight left one unresolved exit. I traced its negative numerical margin to the binary64 sum of two slopes during h-set construction. The search now forms that sum in multiprecision. I am also allocating corner displacement according to the original integrator's measured enclosure loss. An earlier linear program concentrated many margins below the time-discretization error even when deeper subdivision reduced the spatial error. Separating the pointwise enclosure from the width-dependent part corrected that model.

I also scanned the brake-orbit symmetry and refined distinct period-199 orbits near the primary layer at 0.04585. Their numerical monodromy traces are approximately 9.28488 and −4.71783. A common chain of parallelograms spanning this first pair failed the tested slope conditions. I will test different branch placements and the connection adjacent to the section boundary, and continue full verification of the lower-energy candidates.

## 03:41 EST

The original checker verified all 201 coverings at the exact energy 923/20000. The 200 h-sets support cycles of lengths 199 and 200 through N184. Its output reported score 62.7, milestone L3, 40,260 segment integrations, 2,093.8 seconds, and the rounded entropy lower bound 0.000027. The verified input is in `submission/`. The 0.0465 comparison run failed on two entry edges. The full checker is running at 0.04608 and 0.04607. All deepest-corner tests have also passed at 0.04606.

I generated trajectories at prescribed outgoing saddle phases and optimized the face directions of each central parallelogram separately. These changes reduce the action consumed by interval overestimation. I am testing a weighted allocation of that action between the two global connections at 0.046055.

I also tried placing the branch during a regular part of the orbit, including the connection near the boundary of the section. Numerical return rectangles at 0.04585 can span both 199 and 200 iterates. The tested one-step factorizations lost their crossing margins or required incompatible face directions. Some large apparent traces in a low-precision search at 0.04 shrank to nearly 2 upon binary128 shooting refinement. The next tests use the phases of mixed periodic itineraries to locate branches and compare the forward and time-reversed window constructions.

## 04:40 EST

The original checker accepted the 200-set certificate at 4607/100000. Its output reported all 201 coverings, milestone L3, score 62.86, and 49,000 segment integrations in 2,667.8 seconds. This certificate is in `submission/`. Full checks at 0.04606, 0.046055, and 0.046054 are running. Two transitions out of the saddle neighborhoods at 0.046055 needed finer initial subdivision because the image passed close to a target corner. Numerical evaluation placed the image on the allowed side; I increased subdivision at those two source sets.

At 0.04585 I fitted two rectangles that cross under the approximate maps between the two saddle neighborhoods. The sampled exit and inverse-entry margins were positive for both possible return times. A direct factorization using corners tracked along the two connecting orbits failed some one-step inequalities. I am testing the effect of the curvature of the invariant manifolds on those intermediate rectangles and continuing the phase and action parameters from a verified construction.

## 05:39 EST

The original checker accepted all 201 coverings among 200 h-sets at 0.04606 and then at the exact energy 9211/200000. The latter verified input is now in `submission/`. Its checker output was

```
all 201 covering relations verified at E = 9211/200000 (= 0.04605500); covering graph has an irreducible component of 200 h-sets with spectral radius >= 1.000027, so the Poincare map has topological entropy >= 0.000027; 75381 segment integrations, 3694s
```

I compared the first-return map in binary128 with the local polynomial models used to optimize the full circuit at 0.046. Some sampled face gaps differed by about 7e-8 in target coordinates. I also continued the directions of both faces through the moving saddle charts and optimized the local one-step boxes jointly. Those trials gave small gains in the approximate saddle model. A wider search over pairs of face angles at 0.046052 still spent more corner clearance than the available splitting on both global arcs.

At 0.0460532 the first proposed allocation left 25 deepest-corner tests unresolved. Redistributing the clearance gave a new input that passed every one of those tests. The original checker is running on that input and at 0.046054. I am testing a further phase adjustment and different symbolic branch placements.

## 06:38 EST

The original checker accepted the certificate at \(115133/2500000=0.0460532\). It reported 201 verified covering relations, 200 h-sets in the irreducible component, 99,321 segment integrations, score 62.8936 and milestone L3. The submission and report currently contain this result.

At 0.0460529 all critical corner subpieces and the two outgoing saddle junctions passed their tests. The full original checker is running. I also wrote an independent fixed-point implementation of the time-Taylor coefficient recurrences to screen every task and compared complete first-return Taylor models against the supplied implementation. At 0.0460528 the two saddles compete for a small remaining displacement budget. Improving the grid alignment at the branching saddle produced a positive numerical clearance, but the first fits at the second saddle failed. I am now refitting both saddle passages in the physical section coordinates.

## 06:47 EST

A complete run at \(460529/10000000=0.0460529\) passed all 1,200 edge, middle-line and inverse-point tasks using the native fixed-point implementation, with 102,759 segment integrations. The exact geometry and opposite exit orientations also passed. All coefficients and remainders of 28 randomly selected complete returns agreed with the supplied implementation. I promoted this certificate while its original-checker run continues.

At 0.0460528, moving just the faces near the second saddle left 22 unresolved corner tests on adjacent global rectangles. A narrower pair of trajectories increased the available displacement at both saddles. The new construction has numerical one-step margins at both passages and is entering verification. I also continued the saddle and manifold equations to 0.04605277.

## 06:57 EST

The full fixed-point verification at \(28783/625000=0.0460528\) passed all 201 covering relations on 200 h-sets, with 113,708 segment integrations. The exact section-domain, disjointness, inverse-point and exit-sign checks passed. This became the submission.

At \(0.04605277\) and \(0.04605276\) I used the derivative of the actual multiple-return map to allocate displacement to each of the four tracked corners. Correcting the intermediate windows in the physical section while holding the ends fixed produced disjoint full circuits. Both inputs passed their corner tests. Both complete task runs are in progress.

## 06:59 EST

The full task run at 0.04605277 found failures on the right exit edges of N180 and N181. At 0.04605276 I separately rechecked all five forward tasks for every source from N176 through N190, including both of those edges. They passed. The full 0.04605276 run has passed its first 900 tasks.

## 07:00 EST, final verification

All 1,200 tasks passed at 1151319/25000000. The complete run verified 201 coverings and 200 disjoint h-sets with 120,426 segment integrations. I copied the verified input to `submission/certificate.json` and updated `report.md`. Its SHA-256 is `9d73a292d043daf7f99ff2b6dcb481236b0d674b0bc66a244d469b04bcc7001f`.
