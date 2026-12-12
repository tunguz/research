# PC-1816 after Round 50

**Recommendation on 12 December 2026. Pause the case split by small numbers of repeated or high-degree directions.** The results are genuine necessary conditions. There is no demonstrated way to turn them into a proof for arbitrary supports, and they miss the difficult examples the project's own searches have produced.

## What is settled

For Cabello's five fixed Alice bases the minimum is nine, even allowing any shared two-qutrit state and finite Bob POVMs. The [Round 44 equality case](../../round44/fixed/README.md) also characterizes the optimum. [Round 47](../../round47/anchors/PROOF.md) rules out keeping the prescribed zeros of any five of nine Cabello inputs at 5×8 when Alice has five rank-one triples, even with free bases.

For the **unrestricted** product the folder still supports the interval **16 to 45**. The argument excluding three or fewer inputs on one side was already in the [earlier work](../../RESULTS.md#1-facts-valid-for-every-strategy). See also [Titov's PC-1816 submission](https://github.com/OpenRSI-Foundation/physics-commons/issues/252) for the scope of the lower bound and the distinction between a checked example and a lower-bound proof. The [Cabello construction](https://arxiv.org/abs/2508.07335) supplies 45. A smaller example would improve the upper bound. Proving 45 optimal requires excluding 4×11, 5×8 and 6×7 in full, since smaller instances can be padded by repeating inputs and the parties can be exchanged. All three are open.

The [reduction to 3–9 outcomes](../../round43/README.md#model-and-scope) and the [sparse graph theorem](../../round46/README.md) apply across arbitrary finite measurements. The latter shows any sub-45 game requires repetitions or sufficiently many perpendicularities at a direction. Rounds 47–50 increased the necessary counts in some regimes. [Round 48](../../round48/README.md) had already proved a sum of at least three for maximally entangled projective triples at every target size. Rounds 49 and 50 generalize parts of that result to all states and finite measurements. There is still no small upper bound on those counts for a minimal counterexample.

## Retrospective test

Run `python3 -B benchmark.py` in this directory. The script reads the archived masks and SAT representative assignments from [Round 45](../../round45/README.md) and [Round 46](../../round46/README.md). It does not rely on a solver. As in [Round 50](../../round50/README.md), $R$ counts directions repeated across inputs on the same side and $H$ counts directions perpendicular to at least three distinct opposite directions. A direction can contribute to both.

| Cohort | Shape | Labelled masks | Minimum $R+H$ | Median $R+H$ | Minimum lower bound on distinct exceptional directions from mask alone |
|---|---|---:|---:|---:|---:|
| 45 | 4×11 | 724 | 15 | 31 | 12 |
| 45 | 5×8 | 751 | 18 | 35 | 15 |
| 45 | 6×7 | 776 | 22 | 39 | 17 |
| 46 | 4×11 | 944 | 10 | 23 | 5 |
| 46 | 5×8 | 1,099 | 7 | 27 | 6 |
| 46 | 6×7 | 1,069 | 8 | 28 | 7 |

Even a complete exclusion of $R+H\le2$ at all three shapes would directly reject **zero of these 5,363 proposals**. Among the 331 Round 46 proposals at 5×8 with $H=0$, the minimum $R$ is seven and the median is twelve. Finishing the eleven remaining Round 50 contact distributions would finish one placement at $R=2,H=0$.

**Why changing representatives cannot bridge this gap.** Consider each exact support at the recorded rank-one outcome sizes with parallel terms merged within each input. Group identical rows, and separately identical columns. Different support signatures require distinct rays. A class adjacent by zeros to at least three opposite signatures forces a high-degree direction. With at least two such signatures, every member of a class lies on the same line by the unique common perpendicular property in dimension three. In this case multiplicity at least two forces a repeat. Count the union once. An isolated edge between two classes of multiplicity at least two also forces one repeat, since otherwise two distinct rays would be perpendicular to two distinct opposite rays. These isolated edges are disjoint. This gives the last column. It concerns the given exact mask, without changing outcome sizes, grouping effects or adding zeros.

**Chain test.** Keeping only low-degree representatives, the [Round 49 witness](../../round49/chain.py) exists in all 5,363 cases. In 5,297, deleting vertices empties a whole input, which supplies a one-input witness. This is expected on proposals already screened to have no deterministic response. The test could still help during partial SAT assignments. No runtime comparison follows from this audit.

**Controls.** I also counted directions with exact inner products on the [Cabello rays](../../round43/controls/cabello_rays.json), [Hesse construction](../../round8/synth_cont/common_r8.py) and [real Peres game](../../round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json). All three cover every Alice word. Removing any one Bob input of Cabello gives $R=3,H=27$ and eight surviving Alice words. Removing any one Bob input of Hesse gives $R=9,H=21$ and six surviving words. Deleting any single input on either side of the real 7×7 game leaves at least ten high-degree directions. These smaller examples admit classical responses. The point is the incidence scale of nearby configurations.

**Limitations.** The samples are biased, already refuted, labelled, and restricted to three through five outcomes. They are neither random draws from a specified distribution nor realizations of quantum games. These counts cannot estimate the percentage of the problem solved. They test the direct reach of the count restrictions. They do not measure the usefulness of other results from the same rounds, such as Gram obstructions or the Cabello rigidity proofs. No new exclusion is claimed.

## Decision for the next round

Aim for the unrestricted 4×4 case. Exclusion would raise the global lower bound to 20. A construction would settle the minimum at 16 given the three-input bound. Even a proof for every 4×4 ternary projective strategy at arbitrary state would be a useful intermediate benchmark if its argument deals with unbounded incidence counts. It would leave larger POVMs open.

A concrete starting point is the [common-marginal matrix-product test](../../round46/local/README.md), which the project reports independently rejects 2,097 of 2,251 Round 45 supports. Extract reusable small contradictions, track their effect on new dense supports under fixed budgets, and require exact proofs for complete classes. Test that the method still permits the known positive controls. If the only output is another list of individually refuted masks, change direction. Return to the eleven patterns when there is a reason that solving them would constrain the many-direction case.
