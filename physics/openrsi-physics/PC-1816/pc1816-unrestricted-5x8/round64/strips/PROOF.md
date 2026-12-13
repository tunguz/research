# A common real structure cannot cover a strip of two blocks

At 4×4 assume four distinct nonzero answer directions per input, no forced replies, and no deterministic response. In the [joint amplitude representation](../../round63/joint/PROOF.md), use the same Schmidt coordinates on both sides with Alice conjugated and $S=\sqrt G$ invertible. A hit is a zero amplitude. At most two hits occur per row or column of any block. By [Round 60](../../round60/four/PROOF.md) and the rank reduction, any two answers on a side share at most one opposite hit across all inputs, since two directions have a unique common perpendicular.

**Theorem.** There is no conjugation commuting with $G$ that fixes the rays of one input on one side and two inputs on the other. It follows that

* In any simultaneous choice of answer phases, **at least 12 of the 16 blocks** contain a nonreal ratio of nonzero entries. Indeed the [common phase argument](../../round63/real/PROOF.md#how-simultaneous-gram-equality-enters) makes the blocks with a single phase modulo sign a matching between inputs. If every trace is strictly below one, they still form a matching when rephasing each block separately.
* **Any input against two opposing inputs has at most 12 hits.** At 13 the double-hit ratios and shared imaginary Gram equations would force all three inputs real in the same coordinates as $G$ by the [dense classification](../../round63/local/PROOF.md#the-13-hit-count). At higher counts the same classification already rules out the support.
* Without forced replies at least seven blocks contain a double hit by the [two-sided count](../../round63/moment/PROOF.md). At least three of them therefore contain nonreal ratios for any simultaneous choice of phases.

## Fixed real and nonreal rays

Assume such a conjugation exists and choose coordinates in which it acts by entrywise conjugation. Call a ray real if it has a real representative. The matrix $S$ is real. Let $X$ be the real Alice input and $Y,Z$ the two real Bob inputs. No other input is entirely real by the [Round 63 real family bound](../../round63/real/PROOF.md). Each remaining input has two, three or four nonreal rays. A single one could not cancel its imaginary projector part in the positive resolution of identity.

Any nonreal answer hits at most one real answer on the entire opposite side. Indeed two such hits fix a real normal and $S^{-1}$ preserves reality. Two further restrictions follow from the same cancellations.

* With exactly two nonreal rays, their real and imaginary parts span the same real plane. To see this, each imaginary projector part is a nonzero skew matrix with range the real span of the real and imaginary parts of its vector. The two matrices cancel with positive coefficients. The nonreal rays are distinct and hence span the complexification of this plane. Both rays hit exactly the same real opposite answers, and no nonreal opposite answer hits both.
* With exactly three nonreal rays, no two of them can hit the same real opposite answer. Otherwise their imaginary projector parts are supported in the real plane normal to the steered real answer. So is the third, by summing the weighted skew matrices. This gives a forbidden triple hit.

Call a choice of one nonreal answer at each of the remaining three Alice and two Bob inputs compatible if its six cross amplitudes are nonzero.

## When a compatible nonreal choice exists

The two selected Bob answers together remove at most two slots from $X$. The three selected Alice answers remove at most three from $Y,Z$ together. If every remaining Bob list has at least two slots, one has at least three. No Alice answer can block that larger list. At most one Alice answer can block the other since any two common hits are forbidden. This gives a deterministic response. Hence one Bob list, say $Y$, has just one survivor. That survivor can hit at most two Alice slots, and must hit all remaining slots at $X$ since $Z$ is intact. Consequently

1. The selected Alice answers hit three different slots of $Y$.
2. The selected Bob answers hit two different slots of $X$.
3. The remaining slot of $Y$ hits the two other slots of $X$.

Changing just one selected answer while retaining compatibility must preserve its hit on the real inputs. For a Bob change, the sole surviving $Y$ slot still hits the same two slots at $X$. For an Alice change, the two survivors at $X$ still have at most one common hit anywhere. Thus the same $Y$ slot must survive.

Mark a subset of nonreal answers at each of the five inputs, including its selected answer.

* Type 2 applies if another nonreal answer hits the same real slot as the selected answer. Mark those two. Their hit sets on the wholly real inputs agree. No opposite answer hits both, since those two already have a common hit.
* Otherwise mark the selected answer and two more nonreal answers with pairwise disjoint hit sets on the wholly real inputs. Such a type 3 marking is possible. With exactly two nonreal answers, type 2 would apply. With three, use the second skew restriction above. With four, among the three other answers two have disjoint hit sets on these inputs since each set has size at most one and no three answers have a common hit.

The two other marks of a type 3 input must each hit one of the selected opposite nonreal answers, by the substitution argument. The verifier also checks necessary consequences for all marked words. A triple of Alice marks either blocks one opposite list of marks, or can be completed by Bob marks and must satisfy condition 1. The analogous pair test on Bob uses condition 2.

Ordering the types independently gives $4\cdot3=12$ profiles. Label the selected answer first in each mixed input, the other marks immediately after it. Label the three hit slots of $Y$ by the order of the three Alice inputs, starting at slot 1 with the survivor at 0. Label the two hit slots of $X$ by the order of Bob's two inputs, starting at 0. These are just label choices. The unused slots of $X$, all slots of $Z$, and the unselected slots within each mark class may be sorted under the lexicographically least row-major table.

## When there is no compatible nonreal choice

Mark all nonreal answers, so that each group has size 2, 3 or 4. Apply the two skew restrictions above using every unmarked answer as real. Require that all words on the marked subtable are blocked, in both directions. The counts of nonreal answers up to permutations give $10\cdot6=60$ profiles. Within each input sort the marked and unmarked slots separately. Equal-sized input lists with the same mark count can be ordered by their strips in row-major order. For improved search speed on some profiles with three marked answers at both Bob inputs, first place all marked slots before all unmarked slots on each side, preserving input order within each part. The strip comparison for two groups uses their marked slots before their unmarked slots in each affected row. All these restrictions hold simultaneously on the least table in a relabeling orbit.

## Replay

The [formula generator](profiles.py) introduces a bit per hit, uses the same table in both orientations, forbids four-hit rectangles and triple hits, and requires a flagged blocking input for every full word in both directions. Each flagged input must have a hit on every slot. It adds the stated case restrictions. All relaxations retain the exact support of any hypothetical counterexample. The [verifier](verify.cpp) invokes the [integer Boolean search](../unit/search.hpp) on each formula with checked resolution steps. A timeout, conflict cutoff or satisfying assignment fails the replay. All 72 formulas must be refuted. Run

```sh
sh round64/strips/verify.sh
```
