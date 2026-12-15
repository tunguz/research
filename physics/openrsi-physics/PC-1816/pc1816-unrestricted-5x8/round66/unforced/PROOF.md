# One answer cannot hit two slots on each of three inputs

Here each player has four inputs. A **hit** is a zero joint probability. Drop zero effects and merge parallel nonzero effects within each input. As in [Rounds 60](../../round60/four/PROOF.md) and [61](../../round61/slots/FILTER.md), a strategy with no deterministic response in its joint support has rank-one effects, an invertible common Schmidt matrix $S$, and no repeated direction on a side. In Schmidt coordinates with Alice conjugated, the hit equation is $a^*Sb=0$. In particular a rectangle of four hits is impossible. Two distinct Alice answers determine at most one common Bob hit, and conversely.

**Theorem.** If all eight inputs have **at least four distinct directions**, an answer can hit at least two slots on at most two opposing inputs. The statement includes forced replies, which are answers having just one compatible reply at some opposite input. With exactly four directions everywhere and no forced replies, each answer therefore has at most six hits overall. Allowing forced replies raises this upper bound to seven, since an answer can force at most one reply by [Round 61](../../round61/slots/PROOF.md).

This argument is independent of the Round 66 moment results. The main computational step uses only the rectangle restriction, a spanning requirement and blocking of all words.

## Selecting the anchor and the six hits

Suppose Alice has an answer $p$ hitting two or more slots at three Bob inputs. Mark two such slots on each of those inputs. Keep four answers at every input, requiring the retained directions to span and including $p$ and the six marks. This is possible. The two marks at one input are independent and extend to a spanning triple by completeness. The same argument works starting from just $p$ or from no designated answers. Add a distinct fourth slot. No answer hits an entire retained opposing input by invertibility. Any deterministic response would also work in the full table.

Now further restrict the table by removing $p$ and using only the marked answers at their three inputs. The list lengths in this restriction are $3444$ and $2224$. It also has no deterministic response. Each of the fifteen rows has at most one hit among the six marked columns since two would give a hit rectangle with $p$.

On any such table a word is one answer from each list of one player. An opposite input blocks it if every slot there is hit by some word position. A deterministic response is absent exactly when each word has a blocker, since compatible replies at different opposite inputs can be chosen independently.

## Full support check

[anchor.cpp](anchor.cpp) uses one Boolean variable per hit. It first generates the $15\times10$ restriction and then restores $p$ and two more slots on each of the first three Bob inputs. It enforces the following.

* No rectangle of hits and no answer hitting an entire length-four list.
* All words have blockers, in both orientations of both tables. For each word a clause requires at least one blocker flag. Each flag implies one hit clause per opposing slot.
* The six prescribed hits of $p$ and the resulting one-hit limit for each other row on these six slots.

Choose the lexicographically least restricted table in row-major order over answer permutations within lists and permutations of equal-sized lists. It has sorted rows and columns within each input and sorted equal-sized input strips in their row-major order. All these permutations lift to the full table. The two restored slots in each enlarged Bob input can subsequently be sorted independently. Thus the ordering clauses preserve a representative. The formula has 3,612 variables and 32,045 clauses.

[replay.py](replay.py) asks CaDiCaL for a refutation and supplies the proof stream to a new process. This process rebuilds the original clauses, then uses the [independent Round 65 checker](../../round65/paired/rup.hpp) to validate the inferences by reverse unit propagation and require a contradiction. An empty proof and an unjustified empty clause must both be rejected. A search cutoff fails the replay.

## Shorter proof with possible ternary inputs

Suppose Alice has exactly four directions at every input, and Bob has three lists with two marked hits from $p$ on each and a fourth list containing a spanning four-element sublist. **If none of these ten Bob answers forces an Alice reply, this is impossible.** The three marked inputs may have only three directions each. Further Bob answers are unrestricted.

Use only the $15\times10$ table. Each retained Bob answer hits at most two slots per original Alice input. In particular, a marked answer hits at most one of the three remaining slots in the input containing $p$. The six steered marked directions $Sb_i$ all lie in the plane $p^\perp$. Their orthogonality graph is a matching since each direction has a unique orthogonal line in that plane and no two directions coincide.

For two marked slots $i,j$ the number of common compatible replies at any Alice input is unchanged by deleting $p$. By completeness,
$$
 (S b_i)^* S b_j
 =\sum_{a\text{ on that input}} t_a (S b_i)^*a\,a^*S b_j,
$$
with physical effect traces $t_a>0$. If the two slots together hit all answers, the left side vanishes. If all but one answer are hit, exactly one nonzero term survives and the left side is nonzero.

[verify.cpp](verify.cpp) imposes these rules using one orthogonality bit per pair of marked slots. At each Alice list, every choice of one of the two slots as a hit witness per row implies orthogonality when all witnesses hit. When one row is skipped, orthogonality and all selected hits imply a hit on the skipped row as well. The checker uses the same word, rectangle and ordering rules on the smaller table. The [Round 64 resolution search](../../round64/unit/search.hpp) refutes its 11,298 clauses with 93,398 conflicts. It does not require an external solver.

## Replay

From the project directory, run `sh round66/unforced/verify.sh` with a C++17 compiler and the [Round 65 PySAT environment](../../round65/paired/PROOF.md). Set `PYTHON` to an absolute interpreter path if that environment is not active. The small test runs first.
