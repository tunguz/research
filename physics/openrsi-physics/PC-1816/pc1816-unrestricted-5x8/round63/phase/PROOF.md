# Four required replies from nonunit effects

Consider four inputs on each side, all with four distinct directions after merging. Assume each of the eight measurements contains a unit-trace effect. Allow every two-qutrit state and complex measurements with positive weights. As in [Round 61](../../round61/slots/FILTER.md), if there is no deterministic response in the support, all effects have rank one. Call the unit-trace direction the axis of its input. The other three effects form a positive resolution on its perpendicular plane. We refer to these three as the plane outcomes, without assuming equal weights or angles.

**Theorem.** If the support admits no deterministic response, then in total at least four plane outcomes must force a unique reply, with at least one on each side. These replies are necessarily one-way. In particular, there can be at most two reciprocal pairs. With two reciprocal pairs, each party must have exactly two plane outcomes forcing replies.

## Simultaneous cancellations

Use the [common amplitude matrix](../../round61/joint/PROOF.md)
$$
 K_{ij}=\sqrt{t_i s_j}\,a_i^*S b_j,\qquad S^2=G>0,\qquad \operatorname{tr}G=1,
$$
with Alice conjugated once. Each weighted frame resolves the identity. The axis has all three other effects perpendicular to it by positivity. No second effect has unit trace, as that would leave only one line for the final two distinct directions. For the three plane directions of an Alice input $X$, form the matrix with columns $\sqrt{t_i}a_i$. Its column Gram matrix is the rank-two projection $I-dd^*$ because its frame operator is the projection onto the plane. Rephase the directions once so that $d_i=\sqrt{1-t_i}>0$. Do this also for Bob, with null vector $e_j=\sqrt{1-s_j}>0$ for each opposite input $Y$.

Write $X^\circ,Y^\circ$ for the plane outcomes. For all sixteen blocks the same null vectors work simultaneously in the complex equations
$$
 \sum_{i\in X^\circ} d_i K_{ij}=0\quad\text{for every }j,\qquad
 \sum_{j\in Y^\circ} e_j K_{ij}=0\quad\text{for every }i .
$$
In particular one zero among the three terms fixes the ratio of the other two nonzero amplitudes to a negative real number, independent of the opposite measurement. Two zeros require the third. A row hitting all three plane outcomes has the axis as its unique compatible reply, since it cannot miss the entire measurement. We call this an arrow to the axis. Otherwise it hits at most one of those plane outcomes. Apply both rules to columns as well.

The [common-state matching theorem](../../round61/slots/PROOF.md) implies every arrow targets a unit effect, and an arrow target can send an arrow only back to its source. In particular a plane outcome sending an arrow has no incoming arrow and its target has no outgoing arrow. No outcome sends or receives two arrows. Also, two distinct answers on a side have at most one shared hit on the other side. Indeed their steered rays are independent by invertibility, so their common perpendicular is unique. Distinctness across inputs follows by [Round 60](../../round60/four/PROOF.md).

## Reduced table

Keep all three plane outcomes of every input. Keep an axis exactly when a plane outcome sends an arrow to it. The resulting lists are used for finding a classical response only. They need not be POVMs. The retained axes cannot send arrows by the matching theorem. Any deterministic response in the reduced table is one in the original table. Thus in a counterexample every word in the reduced table must still be blocked, on both sides.

Let $u$ list the Alice source input of each retained Bob axis, in the order of their target inputs, and $v$ the reverse. Order retained-axis inputs first on each side and use zero-based input labels. Within each source input name its sending plane outcomes in order of target input, followed by its unused plane outcomes. An input can supply at most three sources. The following are all profiles to test, up to relabeling and party exchange.

| Numbers of arrows from plane outcomes | Representatives | Reason |
|---|---:|---|
| $0$ through $4$ on Alice, $0$ on Bob | 11 | Partitions into parts at most three, including the empty partition. |
| $1$ on each side | 3 | Either both arrows start on the input receiving an arrow, exactly one does, or neither does. |
| $2$ on Alice, $1$ on Bob | 9 | If the Bob source is one of the two receiving inputs, name it first. The Alice sources are ordered and are $00,01,10,11,12$, with $0$ the receiving Alice input. Otherwise name the Bob source $2$ and the unordered Alice sources are $00,01,11,12$. |

The two-way case with two sources on one party includes the profile $10$ against $0$, written $01$ against $1$ in the checker by swapping the two receiving Bob inputs.

## Exact Boolean check

[verify.cpp](verify.cpp) introduces a variable per joint entry, true for a zero. A negative clause of length four forbids each rectangle of four zeros. For the prescribed arrows it sets all three plane hits and makes the axis compatible. For each remaining row it forbids hitting any two plane outcomes at one input. The transpose uses the same variables. Each word choosing one position from each input needs a blocker among the four opposite inputs. A Boolean choice of blocker implies that every retained slot there has a hit in the chosen word. This is checked in both directions. These clauses enforce necessary support consequences of the simultaneous amplitude equations. They leave the phases and magnitudes of surviving entries free.

Choose a lexicographically least row-major hit matrix under all remaining label symmetries, with zero before one. Unused plane labels within each group then have their rows or columns sorted. Groups having no incoming or outgoing plane arrow may be permuted freely. Hence their first rows are sorted for row groups, and the three-column strips flattened in row-major order are sorted for column groups. The checker only requires those necessary comparisons. The prefix variable in each comparison is forced true while all previous bits agree.

[search.hpp](search.hpp) supplies the finite Boolean search. Signed variables represent literals. The search propagates unit clauses, maintaining two watched literals for each nonunit clause. On conflict it resolves the false clause with the implications of the current decision level in reverse assignment order until just one literal from that level remains. Level-zero facts can be removed since they follow from the clauses. Assertions check the complementary pivot and falsity of the other literals in each resolution. The learned clause is therefore a consequence and is unit at the highest remaining level. A level-zero contradiction is required for every profile. A satisfying assignment or conflict cutoff fails the replay. Variable scores and restarts affect order only.

Run `sh verify.sh` in this directory with a C++17 compiler. The replay includes one satisfiable and one contradictory control. All 23 profiles are refuted. The count of reciprocal pairs follows because each consumes two of the eight possible target axes and none can overlap a target of a plane outcome. This result leaves the cases with four or more such arrows in both directions combined open.
