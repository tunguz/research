# Unit effects force paired input blocks

Assume four distinct rank-one directions in each of four inputs on each side, after merging and dropping zero outcomes, and **a unit-trace effect in every input**. Allow arbitrary positive weights and any two-qutrit state. In a counterexample with no deterministic response the state is pure, with invertible Schmidt matrix $S=\sqrt G$, by [Round 62](../../round62/geometry/MOMENT.md). Write the unit direction of each measurement as its axis. Its three remaining answers are called plane answers. They need not have equal weights or angles.

An arrow goes from an answer to its sole compatible answer on a particular opposite input. Count arrows **from plane answers**. A paired block consists of one input on each side, with a plane answer on each input forcing the opposite axis. These are two separate one-way arrows involving four answers. A reciprocal pair of answers would be different, as it would involve two unit effects.

**Theorem.** A counterexample must have at least two paired blocks, disjoint as input pairs. All plane arrows except possibly one belong to these blocks. Up to input permutations and player exchange, only the five profiles in the table below remain. The other 509 profiles left by [Round 63](../../round63/phase/PROOF.md) are impossible.

Index receiving inputs first on each side, starting at zero. Let $u_y$ name the Alice input supplying the plane arrow to Bob axis $y$, and $v_x$ the Bob input supplying the plane arrow to Alice axis $x$.

| $u$ | $v$ | Paired blocks $(x,y)$ | Extra plane arrow |
|---|---|---|---|
| 01 | 01 | (0,0), (1,1) | None |
| 012 | 01 | (0,0), (1,1) | Alice 2 to Bob 2 |
| 012 | 012 | (0,0), (1,1), (2,2) | None |
| 0012 | 023 | (0,0), (1,2), (2,3) | Alice 0 to Bob 1 |
| 0123 | 0123 | (0,0), (1,1), (2,2), (3,3) | None |

These are unresolved profiles. Exploratory Boolean searches reached conflict limits on them. No satisfying support or feasible quantum strategy is asserted.

## Propagating the ratios

Use [one table](../../round63/joint/PROOF.md) $K_{ij}=\sqrt{t_i s_j}\,a_i^*S b_j$ and the phase convention from [Round 63](../../round63/phase/PROOF.md). On each Alice input $X$ and Bob input $Y$ the plane directions span their two-dimensional planes. Their three weighted columns have a unique unit relation with positive coordinates $d_i=\sqrt{1-t_i}$ and $e_j=\sqrt{1-s_j}$, respectively. With circles denoting plane slots,
$$
 \sum_{i\in X^\circ} d_i K_{ij}=0,\qquad
 \sum_{j\in Y^\circ} e_j K_{ij}=0 .
$$
These equations hold on all sixteen input pairs with exactly the same coefficients per input. A zero among three terms fixes the ratio of the other two to a negative real number if either is nonzero. Two zeros imply three, giving a plane or axis arrow to the opposite axis.

For instance, in a paired block order the plane slots with the sources first. The plane submatrix necessarily has the form
$$
 K_{X^\circ,Y^\circ}=
 c \begin{pmatrix}0\\d_2\\-d_1\end{pmatrix}
 \begin{pmatrix}0&e_2&-e_1\end{pmatrix},\qquad c\ne0 .
$$
Here the remaining plane labels are 1 and 2. Each submatrix has rank at least one since the projection of a two-dimensional subspace onto another in dimension three cannot vanish. Each of the four displayed nonzero entries thus has the same phase modulo sign.

Write $p_y$ for the physical Alice source of Bob axis $q_y$ and $r_x$ for the physical Bob source of Alice axis $z_x$. The arrows imply $q_y\parallel S p_y$ and $z_x\parallel S r_x$. The following constraints use the same state.

1. **Symmetric hits.** $p_y$ hits $q_h$ if and only if $p_h$ hits $q_y$, since the two zeros test conjugate entries of $p_y^*G p_h$. The transpose holds for Bob.
2. **Rank across blocks.** The plane submatrix at $(x,y)$ has rank one precisely when $p_y^*S r_x=0$. In fact its rank is that of the projection of $S(q_y^\perp)$ onto $z_x^\perp$. Rank drops when $S^{-1} z_x$ is in $q_y^\perp$, the claimed condition. All two-by-two minors then vanish. If $u_y\ne x$ and $v_x\ne y$, no plane row or column there can vanish, so a cross hit between $p_y,r_x$ forces **all nine** plane entries nonzero. This last support consequence also follows directly by the four-cycle rule.
3. **Cancellation at another input.** If an answer $i$ hits $q_y$, its row has no common nonzero entry with $p_y$ in input $y$. Thus the shared row Gram product vanishes at every other input $h$. Suppose there the two rows each hit a different plane slot, and neither sends an arrow there. They have one common nonzero plane entry. Neither can hit the axis at $h$, as a single nonzero term cannot cancel. In fact the product there must equal the negative of the plane product. We impose the necessary nonvanishing condition in both directions.

## Finite verification

By [the arrow matching theorem](../../round61/slots/PROOF.md) no source sends two arrows and no target of a plane arrow can send or receive any other arrow. There are at most four plane arrows in each direction. Their counts are both positive and sum to at least four by [Round 63](../../round63/phase/PROOF.md). [profiles.py](profiles.py) enumerates all lists of these lengths, allowing at most three occurrences of each source input. After sorting receiving inputs first, only permutations within the receiving and remaining groups need be considered, together with player exchange when the counts tie. Listing one representative per orbit gives 514.

For a profile, name the sending plane positions within each source input in target order. Usually keep only the three plane answers and axes receiving plane arrows. A response on these restricted lists is a valid response on the original table. Hence every word of the restricted lists still needs to be blocked. Every pair of answers on one party can have at most one common hit by distinctness and the invertible Schmidt map.

[verify.cpp](verify.cpp) builds the Boolean consequences in both orientations with the same variable for each zero. Its four modes allow short refutations of different profiles.

* Mode 0 uses only the reduced-list test of Round 63, specifying all plane arrows, forbidding any two other hits on a single three-slot plane, ruling out four-cycles and requiring every word to have a blocker. This suffices for 475 profiles.
* Mode 1 adds the first two simultaneous consequences above and handles 23 profiles.
* Mode 2 additionally applies the third consequence and handles 10 profiles. If a word does not contain the plane source to a proposed blocker, at least three of its four answers must hit plane slots there. This is also added for propagation.
* Mode 3 keeps all 16 answers per player for 333/333, with the same Gram and rank restrictions as mode 1. An axis may hit all three plane slots on an input receiving no plane arrow, but cannot hit the entire input. Each answer has at least two hits by [Round 61](../../round61/slots/FILTER.md).

Every mode orders interchangeable unused plane labels lexicographically. Modes 1 and 2 additionally sort untouched input groups. The least row-major zero pattern under these relabelings satisfies all comparisons by the argument in [Round 63](../../round63/phase/PROOF.md#exact-boolean-check).

[search.hpp](search.hpp) is the Round 63 resolution search with two optional changes. In modes 1 through 3 a nonasserting literal of a learned clause can be discarded if its unit reason uses only other literals of that clause and level-zero facts. Several such literals can be removed simultaneously by resolving in reverse trail order, since every reason uses earlier assignments. In mode 2, some old long learned clauses are discarded at restarts, retaining all original clauses and all reasons still in use. Neither operation adds an unproved constraint. The replay requires a level-zero contradiction on all 509 stated profiles. Cutoffs and satisfiable returns both fail the replay. These refutations use only necessary consequences and require no numerical parameter search.

Run the command below here using Python 3 with assertions enabled and a C++17 compiler. The prerequisite for reducing to these profiles is the [Round 63 replay](../../round63/verify_all.sh).

~~~sh
sh verify.sh
~~~
