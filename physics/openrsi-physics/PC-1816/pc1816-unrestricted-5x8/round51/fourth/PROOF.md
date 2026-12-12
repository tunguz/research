# Three projective inputs and a fourth POVM

**Claim.** Suppose Alice has four inputs, Bob at most four, and Alice's qutrit marginal is $I/3$. Work in a full rank-one refinement, merging parallel terms within each measurement. Three Alice inputs are orthonormal bases. For the fourth, suppose **the rays nonorthogonal to all nine basis rays span the qutrit**. Then the support has a perfect classical response.

The fourth POVM can have any finite number of outcomes. The three rays chosen from it may have arbitrary mutual angles. Bob can use arbitrary finite POVMs, and the two-qutrit state may be pure or mixed. The spanning condition holds for a dense open set of orientations of any fourth measurement, since a generic common unitary applied just to that measurement avoids the finite list of orthogonality equations. The claim leaves exceptional alignments and more than one nonprojective input open.

The fourth-input hypothesis can be checked before refinement. Discard every effect whose range is perpendicular to at least one basis ray. If the remaining ranges span the qutrit, then three independent allowed rays can be chosen in them. Indeed the excluded hyperplanes meet each remaining range in proper subspaces, so the allowed directions in each such range span it. Each chosen unit projector can be subtracted with a sufficiently small positive coefficient from the corresponding effect, since the effect is positive definite on its range. This gives a refinement as required, even if several chosen directions came from the same effect. Conversely a rank-one summand of a discarded effect cannot be used.

**Extension to other marginals.** At any full-rank marginal, use the [steered projectors](../geometry/PROOF.md). It suffices that the first three lists contain orthonormal bases, and the fourth contains a sublist that resolves $I$ with strictly positive weights and meets the spanning hypothesis. Indeed whitening the conditional matrices by $G^{-1/2}$ sends their sum to $I$ without changing which steered rays they annihilate. Keeping the stipulated sublists and changing the positive weights gives the same support on those sublists as the normalized case below. A response for that support works on the full lists. The fourth-list resolution condition is automatic at $G=I/3$ when keeping the entire fourth list.

## Normalization and repeated directions

Use the [rank-one support reduction](../../round45/bounds/PROOF.md#reduction-to-a-finite-cover). Alice effects are sums of rank-one terms. Bob's conditional matrices on Alice's space sum to $I/3$ at each input. Multiply them by three and refine to rank one. A refined answer pair is forbidden in the support exactly when the two directions are perpendicular. A perfect classical response in this refinement gives one for the starting strategy. We can pad the smaller input count on Bob with unused measurements to make four.

Suppose there is no classical response. No Alice direction can occur in two different inputs. To see this, choose the repeated ray $p$ on two inputs and independently sample rays $q,r$ on the remaining inputs, each with probabilities equal to their effect traces divided by three. For $P,Q,R$ their unit projectors, $\mathbb E Q=\mathbb E R=I/3$. At every choice some Bob measurement must have all its terms perpendicular to at least one of $p,q,r$. The [triple inequality](../geometry/PROOF.md#the-word-test) implies
$$
 \operatorname{tr}(PQ+QR+RP)+2|\operatorname{tr}(PQR)|\le1.
$$
The first term has mean one and $\mathbb E\operatorname{tr}(PQR)=1/9$, impossible. The same reasoning applies to Bob by interchanging the two normalized families.

Retain three independent directions from the fourth input as in the claim. In the following search a word picks one of the three retained rays at each Alice input. The original failure of a classical response means that for every word some Bob input is blocked, in the sense that every one of its slots is perpendicular to at least one chosen ray.

## Seven graphs on the nine basis rays

A pair of distinct qutrit rays has a unique common perpendicular ray. In particular the graph of orthogonality on any set of distinct rays has no four-cycle. Between two disjoint orthonormal bases there is at most one perpendicular pair. Indeed two zeros in one row or column of their unitary transition matrix force a shared ray. Two zeros in different rows and columns leave at most one common nonzero position in the two corresponding rows. Orthogonality of the rows forces a further zero, again giving a shared ray.

[verify.py](verify.py) enumerates no edge or one of nine edges across each pair of bases. It discards graphs containing a four-cycle. Up to isomorphism the data consist of the pairs of bases joined and, for each basis meeting two edges, whether the incident rays coincide. These data determine labels of incident vertices up to a permutation within each basis. Minimizing the two bitmasks over six basis permutations gives seven cases. All nine rays are nonorthogonal to all three added rays. Orthogonality between two of the added rays remains unspecified throughout.

## Necessary conditions for a blocker

Within each Bob input, preserve the sum $I$ while removing dependent rank-one projectors. If there is a real dependence among them, it has both signs by taking traces. Subtract a multiple of it from their positive coefficients until one vanishes, keeping all others nonnegative. Repeat until independent over the reals. This can only increase the blocked set. At most nine slots remain since Hermitian three-by-three matrices have real dimension nine. At most four slots can be perpendicular to any one ray by the dimension of Hermitian matrices on its orthogonal plane. At least three remain by rank.

A slot has a mask $a$ of all twelve retained Alice positions perpendicular to it. A useful input can have no empty mask. The three final positions together cannot lie in a mask, by spanning. Two different slots have masks intersecting in at most one position, within and across inputs, since the Bob rays are distinct. This permits repetitions of singleton masks. If a mask contains two known perpendiculars of one of the nine basis rays $p_i$, the slot is precisely that ray, so its mask is exactly the known neighborhood of $i$. Call such a slot an identified axis. No identification is made from the unknown edges.

For a candidate list of $d$ slots, record which slots are hit by each Alice position. Apply these tests.

* No position hits every slot, since the slot effects resolve $I$.
* If position $i$ hits all but one slot, applying the resolution of $I$ to $p_i$ shows the exceptional slot must be $p_i$ itself. For $i$ in the bases its mask is the known neighborhood. For $i$ on the fourth input it contains none of the nine basis positions.
* For two positions $i,j$ of known mutual relation, count the slots hit by neither. In the expansion of $p_i^* I p_j$ over the slots, precisely these contribute nonzero summands. Zero such slots requires orthogonality, and one requires nonorthogonality.
* If $d=3$, the resolution is an orthonormal basis. Every identified axis therefore hits both other slots.

[search.cpp](search.cpp) uses only these necessary conditions. In particular, the last three bits of a mask do not impose any condition on the internal angles of the fourth triple. The code omits pairs in the third test where neither position hits any slot, since their count is then $d\ge3$.

## Search and pruning

Every slot hits a subset of the 81 words. Intersect these subsets over a candidate blocker to obtain its blocked set. We search for up to four pairwise compatible blockers covering all words. If such a cover exists, take a cover minimizing the total number of slots in this **abstract** search. No blocker can have a proper sublist of size at least three passing all the tests. That sublist covers at least the same words and introduces no extra conflicts. This observation justifies stopping the single-blocker recursion once the current list passes, even if the current gain exceeds the ordering cap. It is valid here because the known graph stays fixed and no new orthogonalities inferred in one blocker are required in later blockers.

Order a minimum cover greedily, taking the blocker covering most of the still uncovered words. With $y$ settings left and $m$ uncovered words, the next gain lies between $\lceil m/y\rceil$ and the preceding gain. The upper bound follows because gains cannot increase as words are removed. During construction of one blocker the possible gain can only decrease, so a slot failing the lower threshold is discarded for that blocker alone.

The first blocker is reduced up to the permutations of the three bases and their answers preserving the graph, and all permutations of the final three answers. Within a blocker, masks are sorted by descending cardinality then ascending integer value. We may take the first mask of the first blocker least in its orbit among masks of that cardinality by minimizing the sorted list over its images. After finishing the first blocker, store all images of its unordered list to skip subsequent copies. Retain only mutually compatible slots after each choice.

With two settings left, any word lost during construction of the penultimate blocker must be hit by **every** slot of the last one. The search intersects a bitset of possible last slots with the masks hitting each newly lost word and with the masks compatible with the slot just selected. If there is a lost word, fewer than two different masks cannot suffice since even a singleton mask repeated throughout violates spanning. For at most twelve masks, also reject when a pair of known nonorthogonal Alice positions hits all the possible masks. Such a pair would contradict the expansion of $p_i^* I p_j$ at the last input. It suffices to choose $i$ in the first available mask and test whether a known nonorthogonal $j$ belongs to every remaining mask missing $i$. The same index may be used twice.

## Replay

Run `python3 -B verify.py` here with Python 3.9+ and a C++17 compiler supporting unsigned 128-bit integers. The driver runs the seven independent graph searches in parallel. Set `JOBS` to reduce concurrency. Each output line lists the graph index, number of available masks, group size and, for four through one remaining inputs, the numbers of searches, visited nodes and accepted blockers. Discovery of a cover raises an error.

| Graph | Labeled graphs | Masks | First blocker orbits searched | Calls with one input left |
|---:|---:|---:|---:|---:|
| 0 | 1 | 456 | 1,441 | 544 |
| 1 | 27 | 344 | 10,925 | 213 |
| 2 | 162 | 267 | 24,321 | 6 |
| 3 | 81 | 260 | 8,093 | 53 |
| 4 | 216 | 211 | 13,520 | 8 |
| 5 | 324 | 204 | 14,706 | 12 |
| 6 | 27 | 218 | 1,055 | 8 |
| Total | 838 | | 74,061 | 844 |

No branch covers all 81 words. This excludes a perfect advantage under the hypotheses above. The replay took about six minutes with seven concurrent searches on the development machine.
