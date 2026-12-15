# Both parties with long answer lists

**Theorem.** At 4×4, suppose Alice has at least four distinct directions on every input and Bob has at least five on every input. Then there is a deterministic response in the joint support. The roles may be exchanged. The conclusion permits arbitrary finite measurements and shared two-qutrit states. In a counterexample, either some input is ternary or **each player has a four-direction input**.

The counts refer to distinct directions after removing zero effects and merging parallel answers within each input. In a counterexample every nonzero effect has rank one by [Round 61](../../round61/slots/FILTER.md), and no direction repeats on a side by [Round 60](../../round60/four/PROOF.md). Physical effect traces are positive and the effects sum to the identity on every input. The state is pure with invertible Schmidt map $S$ and $G=S^2$ in the [common coordinates](../../round62/geometry/MOMENT.md). Conjugate Alice once. A **hit** between unit physical answers $a,b$ means $a^*S b=0$. Distinct answers on one side cannot have two common hits, since they would give two distinct normals to a plane. An arrow $p\to q$ means $q$ is the only compatible answer on its input. Necessarily $q\parallel Sp$ and its effect has trace one.

## Every other input must block through an arrow source

Here both sides have four inputs, with no answer-count conditions. Suppose there is no deterministic response. Fix an Alice answer $p$ with $p\to q$ on Bob input $y_0$. For **each** other Bob input $y$, there is a word choosing $p$ that is blocked at $y$ and nowhere else. Blocking means that every answer there is hit by some choice in the word.

Suppose to the contrary that this fails at $y$. Choose any Bob answers $f,g$ on the two remaining inputs, and put
$$
 r= Sf/\|Sf\|,\qquad s=Sg/\|Sg\|,\qquad h=Gp/\|Gp\|.
$$
At least one of the triples $(p,r,s)$ and $(h,r,s)$ can be excluded by a measurement.

* If $p$ hits $f$ or $g$, then $p$ is perpendicular to $r$ or $s$. The projections onto $p$ and $p^\perp$ exclude that pair.
* Otherwise $p$ is compatible with $q,f,g$. If every other Alice input had an answer compatible with all three, the resulting Alice word could only be blocked at $y$, contrary to the hypothesis. Thus some Alice input excludes $(h,r,s)$ since $Sq\parallel Gp$.

These alternatives are impossible for all $f,g$ together. To see this directly from the [Round 61 midpoint proof](../../round61/slots/PROOF.md#a-lower-bound-on-coverage-in-every-direction), the two free lists $r,s$ have common mean projector $G$ under the Born probabilities. Each pair admits a measurement excluding the four vectors $p,h,r,s$, possibly depending on the pair. The quantitative argument there uses only these two free ensembles, the purity bound and a blocking measurement for every such pair. The first two fixed vectors need not themselves be answers from any ensemble. With $v$ the normalized midpoint of $p,h$, it demands a measurement whose effects annihilating $p$ or $h$ sum to a matrix $D$ satisfying
$$
 v^*Dv>K(v^*Gv).
$$
If $h=p$, the left side is zero. Otherwise put $c=p^*h>0$ and $\kappa=(1-c)/(1+c)$. The midpoint and difference expansion gives $v^*Dv\le\kappa$. Since $h\parallel Gp$, the [same purity comparison](../../round61/slots/PROOF.md#consequences-for-a-pair) gives $\kappa<K(v^*Gv)$. This contradiction proves the claim. The verifier replays the 675 interval boxes of that proof. It needs only $3\operatorname{tr}G^2-1<141/8000$ from [Round 60](../../round60/stronger/PROOF.md).

**Consequence.** Two arrows into Bob inputs with five or more directions cannot come from the same Alice input. Call such a receiving input a star. Its center is the unique unit-trace answer $q$, with all other slots in $q^\perp$. The center is unique as two unit effects would leave only one other direction. The source is unique since $S$ is invertible.

Indeed suppose $p_1,p_2$ on the same input send arrows to two distinct stars. They cannot each hit a plane slot at the other's star. Those two slots would be common hits since each source already hits all the plane slots at its own star. Exchange the labels so that $p_1$ hits no plane slot at the second star. Every word containing $p_1$ has just three other answers, all distinct from $p_2$. Each hits at most one plane slot at that star, as two would be shared with $p_2$. Therefore the word misses at least one of its four or more plane slots, whether or not $p_1$ hits the center. This contradicts the claim.

## Removing the sources

Now impose the list lengths of the theorem. By the [Round 61 count](../../round61/count/PROOF.md#a-forced-second-arrow) Bob has at least two stars. There are thus $k=2,3,4$ stars from $k$ different Alice inputs. Delete the $k$ sources. Select the following Alice sublists, in order of increasing size.

| Stars | Alice lengths | Words |
|---:|---:|---:|
| 4 | 3333 | 81 |
| 3 | 3334 | 108 |
| 2 | 3344 | 144 |

At an input without a source select four spanning answers. At each other input select three remaining answers that span if possible. If the remaining answers lie in a plane, a slot hitting all three hits every remaining answer on that input. It must have the deleted source as its unique reply by completeness. The [arrow matching theorem](../../round61/slots/PROOF.md#the-common-state-and-the-matching) forces it to be the center of that source's star. Thus a slot other than a center hits at most $m_i-1$ selected answers from each group of size $m_i$. A center can hit three in a group of three.

At a star keep the center and four arbitrary plane slots. At a nonstar use the [five-slot selection](../../round61/count/PROOF.md#consequences-for-long-inputs) with at most three hits from any Alice answer. Specifically choose five with no four in a plane unless all but one direction of the measurement are in a plane. In that case keep the exceptional direction and four plane slots. Hitting all four plane slots would force the exceptional answer, impossible at a nonstar. For the first selection, four rays with no three in a plane can be obtained by taking two rays outside a plane containing at least three rays and two inside avoiding the intersection with the span of the outside pair. If no three share a plane, any four work.

Every selected Alice word would still have to block some selected Bob list. This uses the original coverage assumption, even though the selected sublists no longer have to resolve the identity.

## Counting the words

For one Bob input let $B$ count blocked words, $d_{ij}$ count hits on slot $j$ from Alice group $i$, and
$$
 P_i=\sum_j\binom{d_{ij}}2,\qquad
 V=\sum_j\sum_{i<h}d_{ij}d_{hj}.
$$
Across all four inputs each $P_i$ sums to at most $\binom{m_i}2$ and $V$ sums to at most $\sum_{i<h}m_i m_h$. Both follow from the common-hit restriction. Each group of four can contribute a triple $d_{ij}=3$ at most once, since two triples in four positions share two positions.

[stars.cpp](stars.cpp) maximizes the score $D B-C V$ locally for each tuple of within-group charges and then combines four tables, respecting the pair and triple budgets. A zero-score option using no charges is allowed at every input. Entries with nonpositive score can be omitted. The following exact bounds all contradict coverage.

| Alice lengths | $D$ | $C$ | Maximum combined score in relaxation | Required $D\prod m_i-C\sum_{i<h}m_i m_h$ |
|---|---:|---:|---:|---:|
| 3333 | 1 | 0 | 70 | 81 |
| 3334 | 1 | 0 | 102 | 108 |
| 3344 | 5 | 2 | 558 | 574 |

**Star calculation.** A remaining answer can hit at most one plane slot because the deleted source hits all four. Give this answer the corresponding color or leave it uncolored. Mark it if it also hits the center. Only one answer of each color can be marked, by the common-hit restriction. An uncolored answer appears in no word blocking this star, since four positions must cover four colors. Its hits can all be dropped without loss of coverage and this only lowers the costs.

Form the four-by-four array $d$ of color counts by Alice group. The number of words using every color is its permanent. Subtract the permanent after erasing all marked entries to obtain $B$. The verifier tries every four-count vector with sum at most the group size and entries at most that size minus one. Sorting the first row is allowed by plane-slot permutations. It tries all marks, discarding counts above three per group. When adding the $j$th mark in a group, the center contributes $j-1$ new pairs in that group. The checker charges triples only on the plane slots here, which suffices for an upper bound.

**Ordinary calculation.** The [Round 61 generator](../../round61/count/systems.hpp) enumerates all masks of size at least two with no repeated pair of slots, grouped up to slot and group permutations by the [earlier argument](../../round61/count/PROOF.md#exhaustion). Reject masks larger than three. Try all assignments of group lengths, discarding excess sizes and degrees. Complete each group with every multiset of singleton and empty masks under the same caps. For efficiency, count all pairs from the first two groups whose union covers a specified subset, for all 32 subsets. Sum this over the third group for each possible last mask, then over the fourth group for each completion. This counts $B$ exactly. Restore all permutations of groups of equal length before combining the local tables.

The charge code for a group is $P_i+8t_i$ where $t_i$ counts charged triples. No group has more than six possible pairs. The addition checks explicitly prevent a pair count from carrying into the triple digit. This finishes the proof.

## A separate test after choosing a compatible pair

This test permits arbitrary answer counts at 4×4. Choose a compatible pair on one input per side and keep only compatible answers to it on the remaining six inputs. An answer is isolated at an opposite list if it hits that whole list. If there are no such isolations, and the six lengths are $n_i$, then in a counterexample
$$
 \sum_{i=1}^6\max(0,4-n_i)\ge3.
$$
The lower bound becomes four when every row and column of every remaining block has at most two hits. These tests apply to the lists after any further restriction that still has no isolations. In particular before further restrictions a reciprocal arrow gives no isolations. For example if $p\to q$, then every retained Alice answer $a$ satisfies $a^*G p\ne0$. At each remaining Bob input completeness expands this inner product as a sum of products over slots compatible with $p$, at least one of which must also be compatible with $a$. Reciprocity gives the other direction.

To truncate a list of length above four, keep a spanning subset for its original linear span and enlarge to size four. No isolation is introduced since hitting a spanning subset implies hitting the entire list. For positive list lengths with deficit at most two the possibilities up to exchanging sides and reordering inputs are $244/444$, $334/444$, $344/344$, $344/444$, $444/444$. [profiles.py](profiles.py) generates tests for these five cases and the separate sufficient lengths $244/555$, $333/555$. Each is impossible without isolations. For the two-hit bound, deficit three with a singleton list would mean $144/444$ up to permutations. A singleton with no isolations has no hits at all. For this case see the argument below. The other deficit-three tests are $234/444$, $244/344$, $333/444$, $334/344$. Three more sufficient profiles under the two-hit cap are $224/444$, $233/444$, $244/244$.

In the singleton case the two other choices on that side must together cover some opposite list. At a fixed opposite list of length four and with two hits per row at most, the two masks would be complementary pairs. At most three choices of complementary pair partition are possible at an input. No pair mask can occur twice by the common-hit restriction. Thus each of the three inputs blocks at most three of the sixteen words, a contradiction.

Each formula has one hit bit per entry. It forbids rectangles of hits, full rows and columns within a block, and where indicated all triple hits within a block. Every word requires a flagged blocker, which must be hit on every slot. Both orientations use the same bits. A lexicographically least row-major table has sorted rows within each row group and sorted columns within each column group. Equal-length groups can be sorted by their strips, respecting the row-major order in both orientations. [profiles.cpp](profiles.cpp) uses the [Round 64 checked resolution search](../../round64/unit/PROOF.md). All fourteen formulas must end in contradiction. A cutoff fails verification.

## Replay

Run `sh round65/general/verify.sh` from the project directory. For prerequisites run `sh round60/stronger/replay.sh` and `sh round61/count/verify.sh`. The proofs use no newly fitted numerical parameters.
