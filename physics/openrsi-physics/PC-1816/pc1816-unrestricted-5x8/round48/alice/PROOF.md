# Five Alice inputs with a single repeated direction of unrestricted degree

**Theorem.** Alice has five inputs and Bob at most eight. Consider the full rank-one refinement on any shared two-qutrit state, with any finite POVMs. Merge parallel summands within each input. Suppose only one Alice direction $x$ occurs at multiple inputs, there are no repetitions across Bob inputs, and every direction except $x$ has at most two distinct opposite perpendicular directions. There is a deterministic response on the quantum support. The degree and multiplicity of $x$ are arbitrary.

The [singular case and common-marginal reduction](../../round45/bounds/PROOF.md#reduction-to-a-finite-cover) allow us to use vectors with sums of rank-one matrices $I$ on Alice and $G>0$ on Bob. Every input has at least three slots. The graph on distinct directions has no four-cycle by uniqueness of a common perpendicular. A word chooses an Alice slot at every input. It **hits** the perpendicular Bob slots. Assuming no response, every word hits some whole Bob input, which we call blocking the word.

A Bob input blocking a pair $p,q$ forces $p^\dagger Gq=0$ by summing $(p^\dagger b)(b^\dagger q)$ over its outcomes. No other input can have exactly one term nonzero in that sum. In particular a Bob input with a single slot missed by $x$ has this slot parallel to $Gx$. At most one such input exists. Every input has at least one slot missed by $x$.

It suffices to test words avoiding $x$ and those choosing $x$ at **all** inputs containing it. Every intermediate word containing $x$ hits a superset of the slots hit by a word of the latter kind. If at least four inputs contain $x$, choose it on all of them and at the remaining input, if any, choose $p$ with $p^\dagger Gx\ne0$, possible by spanning. This gives a response.

Let $r$ count inputs containing $x$ that are actual triples. Call their other $2r$ slots private. Within each such input the three directions are orthogonal, since three rank-one matrices summing to $I$ give a unitary matrix of columns.

## Zero or one actual triple

Delete $x$ at all inputs containing it. If $r=0$ the [chain bound](../../round46/sparse/PROOF.md#chain-argument) forces a witness with three ten-cycles saturating all fifteen Alice positions on five whole remaining triples. Indeed for excess $e$ and $b$ exceptional cycles it requires $3+e\le b\le(15+e)/5$. Every cycle position has its full degree two. All Bob groups of the witness are wholly on the cycles since an isolated vertex precludes nonzero homology. Choose $x$ at every occurrence. On the other at most four Alice triples and the cycle Bob inputs the same bound gives a response. No cycle column can meet $x$, and every outside Bob input can avoid $x$ with no incidences to the other chosen positions.

For $r=1$ delete just the extra occurrences initially. The entire combinatorial reduction of [Round 47 for an Alice hub](../../round47/heavy/PROOF.md#two-cycles-on-whole-inputs) applies to the reduced lists. In that proof, the hub remains a positive probe of each Bob measurement, and no quantum completeness on the reduced Alice lists is used for the cycle bound or partition search. In detail, deleting the last $x$ leaves one binary group. Three exceptional cycles would saturate all fifteen remaining positions in the witness and are ruled out as above. Thus two exceptional cycles occur, on whole triples before that last deletion, including the triple of $x$ in the witness. At most one group not containing a cycle position can have more than three remaining terms. Choose any three there for generating covers. Both marked cycles persist in any covering subfamily, since removal cannot create cycles and at least two are still needed on deleting $x$.

[The replay](verify.py) regenerates the Round 47 Alice covers, with none for half-lengths 5 and 8 and 40,805 for 5 and 5. [one.py](one.py) handles the extra copies in two cases.

* If all five reduced lists are known triples, try all nonempty subsets of the four possible extra occurrences. Select $x$ simultaneously at all its inputs. Every word still missed by the recorded groups needs an ordinary incidence into a further group. The replay finds either a missed word without any such capacity, ruling the subset out, or no missed word. Keep the maximal surviving subsets. Add the corresponding copies of the $x$ row to the game. A smaller subset can use null effects for the unused copies. This gives 78 games.
* If the cycles meet four inputs including the true triple of $x$, project onto these four. Keep groups touching the cycles and mark $x$ during canonicalization. There are 180 projections. The outside directions among these four lists are $x,v$. Use [the fifth-input construction](../../round47/heavy/PROOF.md#recovering-an-arbitrary-fifth-measurement), with binary tests for pairs involving fifth outcomes and either a binary test on $x,v$ or up to two ternary tests. Each ordinary fifth outcome can be charged at most two zeros in that construction. Repeating $x$ does not change this count since it is a single direction. For each subset of extra copies among the four inputs require coverage both for their original words and for words choosing every available $x$. Enumerate inclusion-minimal eligible zero sets as before. A copy of $x$ at the fifth input has exactly the prescribed zeros of the marked row available, without a degree bound. Include that answer if these zeros suffice. Indeed, for such a copy every omitted-group obstruction can only be the pair $x,v$, which the paired branch represents. If there are no extra copies in the four inputs, the fifth must contain one. This gives 2,384 games.

## Two or three actual triples

At each remaining Alice input choose three non-$x$ directions, giving priority to those with $p^\dagger Gx\ne0$. There are at least three available since all actual triples containing $x$ were already counted. At inputs without $x$ at least one priority direction exists by spanning. If any chosen direction has $p^\dagger Gx=0$, all omitted ordinary directions in that input have the same property.

### Generating partial covers

[cover.cpp](cover.cpp) first ignores $x$. Each of the $15-r$ ordinary positions has at most two incident Bob columns. Pad it with singleton dummy columns to degree two. The components are cycles with at least three Alice vertices or paths with Bob leaves at both ends. By the chain bound applied to words avoiding $x$, at least $3-r$ cycles have half-length two modulo three. They persist under padding. Enumerate component multisets and colour the Alice positions by input, twice per private group and three times per remaining group. Rotations and reversals of cycles, path reversals, sorting equal components and renaming like-sized inputs preserve all completions. At each step the input permutations used preserve the preceding components up to those symmetries. A least representative can be chosen in this order.

Reject shared neighbours between private positions. Two distinct private directions span $x^\perp$, so a common neighbour would hit all $2r>2$ private directions. For each word avoiding $x$ form its hit set. In a smallest remaining set try every subset of size at least three as a Bob group. Delete covered sets and remove the group's columns from all others. A set of size below three fails. Following an actual cover always has an available branch, since every column of a blocking group is hit. Dummy columns are unnecessary in that branch. Entire unused groups can be left out.

A graph joining private pairs blocked by one of the groups must be a matching. Two neighbours of $p$ would span the private plane and force $p^\dagger Gp=0$. We also check the zero versus single nonzero term condition above on ordinary pairs.

Next try each possibility for the additional Alice inputs containing $x$, at most one when $r=2$ and none when $r=3$. To block a remaining word choosing $x$ simultaneously we can

* mark all still missed columns in an existing group as neighbours of $x$, or
* introduce a new group by specifying the entire nonempty set of its columns missed by $x$, chosen from the word's unused ordinary hits.

Only singleton ordinary columns can receive marks. Two marks sharing an ordinary neighbour would create a four-cycle. Choose a word with few available branches and recurse, respecting the eight-input limit. An already forced singleton residual column can never be removed. Two singleton residual groups are impossible. If one exists, another group with both residual columns incident to the same ordinary $p$ is impossible too. It would force $p^\dagger Gx=0$, requiring a third incidence to the singleton. These tests remain valid if additional marks are later supplied.

| $r$ | Colourings after private test | First search nodes | Covers avoiding $x$ | After matching | Partial covers including $x$ |
|---|---:|---:|---:|---:|---:|
| 2 | 175,683 | 240,971,853 | 1,408,365 | 1,118,779 | 17,523 |
| 3 | 89,546 | 842,900,801 | 27,320,975 | 6,721,994 | 57,284 |

### Recovering complete measurements

[many.py](many.py) labels each Bob column by the bit mask of the selected Alice directions hitting it. A new group from the second search has a placeholder mask $1$ for the block hit by $x$. Complete all optional marks in the first groups. In the new groups restore every column hit by $x$ and one selected ordinary position, using spare incidences. Remaining columns hit only by $x$ among selected positions can be merged, keeping two if required to retain at least three columns. A group may have none of these columns. For an extra direction $y$, hitting a merged column means annihilating every summand. This preserves blocking and costs at least one original incidence per hit. In particular, no merger affects the unique column missed by $x$ in a singleton residual group.

Try each extra ordinary direction $y$ at each eligible Alice input $j$ separately. Its $t\le2$ recorded hits can only be singleton masks, and two cannot share a neighbour. Test words on the other inputs omitting $x$, and, when $j$ has no $x$, also those selecting $x$ everywhere available. For a still unblocked word $W$ let $F$ list the spare incidences of its ordinary directions, counting each twice minus its degree in the recorded groups. An omitted input blocking $W,y$ requires

$$
|F|+2-t\ \ge\
\begin{cases}
3 & x\notin W,\\
2 & x\in W\text{ and a singleton residual group is recorded},\\
1 & \text{otherwise}.
\end{cases}
$$

When $x\notin W$ and $F$ is one incidence at $p$, both incidences of $y$ must be in the same new triple. All such forced $p$ must hit its third column. At most two can do so, and two cannot already share a recorded neighbour. If an unblocked word containing $x$ has empty $F$, an omitted input must block $x,y$ alone. In the forced-triple case this requires $x$ to hit that same third column too. Apply the same degree and common-neighbour tests.

An omitted group blocking $x,y$ implies $y^\dagger Gx=0$. This is impossible for a still-unblocked word containing $x$ when a singleton residual group is recorded, since $y$ would hit its unique residual column. Likewise, when the priority rule forces $y^\dagger Gx=0$ via a recorded blocking pair at $j$, require this particular hit whenever that singleton exists.

Two finite facts checked in every surviving completion finish the reduction.

1. At most one input permits any additional ordinary direction.
2. For each permitted hit list, all words avoiding $x$ are already blocked. If a word containing $x$ remains, either an empty $F$ or the priority rule forces $y^\dagger Gx=0$.

Thus one auxiliary binary Bob measurement suffices. In whitened coordinates the probes are $G^{1/2}p$. The complement of the projector onto $G^{1/2}x$ vanishes on $x$ and that projector vanishes on all the required $y$. Create one answer for each surviving list and sum actual extra effects into corresponding answers, allowing zero effects. The two facts guarantee simultaneous coverage. With no possible enlargement, the partial cover itself suffices for a loss test. The placeholder can be filled with the sum of all $x$-hit effects, possibly zero. Within either party's input, a less constrained answer can absorb any answer with a superset of its prescribed zeros.

| $r$ | Additional inputs with $x$ | Partial keys | Rejected completions | No enlargement | Possible enlargement | Games |
|---|---:|---:|---:|---:|---:|---:|
| 2 | 0 | 2,035 | 11,104 | 7,716 | 2,650 | 1,465 |
| 2 | 1 | 1,131 | 19,807 | 2,927 | 824 | 445 |
| 3 | 0 | 5,328 | 42,449 | 54,399 | 9,923 | 4,455 |

## Exact checks

For 17 games the replay combines binary Bob tests sharing one column mask $U$. In whitened coordinates the span of probes with mask indices in $U$ is orthogonal to the span for the other column, by completeness of the two effects. This holds for all summands of merged Alice effects. Use the complement of the projector onto the first span and the projector itself to replace these tests by a single one with the union of the opposite masks.

| Archive | Joint | Conditional | Conditional after combining | Minimum certified loss sum |
|---|---:|---:|---:|---:|
| [One triple](one.json.gz) | 2,326 | 136 | 0 | $341/500000$ |
| [Several triples](many.json.gz) | 1,918 | 4,430 | 17 | $35/16777216$ |

Run `python3 -B verify.py --workers 8` with Python 3.9+ and a C++17 compiler. The replay regenerates both key sets, checks exact archive equality and verifies every multiplier by [Round 44 integer elimination](../../round44/PHASES.md#stronger-certificates-using-only-the-forbidden-pairs). The positive sums refer to the auxiliary predicates. They exclude the proposed perfect realizations, without asserting a uniform loss bound for the original games.
