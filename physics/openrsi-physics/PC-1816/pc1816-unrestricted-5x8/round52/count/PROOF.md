# A two-sided count for four inputs against four

**Five-answer theorem.** In a 4×4 rank-one refinement, suppose each party can select five directions at each input that span the qutrit and are distinct across that party's twenty positions. There is a classical response. This holds for any shared state and any finite measurements. High degrees, planes containing four selected directions, and incidences between the two parties are allowed.

**Six-answer theorem.** Select six distinct spanning directions per input. Require distinctness across Alice inputs only. Suppose that within each selected list at most four directions lie in any complex plane through the origin. Again there is a classical response. This allows Bob to reuse directions at different inputs. Exchange the parties if convenient.

Use the [conditional rank-one formulation](../../round45/bounds/PROOF.md). Singular marginals admit a classical response. At full rank, a forbidden pair is a perpendicularity between an Alice direction and a Bob conditional direction. Selecting sublists need not preserve completeness. A positive pair in the refined support stays positive on returning to the original measurements. In particular these results do not assume that the listed rays have weights summing to the identity.

At $G=I/3$, repetitions across inputs already give a response by the [repeated-ray argument](../../round51/fourth/PROOF.md#normalization-and-repeated-directions) on the complete lists. So **some input of a 4×4 counterexample at this marginal has at most four distinct directions** in a full rank-one refinement. To see this, otherwise choose a spanning triple at each input and add two more rays, then apply the five-answer theorem. In a reduction to linearly independent ray projectors, the four-per-plane condition of the six-answer result is automatic by dimension.

## Counting in both directions

Consider just the selected support at size five. Its zero graph has no four-cycle, since two distinct rays have only one common perpendicular direction. Every row and column has at most four zeros in each 5×5 block by spanning. These are the only facts needed about the support.

Fix a Bob input $y$. Its five slots are the vertices of a set of size five. Each of the twenty Alice choices has a mask of the slots it hits by a zero. An Alice word is blocked by $y$ when the four chosen masks cover the slots. Write $B_y$ for the number of blocked words, with $5^4=625$ possible. Any two masks intersect in at most one slot, even within an Alice input. For a slot $j$ write $d_{xj}$ for its number of hits from Alice input $x$. Define
$$
 U_y=\sum_{j,x}\binom{d_{xj}}{2},\qquad
 V_y=\sum_j\sum_{x<x'}d_{xj}d_{x'j}.
$$
Across all four Bob inputs, any pair of distinct Alice positions can be counted at most once. Consequently $\sum_y U_y\le40$ and $\sum_y V_y\le150$.

For a block $(x,y)$ with at least five zeros let $T_{xy}$ be the number of columns with four zeros minus the number of rows with four zeros. On a block with fewer zeros set $T_{xy}=0$. The key local bound, checked by [five.cpp](five.cpp), is
$$
  10 B_y -41 U_y -8 V_y -80\sum_x T_{xy}\ \le\ 849. \tag{1}
$$
The coefficients give a finite counting certificate. Their validity is tested for all local patterns, independently of how they were chosen. The last term charges a block differently according to which party has a position with four zeros. Transposing the block reverses its sign without changing the threshold.

Apply (1) to all four Bob inputs and then to all four Alice inputs with the roles reversed. The signed terms cancel **exactly**. Counting multiplicities, the total number of words blocked in the two directions is at most
$$
 \left\lfloor\frac{2(4\cdot849+41\cdot40+8\cdot150)}{10}\right\rfloor=1247.
$$
A support with no response must cover all 625 words in each direction, requiring at least 1,250. This contradiction proves the theorem. In particular, an argument on just one side with the signed terms omitted would need its own local bound.

## Common enumeration

[systems.hpp](systems.hpp) lists the masks of size at least two on $K=5$ or $6$ slots. Their sizes are at most four. No unordered slot pair can be used twice. Try such masks in increasing numerical order, rejecting reused pairs. After each extension retain only a lexicographically least sorted list under all permutations of slots. A least complete list has least prefixes. If a permutation made a prefix smaller, sorting all its images including the extra masks could only decrease those first entries further.

Color each retained mask with its Alice input. Name colors in order of first appearance. There are four available, including any unused colors. Enforce group size at most $K$ and degree at most four per slot per group. Minimize the color sequence under permutations of slots preserving the mask system, renaming colors by first appearance after each permutation. The remaining positions in each group may contain any singletons or empty masks consistent with the degree bound. These never violate the slot-pair test. Repeated singleton masks are permitted.

| Slots | Uncolored systems | Colorings after symmetry |
|---:|---:|---:|
| 5 | 71 | 5,723 |
| 6 | 585 | 3,034,151 |

## Checking the five-slot score

If there are no masks with at least two slots then $B_y=0$ and the score is nonpositive. Otherwise, order the four groups with one of the shortest lists last. The checker tries every multiset of singletons for each of the first three groups, padding with empty masks. The order of slots within a group of answers has no effect on the count. For the first two groups, tabulate the union of each pair of answers. Summing over supersets gives the number covering any required residual set. For the third group sum over its five answers. Let $N(z)$ be the resulting number of triples that cover all slots outside mask $z$.

Start with all unused positions of the last group empty. For each slot $j$ let $d_j$ be the current last-group degree and $P_j$ the total degree, including that group. Replacing an empty position with singleton $j$ increases the first three terms of (1) by
$$
  10\big(N(\{j\})-N(\varnothing)\big)-8P_j-33d_j.
$$
Run two cases according to whether the final last-group block has fewer than five zeros or at least five. This sets an interval of allowed counts of added singletons. In the latter case include the existing four-hit column penalties and the four-hit row credit, and subtract a further 80 from the increment taking $d_j$ from three to four. There is at most one row with four hits since any two such masks would intersect in at least three slots. After each addition on slot $j$ its next increment decreases by 41, plus 80 when the next addition will newly reach four in the penalized case. Additions beyond four are forbidden.

For a fixed case the increments at each slot thus form a decreasing sequence. Merging the five sequences in decreasing order maximizes the score at every allowed total, because a chosen increment always has its predecessors available first. Stop once the minimum count has been reached and no positive increment remains, or at the maximum count. The sentinel for exhausted slots is below every possible increment. The maximum over all systems and both cases is 849. A [direct control](control.py) counts all 625 words on a maximizing mask system, giving 245 blocked words, $U=25$, $V=42$ and imbalance 3.

## The six-slot count

Here a single Bob input blocks at most 323 of $6^4=1296$ Alice words. Consequently four such inputs are insufficient even without any distinctness requirement between Bob inputs.

[six.cpp](six.cpp) uses the same systems with six slots. For any fixed distribution of masks of size at least two, replacing empty positions by singletons can only increase the number of blocked words. There is room because the sum of the six slot capacities is 24 and at most four incidences per fixed mask have been used. In fact for $n$ fixed masks at least $24-4n\ge6-n$ places are available.

For a fixed group order, compute a recursive upper bound indexed by the set of still uncovered slots. Sum the bounds for the already fixed answers. For the other positions take the singleton choices with the largest continuation bounds, respecting the remaining per-slot capacities. This permits the singleton choices to depend on earlier answers. It is an upper bound for a fixed measurement. Each group order is valid, and the computation stops as soon as any order gives a bound below 324.

Only 25 colorings require a further step. For each, fix the last group and work backwards, using the same bound after each fixation. For a given group and fixed choices elsewhere, the objective is linear in the multiplicities of the singleton answers. A maximum therefore occurs by filling capacities in some order, possibly only partly filling the last one used. By choosing such a maximizer successively for each group, a global maximizer of this form exists. The checker tries all slot orders and skips repeated resulting multisets. With only the first group still free, the bound is exact because it faces a single initial set. None reaches 324.

## Replay

Run `sh verify.sh` here with a C++17 compiler. Both searches use integers only. Each enumerates complete systems without a time or node cutoff. The common graph argument and the cancellation in (1) are the analytic parts of the proof.
