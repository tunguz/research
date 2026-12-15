# At least 56 collinear triples across pairs of inputs

Consider a 4×4 two-qutrit strategy with four distinct directions at each input after merging, no forced reply and no deterministic response in the positive support. The [rank and state reductions](../../round63/joint/PROOF.md) give positive rank-one effects and an invertible common Schmidt map. A hit is a zero joint probability. There are at most two hits in any row or column of one input block.

Take any two inputs on one side, giving eight slots. Let $T$ count opposite answers hitting exactly three slots and $Q$ opposite answers hitting four. A hit puts a physical ray in the plane perpendicular to the steered answer. Thus $T+4Q$ counts collinear triples in the projective plane, each with a specified opposite answer witnessing the common perpendicular. Each such triple uses both inputs. No pair of rays can have two common opposite hits by [distinctness and invertibility](../../round62/coupled/PROOF.md#common-state-rules).

**Theorem.** Summing over the six input pairs on each side,
$$
 W=\sum_{12\text{ pairs}} (T+4Q) \ge 56 .
$$
Every pair has $T+4Q\le9$. At least two pairs therefore have five or more witnessed triples. If no answer hits twice in each of two different inputs, at least **four** pairs must have five or six witnessed triples. This holds for all positive effect weights. The 4×4 exclusion remains open.

## A bound on one pair

By [Round 62](../../round62/gram/PROOF.md#exactly-one-unit-effect-and-one-forced-reply-at-equality), $T+Q\le6$ since there are no forced replies. If two opposite answers each hit four of the eight slots, each hits two per input. In at least one input the two hit masks must be disjoint, since the answers have at most one common hit anywhere. Hence their compatible sets in that input are disjoint. The common Gram equation forbids a singleton compatible intersection at the other input, so those two hit masks are disjoint too. Together the two answers partition all eight slots into two sets of four. Any third answer can hit at most one slot in each set. Thus $Q\le2$, and $Q=2$ forces $T=0$. This proves the upper bound of nine, attained in the count only at $(T,Q)=(5,1)$. The implications about the number of pairs follow by comparison with $12\cdot4=48$.

## Local cost

Use each of the eight inputs in turn as a center. The four groups of four opposite answers each provide four masks of hit slots at the center. As in the [Round 63 count](../../round63/moment/PROOF.md#counting-all-sixteen-blocks), let $B$ count the words whose masks cover all four slots, and $P$ the count of words with four different singleton masks, capped at six. At each center $B>0$, and the four centers of each party satisfy $\sum B\ge256$ and $\sum P\ge6$ by the [private-word theorem](../../round61/selection/PROOF.md) and the [three-input reduction](../../round62/count/PROOF.md#reductions).

For each center slot $i$, count its single-hit and double-hit groups as $p_i,q_i$. Define
$$
 w=\sum_i \bigl(p_iq_i+4\tbinom{q_i}{2}\bigr).
$$
For a fixed opposite input pair, a single and a double give one triple, and two doubles give four. Consequently the sum of the eight local $w$ is exactly $W$.

For a block $F$, encode the four masks as hexadecimal digits and let $a$ be the least resulting integer over all row and column permutations. Let $b$ be the analogous code of the transpose. The charge $c(F)$ is the weight below indexed by $\min(a,b)$, multiplied by $\operatorname{sign}(b-a)$. Unlisted codes have weight zero.

| Code | 0003 | 0016 | 0035 | 003c | 012c | 013c | 016a | 035a | 116a |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Weight | 3665 | 2495 | 3877 | 4112 | 2866 | 1346 | 3640 | 2744 | 125 |

The [integer verifier](verify.cpp) checks that every eligible local table has nonnegative cost
$$
 s=46368+3696w-672P-1080B+\sum_F c(F).
$$
The [Round 62 generator](../../round62/count/systems.hpp) lists double masks without reusing any slot pair and assigns them to groups, up to permutations of slots, groups and answers. The verifier completes each group by all multisets of singletons and empty masks. The [enumeration argument](../../round62/count/PROOF.md#local-enumeration-and-the-first-bounds) explains the symmetry reductions and word counts. Require at most two hits per row or column of every block, at least two hits per center slot overall by [Round 61](../../round61/slots/FILTER.md), and at most twelve hits against each pair of opposite inputs by [Round 64](../../round64/strips/PROOF.md). This leaves 16,552,443 tables including symmetry duplicates.

Transpose charges cancel across the eight centers. The total cost therefore satisfies
$$
 0\le\sum s\le H(W)=8\cdot46368+3696W-12\cdot672-512\cdot1080 .
$$
Since $H(51)<0$, it remains to check $52\le W\le55$.

## Aligning the two sides

Keep every local table of cost at most $H(55)$, grouped by the sorted four block codes and $(s,w,B,P)$. For fixed $W$ exchange parties if needed so the row centers have total cost at most $H(W)/2$. List their four records in nondecreasing order, sorting by cost first. Sort the first row's four codes by relabeling columns. Try every arrangement of each later row. A column must come from a record on the other side with the transposed block codes. Precompute the least cost of any such record for every partial column, treating a missing record as impossible. Add these four lower bounds to the cost of rows so far, charging each future row at least the current row's cost. Prune when this exceeds $H(W)$.

For a complete grid try all matching column records, requiring total $w$ exactly $W$ and the separate $B,P$ bounds on both sides. For the residual alignments also check completions with one prescribed answer. For each opposing input and each of its four answers, at least 64 completions must be blocked across the four centers. For each center enumerate the possible vectors of four completion counts using every table of its record and every position of the specified block code. Add one vector per center, permitting arbitrary permutations before addition. The first vector and the successive partial sums can be sorted because all subsequent permutations are allowed. For each answer, the remaining centers can add at most the sum of their individual largest entries. The test permits these choices to vary independently between opposing inputs, so failure still proves impossibility.

| $W$ | Complete row arrangements reaching column search | Alignments passing both sets of sums | Passing prescribed answers |
|---|---:|---:|---:|
| 52 | 247 | 0 | 0 |
| 53 | 2,616 | 0 | 0 |
| 54 | 81,951 | 138 | 0 |
| 55 | 2,998,982 | 0 | 0 |

Run `sh round65/unforced/verify.sh` from the project directory with a C++17 compiler. The program regenerates all tables and verifies the inequalities and searches using integers. No optimizer or stored candidate list is required.
