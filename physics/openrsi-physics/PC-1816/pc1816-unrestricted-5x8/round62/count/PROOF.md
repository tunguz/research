# How many joint zeros must four answers produce?

Assume four inputs and four distinct rank-one directions per input on each side, with any shared two-qutrit state and finite measurements. Merge parallel effects and drop zero effects before counting. Assume the positive joint support has no deterministic response. A hit is one zero probability out of 256. An arrow goes from an answer to its sole compatible reply at a given opposite input. Count both directions of a reciprocal pair.

**Theorem.** At least one of the sixteen input pairs has four or more hits. There are at least 45 hits in total, rising to **57 with no arrows**. More precisely the following are lower bounds by the numbers of arrows in the two directions.

| Alice to Bob ＼ Bob to Alice | 0 | 1 | 2 | 3 | 4 |
|---:|---:|---:|---:|---:|---:|
| 0 | 57 | 52 | 51 | 50 | 49 |
| 1 | 52 | 50 | 49 | 48 | 47 |
| 2 | 51 | 49 | 47 | 47 | 46 |
| 3 | 50 | 48 | 47 | 45 | 45 |
| 4 | 49 | 47 | 46 | 45 | 45 |

The theorem gives necessary conditions, without assuming equal weights or a particular spectrum. The final increase from 53 to 57 uses the exact arrangement of the sixteen input pairs in both directions. No claim of attainability is made.

## Reductions

[Round 60](../../round60/four/PROOF.md) and [Round 61](../../round61/slots/FILTER.md) supply distinct rays on each side, full Schmidt rank, no four-cycle of hits and at least two hits per answer. In particular, two different Alice answers have at most one common Bob hit. Otherwise their steered rays would have two distinct normals. No answer hits all four slots of any opposite input by completeness.

At most one arrow enters any input. Two different three-hit subsets of its four slots would share at least two hits. Each answer can send at most one arrow, and if it also receives an arrow the two arrows must be reciprocal by the [common-state matching theorem](../../round61/slots/PROOF.md).

Fix a Bob input and consider the sixteen masks of its hit slots, one mask per Alice answer. Write $n$ for their total size. We have $8\le n\le22$. For the upper bound, a mask of size $d$ contributes at most $1+\binom d2$, and each pair of slots can occur in only one mask. For the lower bound use two hits per slot.

Let $B$ count the Alice words blocked by this Bob input. A word chooses one mask from each of four groups and is blocked when their union covers the four slots. Let $P$ count the words that have a private witness at every position for this blocker. Since there are four slots, this happens exactly when all four masks are singletons in different slots. The [weighted word bound](../../round61/selection/PROOF.md) gives at least six distinct private words. Thus summing over the four Bob inputs with multiplicities gives
$$
 \sum B\ge 256,\qquad \sum P\ge6 .
$$
Moreover each $B$ must be positive. If a Bob input blocks no words, delete it. A deterministic response on the remaining three Bob inputs extends because the deleted input cannot block its Alice word. Such a response exists by [Round 53](../../round53/triple/STATES.md). In detail, form the three steered lists on Bob's side, adjoin another copy of the third, and take a word with no qualifying triple. Its first three positions admit a reply at every Alice input by the three-ray inequality. These reductions hold also with the parties exchanged.

## Local enumeration and the first bounds

[systems.hpp](systems.hpp) is the four-slot instance of the enumeration used in [Round 61](../../round61/count/PROOF.md). It tries masks of size two and three in increasing order without repeating a pair. Keep only lexicographically least sorted images under slot permutations at every prefix. Every least full list has least prefixes, since sorting additional entries can only decrease the corresponding prefix. Assign the masks to four groups, naming groups by first occurrence. Minimize the resulting color sequence under permutations preserving the full mask list, renaming colors again by first occurrence. This retains a representative of every possible assignment. The remaining positions use every multiset of singleton masks with empty padding. Reordering answers within a group has no effect on these counts.

For a fixed central Bob input the number $r$ of incoming arrows is the number of triple masks. In each four-row block a column with three hits gives an outgoing arrow from that slot. There can be at most one such column per block by the four-cycle rule. Require these columns to be distinct across blocks and count them as $s$. If the one slot missed by an incoming triple is also a sender, it must send to the same block. In that block the return arrow automatically goes to the original row because the missed slot is compatible with it. Finally require at least two hits at each central slot.

The [checker](verify.cpp) counts 75,333,412 local tables including residual symmetry duplicates. It counts $B$ by tabulating how many pairs from the first two groups cover every required subset, then summing over the third and fourth masks. It counts $P$ by selecting singleton masks with disjoint bits. Keep the largest $B$ for each $(r,s,n,\min(P,6))$, discarding entries with $B=0$. In a separate run of this aggregation, use only local tables whose four constituent blocks each have at most three hits.

Combine four entries, allowing repetitions. Starting with the empty tuple, add the counts componentwise and cap the private count at six. For each tuple keep the greatest cumulative $B$. This upper bound tests if 256 blocked words and six private words are possible for a given total number of hits and fixed arrow counts. Each input can receive at most one arrow, so discard totals above four arrows in either direction. The bound on hits must hold for the arrow counts in both orders. With the three-hit block cap these tests forbid every total through 48, the maximum under that cap. Without this cap the bounds are the displayed table, except that the first entry is initially 53.

## Matching the transposed blocks without arrows

For each four by four hit block, compute its least 16-bit code over independent row and column permutations. For a given column order it suffices to sort the rows. Store the corresponding canonical code of the transpose as well. The search makes three more tests.

1. **Local block lists.** For each local table without arrows, sort its four block codes to make a key. For each key and capped private count save the maximum $B$. Discard entries dominated by another entry of the same key with at least as many private words and at least as many blocked words. The hit count is determined by the key.
2. **Inventories of sixteen codes.** For a target total of 53 through 56 hits, enumerate all multisets of four retained entries with the required sums. The recursion prunes using the maximum additional $B$ for the remaining number of entries, hits and private demand. This auxiliary maximum allows all orders and repetitions and uses the same additive update. At fixed hit count a choice dominated on both $B$ and $P$ can be skipped in this auxiliary maximum only. An inventory is the sorted multiset of all sixteen block codes. Keep only inventories whose transposed inventories are also generated for the same number of hits. Any realizable support must give one in each orientation.
3. **Alignment.** For each surviving inventory retain every partition into four sorted keys produced at the preceding step. Fix one order of those four keys as rows. Fix the first row in sorted order, using the freedom to permute columns. Permute entries of the other three rows independently. For each column, transpose the four codes and sort them to obtain the key at the other player. Their four keys, sorted by hit count then lexicographically, must occur among the retained partitions of the transposed inventory. This check is necessary even though local labels within the blocks are allowed to differ between orientations.

| Hits | Multisets passing the two sums | Inventories | Inventories paired with their transpose | Retained partitions | Alignments |
|---:|---:|---:|---:|---:|---:|
| 53 | 220 | 193 | 0 | 0 | 0 |
| 54 | 36,557 | 20,096 | 0 | 0 | 0 |
| 55 | 1,983,570 | 629,956 | 24 | 26 | 0 |
| 56 | 66,208,957 | 9,109,532 | 12,064 | 38,410 | 9,970 |

## Conditioning on two chosen answers at 56 hits

The 9,970 alignments give 1,809 grids of block codes up to row and column permutations of inputs and exchange of parties. Across both orientations they use 435 different keys. The verifier regenerates the local tables to recover the masks for these keys. At this stage it keeps all positive blocked counts, including records that were dominated in the alignment stage. The earlier dominance reduction preserves the block codes.

Consider a grid with one row per Bob input. Let $M_y$ denote the greatest possible $B$ for the key in row $y$. Put $D=\sum_y M_y-256$. Any actual choice of local tables must obey
$$
 \sum_y (M_y-B_y)\le D .
$$
This permits omission of any local table below $M_y-D$. It also bounds the sum of losses during recursion.

Fix two Alice inputs $x,z$. For each of the four Bob inputs take every retained local mask table and assign two groups to $x,z$ in all ways matching their respective block codes. The other two groups need no ordering. Form the four by four matrix $R_y$ whose entry $(a,b)$ counts how many of the 16 completions of choices $a$ at $x$ and $b$ at $z$ are blocked at $y$. Its sum of entries is $B_y$. Each row and column of this count matrix can be permuted because the four answer labels have not been identified across local tables.

The verifier tries all choices of four such matrices within the total loss bound. The matrices may be reordered for speed. Fix row and column order of the first matrix by the freedom to name the answers at $x$ and $z$. Try all row permutations on the other three matrices, keeping those in which the sum matrix has every row sum at least 64. Apply the analogous filter to the column permutations. These filters are independent because column permutations preserve row sums, and conversely. For each pair of surviving permutations test
$$
 \left(\sum_y R_y\right)_{ab}\ge16\qquad\text{for all }a,b.
$$
This is necessary because all 16 completions must be blocked at least once. Every actual support must pass for all six pairs of inputs and in both orientations. The test permits different local tables for different pairs, so a failure even under this relaxation excludes the grid. No grid passes.

Run `sh verify.sh` here with a C++17 compiler. The enumeration and comparisons use integers throughout.
