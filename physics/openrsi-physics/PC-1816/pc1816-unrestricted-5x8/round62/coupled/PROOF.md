# Two pairs with disjoint replies and a sparse-block exclusion

There are four settings per player and four distinct directions per setting. The [Round 61 rank result](../../round61/slots/FILTER.md) lets us start with the original nonzero effects, merging parallel terms within an input. All physical weights are positive. A hit is a zero of the joint probability matrix. A block is a 4×4 table for one pair of inputs. A word chooses one answer at each input of a player.

**Results.** Assume no deterministic classical response in the support.

1. Some pair of Alice answers or some pair of Bob answers has **no common compatible reply at an opposite input**. In fact, counting both players together, there must be at least **two distinct unordered pairs**, and at least **three occurrences** counting a pair at each input witnessing it. The members of a pair may come from the same input. Each such pair gives exactly orthogonal steered rays. This excludes, in particular, strategies in which all pairs on each side have nonzero steered overlap.
2. Some block has **at least five hits**, or a row or column with at least three hits, or at least two rows with two hits each, or at least two columns with two hits each. The [weight argument](BALANCED.md) shows that none of these is possible if every effect trace is in $[0.742,0.758]$.

The first result uses an inequality summed in both directions. The second uses the actual sets of words, since adding the sizes of the sets alone leaves too much slack.

## Common-state rules

By [Round 60](../../round60/four/PROOF.md) the Schmidt map is invertible and all sixteen directions on a party are distinct. Two answers on one side cannot hit the same two on the other, since their conditional directions determine a unique perpendicular ray. Call this the four-cycle rule. Each answer has at least two hits overall by [Round 61](../../round61/slots/FILTER.md), and no answer hits an entire opposite input.

In the [joint amplitude representation](../../round61/joint/PROOF.md), let $K$ denote the amplitude table. For rows $i,k$, summing $K_{ij}\overline{K_{kj}}$ over any opposite input gives the same Gram entry. An empty intersection of compatible replies sets this entry to zero. The row vectors in that Schmidt representation are positive multiples of steered unit vectors, so the pair is orthogonal. At no other input can its compatible intersection be a singleton. The same argument applies to columns.

## How often must intersections be empty?

Fix a Bob input and write the sixteen Alice hit sets as masks on its four slots, in four groups of four. Let $B$ count the words whose masks cover all four slots and let $m$ be the number of hits, with $m\ge8$. Write $d_{xi}$ for the number of answers in Alice group $x$ hitting Bob slot $i$. Use the two local statistics
$$
 V=\sum_i\sum_{x<x'}d_{xi}d_{x'i},\qquad
 J=\#\{\text{unordered pairs of masks with union all four slots}\}.
$$
Repeated masks refer to distinct positions. Across all four Bob inputs the sum of $V$ is at most $6\cdot4^2=96$ by the four-cycle rule. This holds separately in the other direction.

An arrow goes from an answer to its unique compatible reply. A triple mask gives one arrow. Only one triple mask can occur at a given receiving input by the four-cycle rule. Its target has at least two hits overall, each producing an occurrence in $J$ with that triple mask. Thus if the total of $J$ over the eight inputs is at most two, there is at most one directed arrow in the whole table. In the case with one arrow, its target has exactly two hits. Every other occurrence is excluded by this budget.

The checker uses a signed charge $w(F)$ on each block $F$. Encode a hit as a one bit, a row as a four-bit integer, and the block as four hexadecimal digits in row order. Take the least such integer over independent permutations of the rows and columns. Let $k,l$ be these minima for $F,F^T$. The charge is zero when they agree. Otherwise use the value in the fixed 25-entry table in [local.hpp](local.hpp) at $\min(k,l)$, defaulting to zero, with a plus sign if $k<l$ and a minus sign if $k>l$. In particular $w(F^T)=-w(F)$. These integers are auxiliary coefficients. Only the verified inequality and cancellation are used.

The following local check covers the possibilities under the assumed budget. The four groups index rows and the central measurement indexes columns.

| Local case | Systems checked | Maximum of $B-V+\sum_x w(F_x)-10J$ |
|---|---:|---:|
| No triple row or column | 23,779,034 | 37 |
| One triple row, its omitted slot hit twice, no triple column | 968,837 | 37 |
| One triple column in the four blocks combined, no triple row, $J=0$ | 20,435,241 | 37 |

The first row also allows higher $J$. In row two, $J=2$ because every double mask contains the slot outside the triple, and a singleton cannot cover with a double. Summing the scores over all eight inputs cancels every block charge. The total coverage counting multiplicities would then be at most
$$
 8\cdot37+2\cdot96+2\cdot10=508<512 .
$$
In fact both players need all 256 words blocked. Hence at least three occurrences are necessary.

### A single repeated pair cannot supply them

If all occurrences concern the same pair, no arrow is possible, since an arrow already gives two different pairs. Let the number of witnessing inputs be $r=3$ or $4$. For answers from different inputs, each of the 16 words containing the pair is counted at all $r$ witnesses. Subtracting these repetitions from the first local bound gives at most $8\cdot37+192+10r-16(r-1)<512$.

For two answers from the same input, name them $p,q$ on Alice. They each hit two slots at each witnessing Bob input, with disjoint hit sets. Every other Alice answer hits at most one slot among all the hits of $p$, and likewise for $q$. The total $m$ at these $r$ inputs is at most $4r+2\cdot14$. The first local enumeration also verifies
$$
 B\le88\quad(J=0),\qquad B\le7m-40
 \quad(J=1\text{ witnessed within a group}).
$$
The four Bob inputs together block at most $(4-r)88+7(4r+28)-40r$, which is at most 248. This proves the distinct-pair assertion.

### A consequence when no reply is forced

Without arrows, every occurrence counted by $J$ must use two disjoint double hits. No such occurrence can be witnessed by an input with a unit-trace effect. Its three other directions are in the plane perpendicular to that effect, and any two span the plane. One of the disjoint double hits would have to hit two of those three, so would hit all three and force a reply. Thus if all eight measurements have a unit effect, at least one forced reply is necessary. More generally in the absence of arrows all three required occurrences must be witnessed at inputs having no unit effect.

## The second exclusion by actual word sets

Suppose each block has at most four hits in all, each row and column has at most two, and at most one row and one column per block attain two. The checker also requires $m\ge8$ as before. The maximum local $B$ is **67**. Up to permutations of the four groups, independent permutations of their answers and a permutation of the central slots, there are 81 forms with $B\ge61$. Of these 12 have $B\ge64$.

Choose the Bob input covering the most Alice words first. Its count $A$ is at least 64. Choose the second input to maximize the number $s$ added to the first. Then $3s\ge256-A$. Among the last two, choose third one adding at least
$$
 n=\lceil(256-A-s)/2\rceil\ge 128-A\ge61 .
$$
Thus the first three all belong to the 81 forms. The second and third each add at least $128-A$ words to the first. The third cannot add more than $s$ to the first alone.

For each of the twelve possible first forms, [verify.cpp](verify.cpp) tries every eligible form for another input in every ordering relative to the first. There is no need to permute the slots of the new Bob input, since this preserves the hit intersections and word set. Reject two Alice positions sharing hits at both inputs. Also reject two Alice positions with zero common compatible replies at one input and exactly one at the other, using the Gram rule above. Record the 256-bit set of blocked words and the unordered Alice pairs sharing a hit. Try each possible second choice with $3s\ge256-A$. The third choice cannot reuse any pair sharing a hit at the second. An inverted bit index rejects exactly those candidates. Only 130 ordered trials remain over all first forms after the count thresholds and these pair tests. None adds the required $n$ words. This contradiction completes the proof without enumerating a fourth measurement.

## Completeness and replay

[local.hpp](local.hpp) uses the [mask generator](../count/systems.hpp) described in the [count proof](../count/PROOF.md). It lists the masks of size two or three without reusing a slot pair, retaining least sorted lists under slot permutations at every prefix. A least full list must have least prefixes, since sorting the remaining masks can only reduce the first entries of a smaller image. All group assignments are tried up to permutations of groups and permutations preserving the mask system. Each group's other positions are all multisets of singletons with empty padding. Each of the three cases above is enumerated separately. In particular the first case does not constrain rows and columns of all blocks together to a common ordering.

For speed, tabulate the number of pairs of masks from the first two groups covering each required subset by a superset sum. Add the third mask's contribution to get the number of triples covering the complement of each proposed fourth mask. Sum over the four actual masks of the fourth group. This computes $B$ exactly. In the second exclusion each retained form also gets a direct 256-word count when used as a first form or oriented candidate. The checks permit repeated slot masks even when the underlying answer directions must be different.

Run `sh verify.sh` here with a C++17 compiler and Python 3. The weight comparison uses only rational operations and integer square roots.
