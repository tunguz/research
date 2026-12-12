# Five bases against eight without a shared axis on a cross edge

Refine the projective measurements into orthonormal bases. Use the conjugation and unitary for the maximally entangled state to put both parties' rays in the same complex qutrit space. Joint zero probabilities are perpendicularities. A word selects one ray from each Alice input. A Bob basis blocks the word if each of its three rays is perpendicular to at least one selected ray. Unless the union of these blocked sets is all 243 words, a deterministic response follows by choosing any unblocked word and then an allowed answer at each Bob setting.

Suppose a collection of at most eight Bob bases blocks all words. By [Round 58](../../round58/pin/PROOF.md) the 15 Alice rays are distinct. A cross edge is a perpendicular pair from different Alice bases. Assume that **no endpoint of a cross edge occurs as a Bob ray**. This assumption is on the chosen collection only. We give a contradiction.

## Exact incidence search

The [enumerator](enumerate.cpp) specializes the [Round 56 search](../../round56/seven/PROOF.md) and uses its one-basis rule, compatibility, order tests, integer pricing and symmetries. There are two important changes.

1. Start with five disjoint triangles and **record no cross edge**. The remaining missing Alice–Alice edges are unknown. Every Bob ray has a complete mask of Alice neighbours. In particular a shared axis has exactly the two Alice neighbours in its own basis. Conversely any ray with both those neighbours must be that axis. This justifies using the triangle masks to recognize shared rays even when other Alice–Alice edges are missing. In the complementary order test an absent Alice–Alice edge is used as a positive squared overlap only when one endpoint has already occurred as a Bob axis. The other sources of strictness are the same as in Round 56. Distinct Alice vertices are different by hypothesis, fresh Bob vertices cannot be Alice vertices, and unequal Bob masks prove distinctness. Equal singleton masks can still denote the same ray.
2. Eight measurements are allowed. While testing integer prices with six measurements left, the search may discard a candidate already proved geometrically impossible with the chosen prefix. If a previously selected trial still contains such a candidate it is harmless. The trial used at a branch always retains the gains of all possible members of an irredundant completion.

Here are details of the reduction and search. Number the Alice rays by $3i+j$, for input $i$ and outcome $j$, starting at zero. Each Bob basis gives three masks of these indices. It covers the intersection of the three sets of words hitting the masks. A basis sharing two Alice rays would have both in one Alice basis by the assumption, so it coincides with that basis and blocks nothing. Two disjoint orthonormal bases have at most one perpendicular pair. Indeed two zeros in the same row or column force a shared axis, while two in different rows and columns force another zero by row orthogonality. Try all choices of shared rays, then no incidence or one incidence at each remaining Alice basis. For a shared axis insert the triangle and the required incidences with its own basis. Reject four-cycles of distinct rays. Two distinct rays cannot have two distinct common perpendiculars.

For a basis with no shared ray let $a,b,c$ be the numbers of inputs hitting the three axes. They sum to at most five. The coverage $3^{5-a-b-c}(3^a-2^a)(3^b-2^b)(3^c-2^c)$ is at most 25. For a basis with one shared ray, if $a,b$ other inputs hit its complementary axes, coverage is $2\cdot3^{4-a-b}(3^a-2^a)(3^b-2^b)$. The largest member must cover at least $\lceil243/8\rceil=31$. Only the splits $2+2$ and $3+1$ qualify, with 50 and 38 words. The 3,645 and 4,860 possibilities each form one orbit. Fix a representative of the largest type, using the first member of that size in decreasing coverage order. Retain only compatible later members.

The compatibility test identifies any two axes with two common distinct Alice neighbours, requiring equal masks. If two different bases share an axis, their remaining pairs of axes can have a common Alice neighbour only at the shared axis itself. Distinct complementary rays would otherwise have two different common perpendiculars. During the search the order tests also reject cycles of strict inequalities involving squared overlaps and their complements. For an orthonormal triangle $i,j,r$ and $a\perp i$, $b\perp j$ we have
$$
 x_{ab}=x_{ar}x_{br}=(1-x_{aj})(1-x_{bi}),\qquad x_{uv}=|u^*v|^2.
$$
This proves the strict comparisons when the relevant factors are strictly between zero and one. The second product holds even when the completing ray $r$ has not been recorded.

With $k\ge4$ measurements left, give positive integer weights to the residual words and let $T$ be their total. A maximum-gain member of an irredundant completion must have gain $z\ge T/k$. Each other member has gain between $\max(1,T-(k-1)z)$ and $z$. Resolve ties by least index. Use only permutations fixing the prefix and preserving the current gains and live candidates. The least possible first index among tied maxima in the orbit suffices. The next call may reprice the residual words. With three measurements left, try a largest member by ordinary residual word count, then a member covering at least half the remainder and finally direct containment. Shorter completions are checked too. No enumeration budget truncates a branch.

The top two decisions give 173 subtrees. Each worker regenerates the same ordered list and claims increasing indices with one shared atomic counter. The nine original Cabello masks serve as a positive control. They must pass the prefix tests, cover 50 words each and collectively cover all 243 words.

## Linear contradictions on the survivors

For each sorted list of three-mask patterns, [verify.py](verify.py) rebuilds the incidence graph independently, including the five prescribed Alice triangles. A signature with two or more Alice neighbours is identified with the previous vertex of that signature when available. A singleton gives a new index, allowed to denote an earlier ray. Distinctness is unnecessary for the following inequalities.

Set the diagonal squared overlaps to one, the known perpendicularities to zero, and every other squared overlap to a variable in $[0,1]$. For every orthonormal triangle $i,j,k$ and every vertex $v$ impose both signs of
$$
 x_{vi}+x_{vj}+x_{vk}=1.
$$
For every recorded path $a\perp i\perp j\perp b$ used by the verifier the product identity above implies
$$
 x_{ab}+x_{bi}\le1,\qquad x_{ab}+x_{aj}+x_{bi}\ge1.
$$
The second follows by dropping the nonnegative term $x_{aj}x_{bi}$. These constraints also hold with additional coincidences or perpendicularities.

After substitution of constants, sort and deduplicate the inequalities in the order specified by the code. Each [certificate](inequalities.json) gives positive integer multipliers by row index. If their sum of inequalities is $c\cdot x\le d$, then $c\cdot x\ge\sum_j\min(0,c_j)$. The latter lower bound strictly exceeds $d$ for all the stored certificates. The minimum difference is 657 in the stored integer scalings. This sign check is independent of the numerical linear programs used to find the multipliers.

## Result

The search visits 56,608,132 nodes below the partition and tests 14,641 completions. The 58 outputs give 38 different sorted lists. No further quotient by relabelling is used. The checker requires the set of lists in the proof file to equal the set found by the search. [Archived output](covers.txt) permits a separate check of the final step. For the theorem run the [full replay](../verify_all.sh).
