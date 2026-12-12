# Five against seven at maximal entanglement

**Theorem.** For projective measurements on two maximally entangled qutrits, five inputs against seven always admit a deterministic response in the joint support. Complex bases are allowed.

The reductions and single-basis enumeration are from the [five against five proof](../../round51/five/PROOF.md). They are included here so that the search can be checked in isolation.

Refine projective answers into orthonormal bases, and use the conjugation and unitary associated with the maximally entangled state to identify the spaces. Joint zeros are exactly perpendicularities. Any deterministic response on this refinement also works on the original support. An Alice word selects one ray from each of her five bases. A Bob basis blocks it when each of its three answers is perpendicular to at least one selected ray. If there is no deterministic response then the seven Bob inputs cover all $3^5=243$ words.

## Preliminary reductions

We may take the five Alice bases to be distinct. If two bases coincide, keeping one copy preserves the absence of a response, since a response extends by copying the selected ray. Add arbitrary fresh bases to return to five inputs. Adding requirements cannot create a response.

No Alice ray $p$ can occur in three or more bases of a counterexample. Choose $p$ at three inputs and choose independently uniform rays $q,r$ at the other two. A blocking basis excludes the triple $p,q,r$. For their pairwise squared overlaps $a,b,c$ this requires
$$
a+b+c+2\sqrt{abc}\le 1.
$$
Indeed, assign every blocking projector to a ray it annihilates. The three positive Gram matrices contributed by the resulting sums of projectors each have one zero row and column. In each matrix replace the remaining off-diagonal pair by negative absolute values, preserving positivity. The determinant of the sum gives the inequality because each off-diagonal position has just one contributing matrix. But the expected sum is one and the expected product of absolute overlaps is at least the absolute expected cyclic product $|p^*(I/3)(I/3)p|=1/9$.

Two distinct orthonormal bases share at most one ray. If they share one, the perpendicularities across them are determined. Any additional perpendicularity between their complementary pairs in the shared ray's orthogonal plane would identify the two bases. If the bases are disjoint they have at most one perpendicularity. Two zeros in one row or column of a unitary transition matrix would give a shared ray. With two zeros in different rows and columns, those rows overlap in at most one nonzero position. Orthogonality forces no such position, so one row has at least two zeros.

Finally, the perpendicularity graph on distinct rays has no four-cycle, since two distinct rays have a unique common perpendicular ray.

## Generating Alice diagrams

[graphs.hpp](graphs.hpp) enumerates the $3^{10}$ assignments of three relations to the ten pairs of Alice bases. The relations are disjoint with no edge, disjoint with a single edge, and sharing one ray.

1. Keep a lexicographically least assignment under the 120 input permutations. Introduce one vertex for each pair sharing a ray, then new vertices for the remaining slots. Each basis contains exactly three vertices. This lists all possibilities because the same ray cannot belong to three inputs.
2. Insert the five triangles. For every disjoint pair check that it has at most the prescribed number of edges. For each prescribed single edge in order, keep an existing edge or try all possible endpoints if it is still absent. One edge can satisfy several pairs when an endpoint occurs twice. Reject any four-cycle or pair already exceeding its prescribed count. Adding edges cannot repair either failure.
3. The shared vertices at a basis are named by the other input. Name the remaining vertices in order of first use as a cross-edge endpoint. At each step try previously named vertices or the next unnamed vertex. All other choices are equivalent under local permutations. At completion keep only the least sequence of endpoint labels under input permutations preserving the original assignment, renaming the local vertices by the same rule after each permutation.

## Bob candidates

[verify.cpp](verify.cpp) makes a list of possible single Bob bases for each retained graph. For each Bob answer its mask lists every perpendicular Alice vertex, counting a repeated ray once. A candidate is the triple of masks.

* Choose the subset of Bob's axes that belong to the Alice list. Require them to be mutually perpendicular. Add the other axes as new vertices. Insert the triangle for this Bob basis.
* Every Alice input sharing an axis with this basis now has all its incidences determined. For each disjoint Alice input already hitting a shared axis, there can be no more incidences by the one-zero rule.
* At each remaining input try no edge or one edge to a new axis. An edge uses every input containing its Alice endpoint. Require all those inputs to be still available, and process them together. The four-cycle test applies initially and after each edge. An edge creates a four-cycle exactly if there was already a path of length three between its endpoints.
* Permute fresh axes into nondecreasing mask order. Keep candidates covering a nonempty set of words. To compute coverage, first tabulate for each mask the words selecting any of its vertices. The blocked words are the intersection of the three tables.

## Relations across Bob inputs

The masks are **exact** neighbourhoods on the Alice vertices. Two different candidates cannot denote the same basis. Multiple occurrences of a single pattern can be discarded since they cover the same words.

Suppose masks from different bases have two distinct Alice neighbours in common. This determines a unique perpendicular ray, hence the masks must be equal. Write $c$ for the shared ray. If some Alice vertex $a$ hits a complementary ray of each of these bases, then $a=c$. In fact, those two complementary rays are distinct, since sharing two rays would identify the bases. Their common perpendicular is $c$. Thus the intersection of the two unions of complementary masks is either empty or the single Alice vertex having the required neighbourhood. This proves the pair test in `compat`.

### A partial order on squared overlaps

The geometry test uses a graph of the chosen bases, starting with Alice. For every Bob ray with at least two Alice neighbours, identify it with an earlier vertex if their Alice neighbourhoods coincide. Otherwise add a vertex. For a ray with one Alice neighbour add a new index even if it might denote an earlier ray. Insert the incidences in each mask and the triangle edges of each Bob basis. No other Bob–Bob orthogonality is assumed.

Two indices are provably distinct if they have different Alice neighbourhoods or a known perpendicularity. In particular singleton indices with the same signature are allowed to coincide. The test rejects two provably distinct vertices with two provably distinct common neighbours. It suffices for soundness to check some pairs of common neighbours.

For unit rays put $x_{ab}=|a^*b|^2$. For any known orthonormal triangle $i,j,r$ and incidences $a\perp i$ and $b\perp j$,
$$
x_{ab}=x_{ar} x_{br}.
$$
Expand $a$ in $j,r$ and $b$ in $i,r$. If $a$ differs from both $j,r$ and $b$ differs from both $i,r$, each factor lies strictly between zero and one. Add directed edges from $x_{ab}$ to each factor for these **strict** inequalities. A directed cycle is impossible. Even if some indices might coincide, any numerical realization would respect all of the strict comparisons, so an unrecognized coincidence cannot invalidate a rejection.

These tests work for partial and complete selections. They are necessary only. An acyclic graph by itself gives no claim of realizability.

### Comparing overlaps to their complements

A second order test gives each squared overlap a partner representing its complement $1-x_{ab}$. If $i,j,t$ form a known triangle and $b\perp i$, then $x_{bj}=1-x_{bt}$. The verifier joins these equalities by a disjoint-set data structure with a sign for complementation. It may omit an equality within an existing class. In particular $x=1-x$ is possible at $x=1/2$ and is never used as a contradiction.

For a path $a\perp i\perp j\perp b$, whether or not the third ray of the $i,j$ triangle is recorded, expansion in that triangle gives
$
 x_{ab}=(1-x_{aj})(1-x_{bi}).
$
If $b$ differs from $i$ and $x_{aj}>0$, this forces $x_{ab}<1-x_{bi}$. Positivity is certified either by a missing edge with at least one Alice endpoint, where incidences are exact, or by a recorded common perpendicular to $i,j$ provably different from $a$. In the second case $a\perp j$ would force that very coincidence. A strict inequality adds the reversed strict inequality between complements as well. The directed graph on the joined classes must be acyclic. The code may omit a test or a comparison, since rejection uses only necessary conditions.

## Exact weighted cover search

The verifier starts with the 243 words and a budget of seven. At each node take strictly positive integer weights on the residual words, total $T$. The gain of a candidate is the weight of the residual words it covers. For any completion using at most $k$ bases, delete redundant members, and let $j$ have the highest gain $z$, breaking ties by smallest index. Then

* $kz\ge T$,
* every other member has positive gain at least $T-(k-1)z$, since the rest can cover weight at most $(k-1)z$,
* no other member has gain greater than $z$, and an equal gain must have larger index.

The search tries every possible $j$ within the bounds below. Recurse on all candidates meeting the remaining bounds and compatible with $j$, removing its covered words. The next node may change weights. All bounds obtained from one set of weights are applied **before** changing them. A candidate that already completes the cover is checked directly. The geometry test may also reject a partial selection before recursion.

With three inputs left, the search uses unweighted residual coverage. Test single-member completions directly. Otherwise let $n$ be the number of residual words and $m$ the largest coverage. A member covering fewer than $n-2m$ words cannot participate. Sort the remaining candidates by nonincreasing coverage. In any irredundant solution the first member in this order covers at least $n/3$. Among the other members at least one covers half the remaining words or more. The search tries either order for these last two, testing the final one by direct containment. All selected pairs must be compatible and each completed selection must pass both geometry tests.

The pricing routine tries to reduce the number of qualifying branches. It gives more weight to infrequently covered words, then adjusts the weights using the gains of the current largest candidates. It keeps the complete set of gains and total weight of one trial. The proof works for every choice of these weights. Integer weights range from 1 to 31 on residual words and are zero elsewhere. The verifier checks a limit of 30,000 candidates per diagram and fails loudly on exceeding it. Gains are at most $243\cdot31=7533$. The pricing score uses 64-bit arithmetic and checks the sum of squared excesses before multiplying by a million. The four-input adjustment starts with a total mass of $8192n$, rescaling whenever an update would exceed this amount. The product $8192\cdot243\cdot948$ fits in a signed 32-bit integer. The rescaling numerator uses 64 bits. Only the final positive integer prices are needed for the proof.

### Permutations

A permutation of Alice vertices must preserve adjacency and the collection of five triples. It permutes the words and the candidate patterns. The search constructs some of these permutations, requiring each image to be present. Only maps fixing each earlier choice and preserving the current list of positive gains, including candidate membership, are used at a node.

Among realizable completions with this prefix, consider one with the least possible index of a highest-gain member. If a retained permutation takes the chosen index to a smaller one, it takes the whole completion to another completion whose least highest-gain index is smaller still or equal to that image. This is a contradiction. Thus the skipped choices are unnecessary. The maps need not exhaust a group.

### Five disjoint triples with no cross edges

In this diagram one member of a seven-member cover must block at least 35 words. A basis disjoint from Alice has at most one incidence per input. If $c_i$ inputs hit answer $i$, its coverage is $3^{5-\sum c_i}\prod_i(3^{c_i}-2^{c_i})$, at most 25. A basis containing two Alice vertices must be an Alice basis and covers no words. A basis sharing exactly one Alice ray must hit a complementary Alice vertex at that input. If $a,b$ other inputs hit its two fresh axes, it covers
$$
2\cdot3^{4-a-b}(3^a-2^a)(3^b-2^b)
$$
words. Only $(a,b)=(2,2)$ or $(3,1)$ up to exchange reaches 35. They give 50 and 38 words respectively. The first type has $15\cdot3^4\cdot3=3645$ choices, the second $15\cdot3^4\cdot4=4860$. Each type is a single orbit under permutations of the inputs and independent permutations within inputs. Split on the largest coverage in the cover, fix the first candidate of that type and retain all other compatible candidates of at most that coverage. Only permutations stabilizing the fixed candidate are subsequently used.

## Replay

Run `sh verify_all.sh` in the parent directory with a C++17 compiler. The default run requires completion of all 7,042 diagrams. There is no node or time limit. For independent subdivision the compiled program accepts `workers first end` for a half-open range of diagram indices. Partial ranges are explicitly marked. Each output line records the index, repeated-ray count, number of candidates, completion flag, node count, surviving covers, visits for remaining budgets zero through nine, terminal geometry tests and final number of stored permutations. A surviving abstract cover fails the verifier even if it might be unrealizable.

The control uses the nine mask triples from [Cabello's construction](../../round43/controls/cabello.json). Each blocks 50 words, each pair is compatible, all nine prefixes pass the geometry tests and the union covers all 243 words.

| Repeated Alice rays | Diagrams | Search nodes | Terminal tests |
|---:|---:|---:|---:|
| 0 | 3,004 | 495,869,983 | 134,349 |
| 1 | 2,878 | 19,707,352 | 1,012 |
| 2 | 986 | 912,373 | 5 |
| 3 | 161 | 44,893 | 0 |
| 4 | 12 | 1,257 | 0 |
| 5 | 1 | 14 | 0 |
| **Total** | **7,042** | **516,535,872** | **135,366** |

No terminal test survives. The counts are diagnostics. The same selection might be tested on more than one path.
