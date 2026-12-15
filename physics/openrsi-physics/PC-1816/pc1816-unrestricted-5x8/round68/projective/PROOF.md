# How many Bob inputs can share Alice rays?

**Theorem.** Consider projective measurements on a maximally entangled pair of qutrits with five inputs on Alice and eight on Bob. Refine to bases and express the rays in a common space using the transpose and unitary of the state. If there is no deterministic response, at least three distinct Bob inputs each contain at least one Alice ray. At least two Bob inputs each contain **at most one** Alice ray. Equivalently, if $n_i$ counts the Bob bases containing exactly $i$ Alice rays, then
$$
 n_0\le5,\qquad n_2+n_3\le6.
$$

[Round 67](../../round67/proj/PROOF.md) already requires at least three different shared rays, including two nonorthogonal pairs. Those rays could in principle be concentrated in two Bob bases, for instance with two orthogonal rays in the first and a third ray nonorthogonal to both in the second. The first calculation excludes every such concentration. A second search rules out seven or more Bob bases containing at least two Alice rays apiece. In addition, **at most three Bob bases can be complete copies of Alice bases**. A Bob basis assembled from three different Alice inputs contributes to $n_3$ but does not count as a copy. The projective 5×8 case remains open. All three results assume maximal entanglement.

## Fix the two Bob inputs containing Alice rays

A deterministic response on a refinement would also work for the original projective measurements. A word is one Alice selection at each input. A Bob basis blocks a word when every one of its axes is perpendicular to some selection. All 243 words must be blocked, since otherwise we can choose legal Bob answers independently. By [Round 56](../../round56/seven/PROOF.md), deleting any Bob basis must destroy coverage. Every basis therefore blocks some words, and no two can have identical lists of blocked words.

One Bob basis alone cannot contain two nonorthogonal shared rays. Suppose there are exactly two Bob bases containing Alice rays and refer to them as the first two, ordering them by decreasing number of blocked words and breaking ties by their sorted neighbor masks. A disjoint basis has at most one perpendicular pair with each Alice basis. Indeed two zeros in one row or column of the unitary transition matrix give a common axis. Two zeros in different rows and columns leave those rows overlapping in at most one coordinate, forcing another zero by orthogonality. If $a,b,c$ Alice inputs hit the respective three axes of a disjoint basis, $a+b+c\le5$ and the blocked word count is
$$
 3^{5-a-b-c}(3^a-2^a)(3^b-2^b)(3^c-2^c)\le25.
$$
If any count is zero the product vanishes. Otherwise the possible sorted triples are $(1,1,1),(1,1,2),(1,1,3),(1,2,2)$, giving $9,15,19,25$ words. Thus the first two bases must together cover **at least 93** words.

We use [Round 58](../../round58/pin/PROOF.md) for distinctness of the fifteen Alice rays. Record their five triangles and all perpendicularities between different triangles incident with a shared Alice ray. By [Round 59](../../round59/cross/PROOF.md) at least one such edge is recorded. Other perpendicularities can remain unknown. These diagrams are among the 3,003 nonempty fifteen-vertex diagrams from the [Round 56 enumeration](../../round56/seven/PROOF.md#generating-alice-diagrams), because disjoint bases have at most one edge between them and two distinct rays have only one common perpendicular direction.

The [checker](check.cpp) enumerates a Bob basis as three masks of its complete Alice neighborhoods, using the [one-basis rule](../../round67/proj/PROOF.md#testing-an-exact-shared-set). The two fixed Bob bases are taken from the patterns sharing Alice rays. Each shared axis has a mask equal to the recorded neighborhood of its matching Alice vertex. A mask matching that neighborhood identifies the vertex uniquely even if other edges are unknown, since it includes the two companions in the vertex's basis. By hypothesis **all** shared axes must occur in these two Bob patterns. Their union of shared vertices must therefore meet every recorded cross edge, contain at least three vertices and have at least two nonorthogonal pairs. With three vertices this last test forbids any member perpendicular to both others. With four or more it is automatic in dimension three.

The program also applies the [compatibility test](../../round56/seven/PROOF.md#relations-across-bob-inputs). Two common Alice neighbors identify an axis uniquely and force its entire mask to match. The complementary directions in distinct Bob bases with that axis can have a common Alice neighbor only if the neighbor is the axis itself. Otherwise there are two distinct common perpendiculars.

## Reducing the list of pairs

Give each Alice answer the six-bit label of its joint zeros across the ordered pair of Bob bases. After permuting each Bob basis independently, sort the three labels per Alice input, then sort the five resulting triples. Minimize this sequence over the $6^2$ choices of the two permutations. Equal codes mean that the six-column tables are related by Alice input permutations, Alice answer permutations within inputs and Bob answer permutations within each of the two bases.

Crucially this table also recovers the **whole recorded Alice diagram**. With respect to one Bob basis, an Alice ray hitting two slots must be parallel to the remaining slot. This detects every shared Alice ray because there are just two Bob inputs with any sharing. For each detected vertex, the column of the parallel slot lists exactly its perpendicular Alice neighbors. Together with the five triangles this is all the recorded data. Thus the permutation relating equal codes preserves the diagram and any completion with six disjoint bases transfers to the chosen representative. No symmetry of an unknown geometric realization is needed.

## Completing the remaining six bases

For each representative retain the exact list of words missed by both inputs. Search for six disjoint patterns compatible with both fixed inputs and with each other. This step uses the earlier [integer gain bounds](../../round56/seven/PROOF.md#exact-weighted-cover-search) and [partial-diagram geometry tests](../../round67/proj/PROOF.md#cover-search-and-replay). A missing Alice edge can certify positive overlap only when at least one endpoint has been matched to a Bob axis. All required incidences of the six disjoint patterns are recorded in their masks.

For clarity, the bound with $k$ remaining inputs assigns positive integer weights to words still uncovered. If their total is $T$, one member with maximum gain $z$ must have $kz\ge T$. The others must have gains from $\max(1,T-(k-1)z)$ to $z$, with an equal gain taking a larger index than the first maximum. The list may be repriced after applying those restrictions. Initialization with unit frequencies and ordinary base-three word order is just a heuristic. With three inputs left the first must cover at least one third of the words, another at least half the remainder, and the last all outstanding words. The shorter covers are tested too. There is no budget cutoff or symmetry pruning within this final search.

Run `sh round68/projective/verify.sh` with a C++17 compiler supporting 128-bit unsigned integers, such as Clang or GCC. The script extracts the earlier routines from [Round 67](../../round67/proj/check.cpp) and its [underlying source](../../review/progress60/unfinished/batchp.cpp), without either driver. It uses no earlier search logs or unfinished results. The original nine Cabello masks provide a positive control. The first calculation gives

| Stage | Count |
|---|---:|
| Nonempty fifteen-vertex diagrams | 3,003 |
| Diagrams reaching the six-input search | 522 |
| Pairs after the initial tests | 610,898 |
| Representatives entering the search | 11,018 |
| Search nodes | 1,503,068 |
| Terminal cover tests | 6,192 |
| Surviving covers | 0 |

The numbers of nodes and terminal tests are diagnostics. The checker fails on any surviving cover.

## Deferring the choice of a basis with fewer shared axes

For the second calculation suppose at least seven Bob inputs each contain at least two Alice rays. Call the corresponding patterns group $H$. All remaining candidates belong to group $L$, containing zero or one Alice ray. At most one member of $L$ may occur in this cover.

The [second verifier](deferred.cpp) uses the same diagrams and candidate generation. For each diagram it records all group $H$ candidates passing the single-candidate geometry test. Fewer than seven cannot suffice since no input can be redundant. For each Alice word it stores a bit set of its possible blockers in $H$. It also stores the candidates compatible with each member of $H$ by the common-neighbor test. The program checks the capacity of these bit sets.

The search works directly on the 243 words. It keeps the already chosen $H$ candidates, the $H$ candidates still available, and any words still to process. Its additional state is either empty, with the choice of using $L$ still free, or a list of all remaining group $L$ candidates that can cover the words assigned to $L$. A candidate can remain on that list after becoming incompatible with a later choice from $H$, but compatibility with every chosen member of $H$ is required before acceptance.

Choose an outstanding word with fewest available blockers in $H$. There are two exhaustive cases for a completion.

1. Some available $H$ candidate in the completion blocks this word. Try the first such candidate in index order. Remove its covered words and intersect the available list with the candidates compatible with it, excluding itself and previously tried blockers of this word.
2. No available $H$ candidate in the completion blocks the word. Remove all those blockers from the available list. The word now requires the unique $L$ member, which may already be required by earlier words. Remove this one word and intersect the $L$ list with its blockers compatible with the current selection, starting from all of $L$ if needed. Recurse if that list remains nonempty.

Each branch removes at least one word. No branch can use more than eight inputs, counting one for a nonempty deferred list. At seven chosen $H$ inputs the second case is handled by testing whether a single allowed $L$ candidate covers the full remainder. When no words remain, check the chosen $H$ patterns alone if nothing is deferred, or with every surviving $L$ choice otherwise. All these terminal checks use the same exact geometry test. The proof does not require that a physically possible measurement is determined uniquely by its mask.

Of the 3,003 diagrams, 2,915 entered this recursion. It visited **1,083,122 nodes** and checked **199,558 terminal covers**. None survived. Deferring the choice avoids making a separate search for each of the potentially thousands of $L$ candidates in a diagram.

## Complete copies require private cross edges

Suppose some Bob basis is a copy of the Alice basis on input $x$. By irredundancy, choose a word that this copy alone blocks. Write $p$ for its answer at $x$. This answer hits the two companion slots in the copy. A different Alice input must provide an answer $q$ perpendicular to $p$ to hit the remaining slot.

Any Bob basis containing either $p$ or $q$ blocks the word. Indeed the other endpoint hits that slot, while its two companions are hit by the endpoint itself. Therefore $p$ occurs on no other Bob input, $q$ occurs on no Bob input, and the Alice input of $q$ cannot have a copy. In particular every copied basis requires such a cross edge to an uncopied input. This also rules out copying all five bases.

With four copies there is only one uncopied Alice input. It must have exactly one cross edge to each copied basis, by the disjoint basis rule. All four edges are recorded since their endpoints in the copies are shared. **Neither endpoint of any of the four edges can occur in an additional Bob basis.** This does not require the four endpoints on the uncopied side to be distinct.

The [third verifier](copies.cpp) tries each choice of four copies on the same diagrams. The exact neighborhood masks determine the copied patterns uniquely. It requires all four edges, deletes the words covered by the copies, and keeps only candidates compatible with the copies, covering at least one remaining word and obeying the endpoint restriction. It runs the same integer cover search with four places remaining. The 5,842 choices reaching that search give 27,248 nodes and no terminal covers.

## Remaining cases

The inequalities allow, for example, three Bob bases sharing exactly one axis each and five disjoint Bob bases. Attempts to allow a third input in the first search and a second deferred basis in the second search reached exploratory cutoffs. A search with three complete copies also reached its exploration limit. These incomplete calculations are independent of the three proofs.
