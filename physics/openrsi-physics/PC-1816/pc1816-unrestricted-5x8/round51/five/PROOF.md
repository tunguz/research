# Five projective inputs against five at maximal entanglement

**Theorem.** With two maximally entangled qutrits and projective measurements on both sides, five inputs against five always have a deterministic response in the support. The bases may be complex. The result leaves arbitrary POVMs and general shared states open.

Refine projective answers into orthonormal bases, and use the conjugation and unitary associated with the maximally entangled state to identify the spaces. Joint zeros are exactly perpendicularities. Any deterministic response on this refinement also works on the original support. An Alice word selects one ray from each of her five bases. A Bob basis blocks it when each of its three answers is perpendicular to at least one selected ray. If there is no deterministic response then the five Bob inputs cover all $3^5=243$ words.

## Preliminary reductions

We may take the five Alice bases to be distinct. If two bases coincide, keeping one copy preserves the absence of a response, since a response extends by copying the selected ray. Add arbitrary fresh bases to return to five inputs. Adding requirements cannot create a response.

No Alice ray $p$ can occur in three or more bases of a counterexample. Choose $p$ at three inputs and choose independently uniform rays $q,r$ at the other two. A blocking basis excludes the triple $p,q,r$. For their pairwise squared overlaps $a,b,c$ this requires
$$
a+b+c+2\sqrt{abc}\le 1.
$$
Indeed, assign every blocking projector to a ray it annihilates. The three positive Gram matrices contributed by the resulting sums of projectors each have one zero row and column. In each matrix replace the remaining off-diagonal pair by negative absolute values, preserving positivity. The determinant of the sum gives the inequality because each off-diagonal position has just one contributing matrix. But the expected sum is one and the expected product of absolute overlaps is at least the absolute expected cyclic product $|p^*(I/3)(I/3)p|=1/9$.

Two distinct orthonormal bases share at most one ray. If they share one, the perpendicularities across them are determined. Any additional perpendicularity between their complementary pairs in the shared ray's orthogonal plane would identify the two bases. If the bases are disjoint they have at most one perpendicularity. Two zeros in one row or column of a unitary transition matrix would give a shared ray. With two zeros in different rows and columns, those rows overlap in at most one nonzero position. Orthogonality forces no such position, so one row has at least two zeros.

Finally, the perpendicularity graph on distinct rays has no four-cycle, since two distinct rays have a unique common perpendicular ray.

## Alice graphs

[graphs.hpp](graphs.hpp) enumerates the $3^{10}$ assignments of three relations to the ten pairs of Alice bases. The relations are disjoint with no edge, disjoint with a single edge, and sharing one ray.

1. Keep a lexicographically least assignment under the 120 input permutations. Introduce one vertex for each pair sharing a ray, then new vertices for the remaining slots. Each basis contains exactly three vertices. This lists all possibilities because the same ray cannot belong to three inputs.
2. Insert the five triangles. For every disjoint pair check that it has at most the prescribed number of edges. For each prescribed single edge in order, keep an existing edge or try all possible endpoints if it is still absent. One edge can satisfy several pairs when an endpoint occurs twice. Reject any four-cycle or pair already exceeding its prescribed count. Adding edges cannot repair either failure.
3. The shared vertices at a basis are named by the other input. Name the remaining vertices in order of first use as a cross-edge endpoint. At each step try previously named vertices or the next unnamed vertex. All other choices are equivalent under local permutations. At completion keep only the least sequence of endpoint labels under input permutations preserving the original assignment, renaming the local vertices by the same rule after each permutation.

## Bob candidates

[search.cpp](search.cpp) makes a list of possible single Bob bases for each retained graph. For each Bob answer its mask lists every perpendicular Alice vertex, counting a repeated ray once. A candidate is the triple of masks.

* Choose the subset of Bob's axes that belong to the Alice list. Require them to be mutually perpendicular. Add the other axes as new vertices. Insert the triangle for this Bob basis.
* Every Alice input sharing an axis with this basis now has all its incidences determined. For each disjoint Alice input already hitting a shared axis, there can be no more incidences by the one-zero rule.
* At each remaining input try no edge or one edge to a new axis. An edge uses every input containing its Alice endpoint. Require all those inputs to be still available, and process them together. The four-cycle test applies initially and after each edge. An edge creates a four-cycle exactly if there was already a path of length three between its endpoints.
* Permute fresh axes into nondecreasing mask order. Keep candidates covering a nonempty set of words. To compute coverage, first tabulate for each mask the words selecting any of its vertices. The blocked words are the intersection of the three tables.

The search also tests a necessary condition between any two candidates in a cover. If two answer masks contain two common distinct Alice vertices, the two Bob rays coincide. They must therefore have identical masks. No other restrictions on repetition or orthogonality across Bob inputs are needed.

## Complete cover test

At each step let $w$ denote the remaining word count and $k$ the number of Bob inputs still available. Among the members of a proposed completion, take one covering the most remaining words, say $t$. Then $t\ge\lceil w/k\rceil$. The next such count cannot exceed $t$, since removing words only decreases the possible contributions of the remaining members. The search tries all candidates in these bounds consistent with the previous masks. It also admits a cover finishing early. A successful cover of size at most five would therefore be found.

Bob bases disjoint from the whole Alice list are generated only if the required contribution is at most 25. Indeed, there is at most one hit per Alice input. If $c_i$ inputs target Bob answer $i$, the count is $3^{5-\sum c_i}\prod_i(3^{c_i}-2^{c_i})$. Its maximum is 25 for $(2,2,1)$ up to permutation.

| Repeated Alice rays | Graphs | Search nodes |
|---:|---:|---:|
| 0 | 3,004 | 743,517,243 |
| 1 | 2,878 | 447,983,458 |
| 2 | 986 | 93,527,614 |
| 3 | 161 | 6,621,655 |
| 4 | 12 | 215,532 |
| 5 | 1 | 4,676 |
| **Total** | **7,042** | **1,291,870,178** |

**No five-member cover exists**, even with the listed relaxations. As a separate positive control the checker recovers the nine [Cabello masks](../../round43/controls/cabello.json) at the graph of five disjoint Alice bases with no cross edges. Each blocks 50 words, all pass the pair checks, and their union blocks all 243 words.

## Exact replay

From this directory run the following command with a C++17 compiler and thread support. The default is eight workers. Each graph is checked independently. No floating-point arithmetic or external certificates are used.

```sh
WORKERS=8 ./verify.sh
```
