# Four projective inputs against eight at maximal entanglement

**Theorem.** On a maximally entangled pair of complex qutrits with projective measurements on both sides, four inputs against eight or fewer always admit a deterministic response in the support. Equivalently a perfect nonclassical game of this kind with four Alice inputs requires at least nine Bob inputs.

The search through seven is independent of the eight-input extension. The proof does not impose real coordinates, distinct Bob rays across settings, or a prescribed family of bases. It leaves nine and more Bob inputs and the general state and measurement problem open.

## Orthogonality graphs

Refine each projective measurement into a complete orthonormal basis, then identify the two spaces by the conjugation and unitary associated to the maximally entangled state. A joint zero is exactly perpendicularity. A classical response in this refinement remains one after merging outcomes.

Alice cannot repeat a ray across her four bases in a counterexample. Here is the short argument from the [single shared ray test](../../round5/rigidity4/REPORT.md). Choose that ray $p$ twice and independently choose uniform rays $q,r$ from the other two inputs. Were every word blocked, the three distinct slots $p,q,r$ would be excludable. Thus their squared overlaps $a,b,c$ satisfy $a+b+c+2\sqrt{abc}\le1$ by the [triple inequality](../geometry/PROOF.md). Alternatively, assign each blocking effect to a ray it annihilates. Its Gram contribution on the three rays has one row and column zero. After summing effects assigned to each ray there are three such positive matrices. Replacing the only off-diagonal pair of each by negative absolute values preserves positivity, so the determinant of the resulting sum gives the inequality. But the expected sum $a+b+c$ is one, and the expected product of absolute overlaps is at least the absolute expected cyclic product, $|p^*(I/3)(I/3)p|=1/9$.

On distinct rays the undirected perpendicularity graph has no four-cycle. Two distinct rays have only one common perpendicular ray. Moreover two orthonormal triples with no shared ray have at most one perpendicularity across them. Two zeros in one row or column of the change of basis matrix force a shared ray. If two zeros occur in different rows and different columns, those rows overlap on at most one nonzero position, hence on none by unitarity. This forces a row with at least two zeros.

[bgraphs51.hpp](bgraphs51.hpp) takes Alice's four disjoint triangles and tries no edge or one edge at each of the six pairs of inputs. At each input order its three ray labels by first use. The search discards four-cycles and retains representatives after permuting the four inputs and reordering labels. This yields **62 graphs**, including any realizable graph. Further nonrealizable graphs are harmless.

## A complete list of potential Bob patterns

In [projective.cpp](projective.cpp), each Bob answer is described by the 12-bit set of Alice rays it annihilates. A pattern is the sorted triple of these masks. A word is blocked if it meets all three masks.

* Choose the subset of Bob's three rays coinciding with Alice rays. These must be mutually perpendicular. Their masks are given by the Alice graph.
* Add the other Bob rays as new vertices, and insert the edges of Bob's basis. Against an Alice basis sharing a ray, all perpendicularities are now known. Indeed if a further perpendicularity occurred within the complementary two-space, the bases would share both remaining rays. Against every disjoint basis the preceding one-zero rule applies. Try every possible new single edge or none, keeping the one-zero limit.
* Test the extended graph for four-cycles. Discard patterns covering no word, and keep a single copy of identical patterns. This preserves an inclusion-minimal cover if a cover exists. The raw enumeration permits coinciding entire bases.

For two **different** retained patterns, test whether two of their masks have two or more common Alice neighbours. This forces the same Bob ray and hence identical masks for that pair of answers. At most one such coincidence is possible since sharing two rays identifies an entire orthonormal basis. A mask equal to an Alice vertex's neighbourhood identifies that Alice vertex by the same reasoning.

If no shared Bob ray is forced and equal singleton masks leave one possible, retain the pair without further testing. Otherwise all identifications are determined. Insert the two triangles and their edges against Alice, with vertices merged as determined, and reject any four-cycle. Edges between Bob rays that the data do not specify are left out. This pair test cannot discard realizable distinct patterns.

## Exhaustive cover search and exact quantum checks

The search tracks 81 Alice words. Suppose $w$ are uncovered and at most $k$ Bob inputs remain. Some input in a completion must cover at least $\lceil w/k\rceil$ remaining words. Try each such input, removing it from later branches and retaining only compatible candidates in its own branch. A candidate covering all remaining words ends its branch, since any larger cover using it would be redundant. Emit only covers in which each member has a word covered by no other member.

[check_projective.py](check_projective.py) checks each emitted cover against all Alice words using its own masks. For eight settings it uses the [Round 47 relabeller](../../round47/heavy/keys.py) to group equal predicates under input and answer permutations. Every candidate key is obtained by an actual permutation. Failing to merge two isomorphic keys would only create an extra certificate obligation.

| Maximum Bob count | Search nodes | Minimal covers of exactly this size | Keys of this size |
|---:|---:|---:|---:|
| 6 or fewer | included in next row | 0 | 0 |
| 7 | 1,191,971 | 117 | 117 |
| 8 | 58,641,485 | 210,702 | 43,209 |

A proposed perfect strategy would have to realize all zeros of one of these predicates. For every key the [Round 44 integer checker](../../round44/loss.py) verifies a [strictly positive lower bound](../../round44/PHASES.md) on the sum of forbidden probabilities, via a joint or conditional Gram matrix. Every required key must appear exactly once. For seven inputs the archive contains 111 joint and 6 conditional certificates. For eight inputs the [archive](covers8.jsonl.gz) contains 26,567 joint and 16,642 conditional certificates. This final check only uses forbidden entries. It permits arbitrary shared states and measurements, although reducing to these keys used the projective and maximal-entanglement hypotheses.

## Reproduction

From this directory, run either command with Python 3.9 or later and a C++17 compiler with 128-bit integers such as clang++ or g++.

```sh
./projective.sh 7
./projective.sh 8
```

The first command uses only [the seven-input archive](covers7.jsonl.gz). The second independently enumerates all covers of size at most eight and checks both archives. No numerical optimizer or SAT library is used in verification.

Optional regeneration from the project root uses the [Round 50 discovery engine](../../round50/discovery/README.md). The following example uses a fresh scratch directory. Substitute 7 for 8 to regenerate the short proof separately. The certificate order and multipliers may vary.

```sh
scratch=$(mktemp -d)
n=8
c++ -std=c++17 -O3 round51/frames/projective.cpp -o "$scratch/search"
"$scratch/search" "$n" > "$scratch/covers"
python3 -B round51/frames/check_projective.py "$n" "$scratch/covers" --keys-output "$scratch/keys.json"
python3 -B round50/discovery/propose_fast.py "$scratch/loss.jsonl" "$scratch/keys.json" 4
gzip -nc "$scratch/loss.jsonl" > "$scratch/covers$n.jsonl.gz"
```
