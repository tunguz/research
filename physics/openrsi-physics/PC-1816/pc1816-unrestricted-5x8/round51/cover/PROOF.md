# Four orthonormal bases against four arbitrary POVMs

**Theorem.** On four inputs each, suppose one party can select three
rank-one answers at each input whose normalized steered rays form an
orthonormal basis. There is a deterministic response, for any finite
POVMs of the other party. In particular this excludes **every 4×4
game at maximal entanglement with projective measurements on one side**.
Projectors of higher rank may first be split along orthonormal bases.

The condition concerns the steered rays, after the state has acted. A
projective measurement alone need not have this property away from
maximal entanglement. For a mixed strategy it suffices that one pure
component has the property, since a positive probability on a component
is positive for the mixture. Classical responses also lift through
refining outcomes and restricting to a sublist.

## Reductions

Call the party with four selected triples Alice. On Bob's side the
relevant probabilities have the same support as $a^*M a$ for unit
vectors $a$ in the four bases and effects $M$ in his measurements.
This is also the support obtained with a maximally entangled pair
and Alice measuring the conjugate bases. Use that realization for
the rest of the proof.

Split Bob's effects into positive multiples of rank-one projectors.
Within each input, remove linear dependencies of those projectors
over the reals by adjusting the positive weights along a dependence
until a weight vanishes. Both signs occur by taking traces. The sum
stays equal to the identity. A deterministic response after deletions
would already have worked before them. Thus one may assume each input
has three to nine distinct directions. **At most four** can lie in
any fixed complex plane, since the real dimension of the Hermitian
matrices supported there is four.

Neither party can repeat a direction across inputs. Otherwise fix that
direction at both and apply the [two-free-input test](../pair/PROOF.md)
at coincidence, exchanging the parties if necessary. Its necessary
condition $8g^2\le (1-g)^2$ fails at $g=1/3$. This step uses four
inputs on **both** sides.

## Finite description

Number the selected rays 0 to 11, grouped in triples. Let $G[i]$ be
the set of the other selected rays perpendicular to ray $i$. This
graph notation is local to this proof. Two distinct rays have exactly
one common perpendicular direction, so two neighbourhoods cannot
have two common vertices.

There is at most one edge between any two triples. Two edges using a
single endpoint identify a repeated ray. For two edges using distinct
endpoints, two orthogonal rows in the basis change matrix have at most
one common nonzero column. They must have none, so at least one row
has a single nonzero entry, again identifying a repeat.

The [graph generator](../frames/bgraphs51.hpp) starts with the four
triangles and chooses no edge or one edge for each of the six input
pairs. Within an input, assign labels to new endpoints in order of
first use. Reject two common neighbours and minimize under input
permutations, numbering endpoints again after each permutation. There
are 62 cases. All that is needed is that these include representatives
of every possible graph. Some may have no geometric realization.
[audit.cpp](audit.cpp) expands the orbits and compares with all one
million labelled possibilities. The sets agree on exactly 493,102
graphs without four-cycles.

Record a Bob ray by its **mask** $S$, the set of selected rays that
it annihilates. We use the following properties.

1. For every $i$, either $S=G[i]$ or $|S\cap G[i]|\le1$. Two common
   neighbours identify the Bob ray with $i$. Equality of masks also
   identifies the ray, since $G[i]$ contains two basis partners. A
   nonempty mask other than these twelve therefore has at most one
   label per triple. There are at most $4^4-1+12=267$ possibilities.
2. For distinct Bob slots, even in different inputs, the masks meet
   in at most one label. This uses the no-repeat reduction. A mask
   of size one can occur more than once.
3. In a Bob input every Alice label $i$ is missed by at least one mask,
   since the input spans. If precisely one mask misses $i$, that slot
   has mask $G[i]$. Apply the resolution of the identity to ray $i$.
4. For each pair $i,j$ count slots in this input whose masks miss
   **both**. Zero such slots forces $i\perp j$. One forces a nonzero
   inner product, because exactly one nonzero term survives in the
   resolution of $a_i^*a_j$. The test may also be applied to $i=j$.
5. At a three-slot input the rays are orthonormal, since their weighted
   column matrix times its adjoint is the identity. If a slot has mask
   $G[i]$, both other masks must contain $i$.

These are necessary conditions. The enumeration can leave unrealizable
intermediate lists in place.

## Exhaustion

A word chooses one of the three labels at each Alice input. A Bob
measurement blocks it when every mask meets the word. An input
containing an empty mask never blocks anything. At any node with
$w>0$ uncovered words and $y$ unused inputs, some next input must
block at least $\lceil w/y\rceil$ of those words. Choose one
maximizing that count. These successive maxima are nonincreasing,
since the uncovered set shrinks. We can stop as soon as coverage is
complete, so unused or redundant inputs need never be enumerated.

[cover.cpp](cover.cpp) tries all qualifying measurements by extending
a sorted multiset of masks. Adding a mask only removes words from the
intersection, so it is safe to stop a prefix below the required count.
A prefix containing four occurrences of a label cannot add a fifth,
by the plane dimension bound. At each length three through nine, apply
the complete-input conditions above. A failed test of a complete
input does not prevent trying longer prefixes. The next search keeps
all masks compatible with the chosen slots, even if their coverage
alone would have been too low at the previous step. At the first
input only, skip copies under the input and answer permutations that
preserve the graph. Permuting the labels permutes the 81 words and
carries any completion along with it.

| Bob input being chosen | Searches | Prefixes visited | Accepted choices after symmetry |
|---:|---:|---:|---:|
| 1 | 62 | 31,715,435 | 25,391 |
| 2 | 25,391 | 703,720,328 | 2,103,980 |
| 3 | 2,103,980 | 2,722,971,514 | 387,177 |
| 4 | 387,177 | 444,877 | 0 |

No branch completes coverage, including at earlier depths. A surviving
word supplies the classical response by taking any compatible answer
at each Bob input.

Run `python3 -B round51/cover/verify.py` from the project directory.
It builds the C++17 checker and launches all 62 cases, with six workers
by default. Use `--jobs 1` for a serial replay. The searches use only
integer masks and counts, with no optimizer or precomputed cover list.
