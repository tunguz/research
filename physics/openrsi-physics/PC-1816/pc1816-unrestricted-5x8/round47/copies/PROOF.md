# Four inputs and one repeated direction

**Theorem.** Suppose at most four inputs occur on one side of a two-qutrit
game, with arbitrarily many finite inputs on the other side. Use any full
rank-one refinement in the [common-marginal model](../../round43/COARSE.md)
and combine parallel summands within each input. Assume

* at most one direction, counting both sides separately, occurs on more
  than one input of its side, and
* each direction has at most two **distinct** perpendicular directions
  among all opposite inputs combined.

There is a deterministic choice of one answer per input with all selected
joint probabilities positive. This includes both orientations of the
repeated direction and any multiplicity. It rules out a perfect quantum
advantage under these conditions at every state and for arbitrary finite
POVMs. It leaves open, for example, a repeated direction itself witnessing
three distinct opposite directions.

## Retaining the true triples

A singular marginal already permits a response by the
[small-support argument](../../round45/bounds/PROOF.md#reduction-to-a-finite-cover).
In the remaining case all inputs span dimension three. There is a fixed
positive definite matrix on each side, namely the sum of the rank-one
matrices at any input on that side. Write $x$ for the repeated direction.

On **every** input retain three distinct rays, omitting $x$ whenever
there are four or more rays at that input. A response among the
retained answers suffices. The retained triples need not be complete.
However, every triple still containing $x$ **is** complete, which is
the reason to omit $x$ elsewhere. Name the two other directions in
such a triple its private directions.

If at least two triples contain $x$, the private directions are all
distinct and lie in a common plane. Indeed if their side has fixed sum
$M$, multiplying the triple by $M^{-1/2}$ gives an orthonormal basis.
All transformed private directions are perpendicular to $M^{-1/2}x$.
Undoing the transformation still gives a plane. An opposite ray
perpendicular to two private directions is then perpendicular to all
of them, contradicting the bound of two. Thus

**no opposite ray is perpendicular to two private directions**, including
two of the same triple.

## Graph constraints

Make one vertex per distinct direction on its side, with an edge across
the two sides for a perpendicular pair. This bipartite graph has maximum
degree two and no four-cycle because the common perpendicular to two
distinct rays in dimension three is unique. Use the elementary
[chain argument](../../round46/sparse/PROOF.md#chain-argument) of Round 46.
For disjoint input groups of sizes $t_i$ in such a graph and no independent
transversal, at least
$$
  3 - \sum_i\max(0,3-t_i)
$$
whole cycle components have length one modulo three. In fact a witnessing
induced graph on $k$ whole groups must have homology at face cardinality
$k-1$. Each path contributes at least a third of its size to this weight.
A cycle can save $1/3$ only in the stated residue class. In a degree-two
graph any induced cycle is already a whole component. Each such cycle
uses $5,8,11,\ldots$ vertices per side.

Call the four-input party Alice, padding her list by fresh triples with
no edges if necessary. Bob inputs with a vertex of degree zero can be
discarded, since they can always be answered. With no surviving repetition
there are at most twelve Alice vertices, too few for three exceptional
cycles. Suppose therefore that $x$ occurs in at least two remaining
inputs, and that there is no response.

1. Select $x$ at **all** its inputs. Remove these inputs and delete the
   neighbours of $x$ at the opposite inputs. This deletes at most two
   answers there, leaving nonempty disjoint groups. No transversal is
   possible. A cycle of the stated kind must survive, using no vertices
   of the removed inputs. Mark one such cycle. If Alice carries the
   repetition in $r$ inputs, then $3(4-r)\ge5$, hence $r=2$.
2. In that Alice case, omit $x$ on just one of its two inputs and keep
   the other occurrence. The graph on distinct directions is unchanged,
   with one input reduced to size two. No response remains possible.
   The graph must therefore contain at least two exceptional cycles.
3. There are at most 24 edges. With all Bob positions incident to
   some edge, the marked cycle consumes at least five extra incidences
   beyond one per position. There are at most 19 distinct Bob positions.
   Even when Bob has the repetition, $n$ retained Bob inputs require
   at least $2n+1$ positions. Thus $n\le9$. The code allows the looser
   budget 11, sufficient even if the original input count was larger.

## Exhaustive check

[enumerate.cpp](enumerate.cpp) gives each Alice vertex degree exactly
two by adding fresh degree-one dummy Bob vertices where needed. Actual
Bob input groups need never use dummies. Apart from cycles the graph is
now a disjoint union of paths with Bob endpoints. A cycle on $l$ Alice
vertices is encoded by $l>0$ and a path on $l$ by $-l$. The marked
cycle comes first. All other component sizes and types are enumerated
as a multiset. On a cycle Alice position $i$ is joined to Bob $i$ and
$i+1$ modulo $l$. On a path the final position has its own end leaf.

Alice positions are coloured by input, three per input. For an Alice
repetition the first two inputs have two private positions each and a
single common position marked `x`. None of these positions is on the
marked cycle. The enumeration uses rotations and reflections on cycles,
path reversal, permutations of identical unmarked components, and input
permutations preserving the repeated-input set. At each component the
code retains a least word under the input permutations stabilizing all
earlier components up to their individual symmetries. Identical unmarked
components are sorted. The lexicographically first full colouring in
each orbit satisfies all these tests. Bob groups are still unrestricted
at this stage. In the Bob repetition case the code now tries every
position outside the marked cycle as $x$.

Each of the 81 Alice words blocks a set of Bob positions. A cover must
have a Bob triple inside each blocked set. Pick a remaining set, giving
priority to those avoiding the repeated Bob position, and try each
triple it contains. Remove all sets already covered by that triple.
Erase its positions from the other sets except for the reusable Bob
position, if present. A remaining set of size below three prevents a
cover. If the remaining input budget is exactly the number of Bob
copies still needed for a repetition, every further triple must use
the shared Bob position. Each true cover can follow this recursion by
choosing one of its triples at each step. The recursion may stop before
using every triple. The resulting counts include duplicate search paths.

| Repetition | Alice colourings | Marked Bob choices or Alice cases | Search nodes | Cover leaves |
|---|---:|---:|---:|---:|
| Alice | 24 | 24 | 348 | 12 |
| Bob | 11,790 | 95,726 | 4,932,339 | 1,574 |

[verify.py](verify.py) reconstructs every emitted leaf, checks all 81
words, verifies the occurrence counts and finds two private directions
hit by the same opposite vertex. For an Alice repetition the offending
Bob position belongs to an actual proposed input. For a Bob repetition
each leaf already contains at least two inputs using the common position.
Thus every leaf violates the plane condition. Run `python3 -B verify.py`
in this directory with Python 3.9 or later and a C++17 compiler.
