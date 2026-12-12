# A repeated Bob ray at two or more ternary inputs

**Theorem.** Alice has five inputs and Bob at most eight. Work on the
[full refinement](../../round43/COARSE.md) on two qutrits, with arbitrary
finite measurements and any state. Combine parallel directions within
each input. Suppose a Bob direction $x$ belongs to at least two inputs
of size three. Every other direction, on either side, occurs at a
single input and is perpendicular to at most two distinct opposite
directions. Then the quantum support has a deterministic response.

This proof covers unbounded multiplicity and degree of $x$ within
those input counts. [The other Bob argument](../onebob/PROOF.md)
handles at most one actual triple containing $x$ when its degree is
at least three. Lower degrees were covered by
[Round 47](../../round47/copies/eight/PROOF.md).

## Geometry and choice of Alice lists

After the [small-rank reduction](../../round45/bounds/PROOF.md#reduction-to-a-finite-cover)
use vectors with rank-one sums $I$ on Alice and $G>0$ on Bob. Join
orthogonal directions across the two parties. A word picks one Alice
slot per input and hits the union of their Bob neighbours. Assume for
contradiction that every word hits every slot of some Bob input.
Two distinct directions cannot have two distinct common neighbours.

Call an actual Bob triple containing $x$ a marked triple. Let their
number be $r\ge2$. Their other $2r$ directions are private. They
are all distinct and coplanar, since $G^{-1/2}$ turns these triples
into orthonormal bases with a common axis. An Alice ray hitting two
private directions would hit all $2r$, which is impossible.

Choose three Alice directions per input. First maximize the total
number avoiding $x$, meaning that their inner product with $x$ is
nonzero. Subject to this minimize the number of pairs of selected
Alice rays sharing an ordinary Bob neighbour, where ordinary excludes
$x$. Use the first rule at all stages. The second is needed only for
the extra-answer check. Temporarily pad every Alice ray to degree two
using new, distinct dummy Bob leaves. They never need to be used in
an actual cover. Keep this padding fixed through changes of selection.

Write $k_i$ for the number avoiding $x$ at input $i$. Every $k_i$
is positive. If $k_i<3$ we have kept **all** the rays avoiding $x$
at this input. Their span contains $x$, by applying the Alice sum
to $x$. Hence a sole such ray is parallel to $x$ and at most one
$k_i$ equals one. Any Bob column hit by both retained rays at a
$k_i=2$ input is perpendicular to $x$. With $k_j=1$ elsewhere the
same column would have a third neighbour, impossible.

Let $d=\sum_i(3-k_i)$. If $d=0$, inputs containing $x$ cannot block
any selected word. On the other Bob inputs the [chain bound](../../round46/sparse/PROOF.md#chain-argument)
forces three ten-cycles, saturating all fifteen Alice positions.
The witness uses five complete Bob triples. No extra Alice answer
is possible. Choose one such answer and use the chain bound on the
other four Alice triples against those five Bob inputs. The extra
answer misses the saturated columns. Outside Bob inputs can always
respond since the other four selected answers have no spare incidences
and the extra answer hits at most two directions. With complete
triples the [three-cycle loss checks](../../round47/copies/five/PROOF.md#the-three-cycle-case)
give the contradiction.

## Degrees one and two on the selection

If $1\le d\le2$, the quotient graph on this selection obeys precisely
the degree hypothesis of the [Round 47 Bob enumeration](../../round47/copies/eight/PROOF.md#search-split).
Here is why its use is valid even if additional Alice answers bring
the full degree above two. Set $x$ at all of its inputs and delete its
$d$ neighbours. At least one exceptional cycle must remain, avoiding
$x$. An exceptional cycle has length one modulo three and uses at
least five vertices per side. Alternatively keep $x$ once in a marked
triple, removing its other occurrences. There are $r-1$ binary groups,
so at least $4-r$ exceptional cycles are needed. Thus the one-cycle
case needs at least three marked triples. These arguments concern
only the selected graph. The two search passes of
[whole.cpp](../../round47/copies/eight/whole.cpp) use the private
plane condition throughout. The result consists of 1,463 and 576
covers, respectively, allowing all sizes for ordinary Bob inputs.

[low.py](low.py) retains the full padded graph on the selection.
It also records when the words avoiding $x$ have all been covered.
We make no appeal to the old argument about **extra** Alice rays,
since those rays can now have $x$ as a neighbour regardless of $d$.

## Three to six neighbours on the selection

These are the seven rows of the following table. The first pass
[hub.cpp](hub.cpp) allows only Bob triples. Keep each marked triple.
At larger Bob inputs omit $x$, if present. At inputs without $x$
choose a triple including a column nonorthogonal to $x$, possible by
spanning. These reductions can only increase blocking. We allow the
full original column universe when recording incidences.

| Sorted $k_i$ | Colourings | Cover leaves |
|---|---:|---:|
| 12222 | 7,448 | 709,787 |
| 12223 | 98,753 | 667,486 |
| 12233 | 625,060 | 409,741 |
| 12333 | 2,127,496 | 152,862 |
| 22222 | 11,048 | 526,976 |
| 22223 | 181,979 | 222,119 |
| 22233 | 1,581,658 | 55,247 |

First place only Alice slots avoiding $x$. Each has two ordinary
neighbours after padding. Thus the graph on these slots with their
Bob neighbours consists of cycles and paths with Bob endpoints.
Encode a component by its Alice length, negative for paths. Cycles
have at least three Alice vertices. Enumerate multisets of components,
colouring the Alice vertices by input with the specified counts.
Use rotations and reversals of cycles, path reversals, sorting of
equal components and permutations of inputs preserving the counts
and preceding components up to symmetry. A lexicographically least
representative of each orbit passes these tests.

If these components have $b$ exceptional cycles, reserve at least
$\max(2,3-b)$ Bob inputs for marked triples. Indeed, deleting all
occurrences of $x$ leaves $r$ binary groups, so $b\ge3-r$ by the
chain bound. Each selected neighbour of $x$ has only one remaining
incidence and cannot be on a cycle after deletion.

First cover the words avoiding $x$. Follow an actual cover by choosing
an input blocking the current word. This input cannot contain $x$.
Its chosen triple includes a column nonorthogonal to $x$, so cannot
consist solely of the forced perpendicular columns identified above.
At each step branch over all eligible triples of a smallest remaining
hit set. Delete the words covered and erase those columns from all
other sets. A set reduced below three prevents completion.

Now add the other $d$ Alice answers one at a time. Each hits $x$ and
either a still available ordinary leaf or a fresh position. No two
of these answers may use the same ordinary position, by uniqueness
of a common perpendicular. At an input with two such answers they
can be ordered by the ordinary position, assigning fresh positions
last. For each newly introduced word first check the already chosen
groups. If still uncovered, it needs two unused columns at least.
When there are fewer than two before adding the new incidence, that
incidence must either complete an old group or supply a second unused
column. If no new group is available it must complete an old group.

Every residual word at this stage hits $x$. Recurse on its remaining
ordinary columns, branching over pairs for marked triples and triples
for other groups. Private columns chosen at any steps may have no
common Alice neighbour. The future Alice answers each use at most
one ordinary column, so this test is permanent. Ordinary groups
must leave space for any further required marked triples, which
may go unused if the recursion finishes early. An actual cover can
follow these choices, including when a larger input originally had
$x$ as an extra answer. It is used only after all words avoiding $x$
are covered.

## Restoring Bob measurements

The 2,744,218 leaves give 535,428 distinct labelled incidence graphs
before Bob input assignment. [reduce.cpp](reduce.cpp) keeps 81,487
representatives. Its [key](canon.hpp) is the marked simple graph on
the fifteen Alice slots. An edge records a shared ordinary column,
a vertex flag records adjacency to $x$, and consecutive triples retain
the input groups. All other ordinary incidences are singleton leaves
to degree two. Therefore equality of keys explicitly gives an
isomorphism of padded graphs. Partition refinement, individualization
and skipping interchangeable twins only choose a labelling.

[lift.hpp](lift.hpp) now covers the 243 words on each representative
with **all** group sizes. The pivot prioritizes words avoiding $x$.
Try every subset of size at least three of the remaining hit set.
A group including $x$ must be a marked triple in this search.
Remove used positions other than $x$, which can be reused without
limit. All the earlier necessary tests still hold. This gives 281,910
covers. A whole group containing $x$ and three or more other columns
is represented by those other columns, and can be chosen only after
all words avoiding $x$ are covered. We remember this point in each
cover for restoring possible copies. The same convention holds in
the small-degree branch.

## All additional Alice answers

[extras.cpp](extras.cpp) starts with the padded graph and one of
these covers, temporarily omitting the optional copies of $x$.
Test an extra Alice ray $y$ at each input. At $k_i<3$ it must hit
$x$. At $k_i=3$ both options are possible. Besides a possible
hit on $x$, each of its two incidences uses an ordinary position
with one selected neighbour or a fresh position. Try all such choices
except a shared pair already incident to one selected ray or a pair
of private columns. In particular there is no degree cap on $x$.

Two necessary tests are used.

* Whenever $y$ can replace a selected ray of the same status relative
  to $x$, try **every** such replacement. The ordinary pair count
  cannot decrease by the choice of selection. Its padded graph must
  occur among the enumerated keys for this degree range. Isolated
  Bob positions drop out. An extra neighbour of $x$ in a group with
  $k_i=3$ has no such replacement, so this test does not apply to it.
* For a word with $y$ and the other four original selections, a
  remaining obstruction must use a new Bob input if the recorded
  ones do not already block it. Search the residual hit sets for a
  disjoint cover by triples allowing reuse of $x$, within the budget
  of eight. True private pairs still cannot share a selected neighbour.
  Omitting optional copies on recorded inputs and allowing triples
  instead of larger new inputs both relax this test.

A candidate list thereby includes every possible extra direction by
its two hit positions, with fresh positions still anonymous. There is
no bound on how many actual outcomes have the same description.

## Testing simultaneous enlargements

[enlarge.py](enlarge.py) first allows **all** candidate Alice answers
on each input simultaneously. If using only the hit on $x$ already
blocks every word with the other four selected inputs, also allow this
weaker answer. Add $x$ to every Bob group where it could be restored,
using a null effect when absent. Project the Alice hit sets onto the
retained Bob positions and merge any answer into a less constrained
one at its input. This is valid by adding positive effects. A direct
test of **all words on the resulting lists** determines whether the
enlarged predicate still lacks a classical response.

This succeeds on 282,303 of 283,949 covers and gives 18,976 keys.
For the other 1,646 covers return to the actual candidate lists,
without the weaker answer just introduced. Enumerate every subset
of optional restorations. A candidate is represented by its original
hits and its remaining capacity for fresh positions, up to two.
An original selected answer has no fresh capacity. During the recursion
record the whole Bob groups already chosen and the remaining candidate
lists. Always include $x$ in the projection used to compare candidates,
even if no recorded group needs it yet.

If all enlarged words are covered, a quantum test is ready. Otherwise
take an uncovered word on the projected lists. A projected answer can
be absent in the full measurement only if no original selected answer
has that projection. Branch on each such possible absence by deleting
all candidates with that projection at this input. If all its answers
occur, choose witnesses for them. The word must hit a new Bob group.
For every projected choice take the union of unused original columns
it could hit over all its witnesses. Add $x$ if hit, and allow as many
new anonymous columns as the sum over the word of the largest remaining
fresh capacities. Try every subset of the old possibilities and every
such anonymous count giving at least three columns. New anonymous
columns can be labelled in order of appearance. Expand each candidate
by all subsets of them within its capacity, debiting that capacity.
This includes the actual new input and all actual refinements of the
candidate lists. Extra choices and possible coincidences of fresh
positions are harmless. No incidence test on these additional groups
is needed.

Every branch either deletes candidates or adds a whole input. Stop
at eight Bob inputs. The number of anonymous positions already named
is determined by the recorded groups. Equal groups and candidate
lists therefore give identical subproblems. There are 51,787 visited
states and 18,063 terminal games, giving 693 keys, 335 additional.

## Quantum check and replay

For smaller certificates the code drops a Bob input or a forbidden
cell only when all words remain blocked. Identical masks within a
measurement can be merged. A perfect realization of the original
obstruction would still give a perfect realization after all these
operations, including the use of null effects for unrealized choices.

The resulting 19,311 keys have 5,852 joint and 13,459 conditional
[integer loss proofs](../../round44/loss.py). The least certified sum
of forbidden probabilities is $571/200000000$ on these auxiliary
games. The proof uses only strict positivity, with no uniform
quantitative claim for the original predicates.

Run `python3 -B verify.py --workers 24` with Python 3.9+ and a C++17
compiler. The full replay regenerates both projection lists including
the earlier one-cycle search. `--quick` substitutes [archived graphs](graphs.txt.gz)
and [Round 47 projections](../../round47/copies/eight/one.txt) for
the two large first passes. Both modes regenerate the full Bob covers,
the simultaneous enlargements and every key, then check [the archive](loss.jsonl.gz)
with exact arithmetic. Optional discovery uses `--export PATH` and the
[Round 47 proposal script](../../round47/heavy/propose.py) with the
[Round 44 dependencies](../../round44/requirements.txt).
