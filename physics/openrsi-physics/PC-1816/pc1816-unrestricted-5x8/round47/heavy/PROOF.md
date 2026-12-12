# One direction with three or more forbidden partners

**Theorem.** Suppose Alice has at most five inputs, Bob any finite number,
and the parties use finite POVMs on any shared two-qutrit state. Use a
full rank-one refinement in the [common-marginal model](../../round43/COARSE.md).
Merge parallel terms within inputs. Assume each side has no direction
occurring at more than one of its inputs. If at most one direction in
the two lists combined is perpendicular to three or more opposite
directions, there is a deterministic response on the support.

The direction of large degree, if present, may be on either side. Its
degree is unrestricted. Neither the remaining measurement sizes nor the
marginal eigenvalues are prescribed. The conclusion excludes a perfect
quantum advantage under these hypotheses.

## Two cycles on whole inputs

After [the singular case](../../round45/bounds/PROOF.md#reduction-to-a-finite-cover)
we have rays $a,b$ with sums of the corresponding rank-one matrices
$I,G$ on Alice and Bob respectively, $G>0$. Joint probabilities are
$|a^\dagger b|^2$. A classical response here survives merging back into
the original answers. Each input has at least three directions. Join
perpendicular pairs. The graph has no four-cycle by uniqueness of
the common perpendicular to two distinct rays.

Degree at most two throughout was [settled in Round 46](../../round46/sparse/PROOF.md).
For at most five inputs on Alice it requires only the three ten-cycle
part of that proof, replayed in [the five-input check](../copies/five/verify.py).
Let $h$ be the unique vertex of degree at least three. Suppose no
independent transversal exists. Delete $h$ alone. A transversal in
what remains would still solve the original problem, so none exists.

By the [chain argument](../../round46/sparse/PROOF.md#chain-argument)
there is a witness consisting of $k$ whole groups after deletion, with
nonzero independence homology at face cardinality $k-1$. Let $e$ be
their total size above $3k$ **before** deletion and $t$ indicate that
the group of $h$ is included. Each path contributes weight at least a
third its size. Only cycles of length $1\bmod 3$ can save $1/3$ each.
If $b$ counts such cycles, then
$$
 b\ge3+e-t,\qquad 5b\le15+e.
$$
Each uses at least five vertices per side, since the graph is bipartite
without four-cycles. All their vertices have their full degree two.
In particular these cycles survive as isolated components in the
original graph, disjoint even from neighbours of $h$.

The inequalities give $e\le1$ and $b=2$ or $3$. Three cycles would
use fifteen Alice vertices and all five Alice groups. If $h$ is on
Bob there is at most one further Alice vertex, impossible for its
degree. If $h$ is on Alice then $t=1$, $e=1$ and the fifteen remaining
Alice positions are saturated. There are no other vertices in the
witness, since an isolated vertex precludes nonzero homology. Thus on
Bob five complete ternary inputs form the other half of the cycles.
Choose $h$ at its input. With only four Alice inputs left the cycles
cannot obstruct a response to the five Bob inputs, by the same chain
bound with no deficit. Every outside Bob input has a positive answer
against $h$ and no edge to the other Alice positions. This gives a
response after all.

Hence $b=2$, $t=1$ and $e=0$. **Every input in the witness, including
that of $h$, was ternary.** The cycles have respectively five and five,
or five and eight, vertices on each side. In particular at least four
Alice inputs are complete triples touching the cycles.

With fewer than four Alice inputs this is impossible. With four, there
are two ten-cycles. A Bob vertex $h$ has only two possible Alice
neighbours outside them. For an Alice vertex $h$, there is just one
other Alice vertex outside the cycles. Its degree bound and absence of
isolated vertices in the witness force exactly two further Bob vertices
there, both adjacent to that Alice vertex. Indeed the Bob count is a
multiple of three between ten and twelve. Restoring $h$ within this
witness leaves maximum degree at most two. The full ternary chain bound
now gives a response there. Every remaining Bob input can avoid $h$,
the only Alice position with any unused incidences. This proves the
claim for four inputs.

## Finite search with five Alice inputs

Mark the two cycles. If any Alice input is larger than three, it is
the sole input $X$ missing from the four or more groups touching the
cycles. It cannot be the input of $h$. Choose three slots there just
for the combinatorial search. When $h$ is on Bob, preserve at least
three neighbours of $h$ in total by prioritizing those neighbours in
$X$. This is always possible. A classical response on these lists would
suffice. **No quantum test is applied to an incomplete input.**

Every subfamily of whole Bob inputs covering all the selected Alice
words must include every Bob group touching either marked cycle.
Indeed, deleting $h$ if present still requires at least two cycles of
the indicated kind. The two marked cycles already use ten or thirteen
of fifteen Alice positions. There cannot be a third after deletion
since at least one Alice position is missing or unavailable for cycles
($h$ itself or one of its neighbours). Passing to a subfamily cannot
create cycles. Thus the marked cycles must persist. In the five and
eight case $h$ must be on Alice, since only two Alice positions remain.

Drop any Bob input with a slot which has no selected neighbour. When
$h$ is on Alice, call a Bob position **private to $h$** if its only
selected neighbour is $h$. Merge such positions within a Bob input,
keeping two if necessary to retain three positions. This preserves
coverage and the grouped zero constraints. In particular the complete
triples on the cycles retain their sizes. A group in which all but one
slot are adjacent to $h$ has its remaining ray proportional to $Gh$,
by applying its matrix sum to $h$. There can be only one such group,
and every group has at least one non-neighbour. After the merging at
most one slot per group is private to $h$, with one possible exception
of two.

The search budget of eight Bob groups covers any finite number.

* For $h$ on Bob, the ten cycle positions and ten remaining ordinary
  Alice incidences can reach at most $10+10-3+1=18$ different Bob
  positions since $h$ consumes at least three incidences.
* For $h$ on Alice, at most $10+2(15-10-1)=18$ Bob positions have a
  neighbour other than $h$. The corresponding bound with thirteen cycle
  positions is fifteen. Words avoiding $h$ can be blocked only by
  groups without a private position. At least four such groups are
  necessary, since after deletion at least ten Bob positions on the
  two cycles must occur there. Thus $n$ retained groups have at most
  $n-4+1$ private positions, giving $3n\le18+n-3$ and $n\le7$.

### Generating the covers

[graphs.py](graphs.py) names Alice positions by input around the two
marked cycles and then on the remaining positions. An Alice high-degree
vertex is placed last with input name fixed to zero. Cycle rotations,
reflections and input permutations preserving earlier names up to
cycle symmetry extend to all completions. All orders of the remaining
names are tried.

Each Bob position is a bit mask of its Alice neighbours. On the marked
cycles these are consecutive pairs including the wraparound. Outside:

* For $h$ on Alice use a simple graph of pairs on the remaining ordinary
  positions, of degree at most two. Each ordinary position can also be
  paired with $h$ at most once. Add singleton masks to capacity, which
  can be left unused. The private masks are supplied separately.
* For $h$ on Bob select its neighbourhood first, up to permutation.
  Complete the residual capacities with pairs and singletons. A pair
  contained in the neighbourhood of $h$ would create a four-cycle.
  The ordinary graph cannot have repeated pairs for the same reason.

Permuting ordinary exterior Alice positions to remove duplicate lists
is safe since every ordering of their input names was allowed.

[cover.cpp](cover.cpp) computes the sets of Bob positions hit by the
$3^5$ Alice words. A cover needs one whole Bob group inside each set.
Pick a smallest residual set, try every triple inside it, and also
every larger subset outside the marked cycles. Remove all sets covered
by the group and remove the group's positions from the other sets.
Fewer than three remaining positions cannot contain a group. Private
positions are interchangeable and the bounds above apply. Following
a group of a true cover at each step visits a sufficient subfamily.
When every word has been covered, any unused positions can be ignored.

| Side of $h$ | Half lengths | Graphs with Alice input names | Search nodes | Leaves |
|---|---|---:|---:|---:|
| Alice | 5, 8 | 20,304 | 7,134,636 | 0 |
| Alice | 5, 5 | 614,144 | 354,504,465 | 40,805 |
| Bob | 5, 5 | 252,960 | 92,077,778 | 13,230 |

[The encoding](keys.py) separates slot colours by incidence and input
membership and recursively individualizes ties on Alice. A key
explicitly gives input sizes and the Bob groups with their Alice masks,
so equal keys describe isomorphic games independently of how many
symmetries the routine uses.

If five Alice inputs meet the cycles, or four meet them and the
remaining input contains $h$ on Alice, all five triples are complete.
Merge Bob answers having equal zero masks within their group.
The 291 resulting games all have positive quantum loss. For the
other leaves we next recover a complete measurement at $X$.

## Recovering an arbitrary fifth measurement

This is the step that lets the proof cover all finite outcome counts.
In the remaining cases the two ten-cycles use ten of the twelve
positions on four complete Alice inputs. Call the two unused positions
$u,v$. The fifth input $X$ does not contain the exceptional vertex.
Denote its actual rays by $x$, including any omitted from the search.
Each has degree at most two.

Keep every Bob group touching the cycles. As proved above these groups
all occur in the selected cover. Project their zero masks onto the four
complete Alice inputs and merge equal masks within each Bob group.
This gives 165 and 314 different projected games for the two orientations,
425 after taking their union. The two positions $u,v$ can be read off
from the projection. Replace each mask of size two by an edge. The ten
cycle positions have degree two. There can be at most one additional
edge, between $u,v$, by absence of a four-cycle.

For a word on the four inputs and a fixed $x$, a projected Bob answer
is hit by the word if its mask intersects the word. If it is missed,
$x$ blocks that answer only when it annihilates **every** original
summand. Thus merging preserves blocking for each $x$ separately.
Every resulting zero at $x$ costs at least one original incident
edge. No marked cycle column can be hit by $x$.

### Replacing omitted Bob groups

All other Bob groups, even those dropped before generating covers, can
see only $u,v$ and the outcomes of $X$. For such a group and a fixed $x$,
consider the minimal subsets of $\{u,v,x\}$ which hit its every slot.
A singleton cannot do this by positivity of $G$. A pair $p,q$ doing so
satisfies
$$
 p^\dagger Gq=\sum_b(p^\dagger b)(b^\dagger q)=0.
$$
In whitened coordinates the Alice probes are $G^{1/2}p$ and Bob
measurements sum to the identity. Replace **all** pair obstructions
$u,x$ by one binary Bob test, the complement and the projector onto
$G^{1/2}u$. Its first outcome vanishes on $u$, its second on every
such $x$. Use another binary test for $v,x$. If any omitted input
blocks $u,v$ as a pair, use the analogous binary test for that pair.
Then triple tests are unnecessary.

Otherwise consider groups that block $u,v,x$ without a blocking pair
for that $x$. Each has an incidence to $u$ and to $v$. At least one
of $u,v$ is ordinary, so there are at most two such groups across
**all** $x$. In each group combine the outcomes vanishing on $u$,
those vanishing on $v$ but not $u$, and the rest. The third block
vanishes on each $x$ needing that triple. The first two blocks witness
the prescribed zeros on $u,v$. Any unneeded test of this form can be
filled by two zero effects and the identity. Only specified zeros
are required in the loss proof. When $u,v$ occur in one input there
is no need for simultaneous selections of both.

Each $x$ can be assigned these conflicts at a total cost no larger than
its original number of zero neighbours. Charge one per projected zero
and one per assigned pair or triple test involving $x$. A triple is
charged only if no pair suffices. If the same omitted group witnesses
both $u,x$ and $v,x$, every slot positive on $x$ is perpendicular to
both $u$ and $v$. There is at most one such direction and the group
has at least three distinct rays. This pays for both pair tests.
For these charges count original incidences before any merging.
Consequently at most two zeros per $x$ need to be imposed, even in
the presence of accidental additional zeros of the new measurements.

### Finite list of fifth outcomes

[lift.py](lift.py) constructs both alternatives, with a third binary
test or with two ternary tests. List the $3^4$ words, dropping those
already blocked. For each remaining word find the still compatible
columns in each Bob group. A fifth outcome must annihilate the entire
compatible set of some group for **every** word. Enumerate all sets
of at most two eligible columns with that property, keeping only
inclusion-minimal sets. These cannot include an entire measurement.
If no set works then no fifth input exists. Otherwise use the list of
all minimal sets as a single Alice measurement, prescribing exactly
their indicated zeros and leaving other cells free.

Indeed each actual outcome can be assigned to one such minimum
contained in the zeros just established for it. Sum its positive matrix
into that answer and use zero effects at unused answers. This recovers
a **whole** fifth measurement with the required zeros. The other Alice
inputs are unchanged, and the auxiliary Bob measurements use the same
marginal. A perfect realization of the proposed obstruction would thus
give a perfect quantum realization of one of the auxiliary games.

## Exact quantum checks

| Games | Joint Gram | Conditional Gram | Smallest verified sum |
|---|---:|---:|---:|
| Complete measurements | 190 | 101 | $1399/1000000$ |
| Auxiliary fifth inputs | 777 | 73 | $279/200000$ |

Each sum is a lower bound on the sum of the specified forbidden
probabilities in the corresponding game. [Round 44's proof](../../round44/PHASES.md)
uses only the required zeros, allows arbitrary ranks and null outcomes,
and certifies the dual matrices by integer elimination. A positive
lower bound in the auxiliary game suffices for contradiction. It does
not assert a quantitative loss for a different original predicate.

Run `python3 -B verify.py` with a C++17 compiler and Python 3.9 or later.
[The replay](verify.py) regenerates all partitions, both ways of
handling the exterior groups and the exact keys of both archives.
`--workers N` adjusts parallelism. `--export DIRECTORY` also writes
the two lists of games, for optional numerical discovery with
`python -B propose.py LOG KEYS.json WORKERS` and the
[Round 44 dependencies](../../round44/requirements.txt). Every proposed
multiplier is checked exactly before use.
