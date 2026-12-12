# One repeated direction at five inputs

**Theorem.** Alice has five inputs and Bob at most eight. Use the
[full-refinement conventions](../PROOF.md) with arbitrary finite POVMs
and any two-qutrit state. Each direction has at most two distinct
opposite perpendicular directions. There is at most one repeated
direction $x$ across the two lists, counting repetitions separately
on each side. Either of the following conditions guarantees a classical
response on the quantum support.

* $x$ occurs on Alice, with any multiplicity.
* $x$ occurs on Bob and belongs to at most one input with exactly
  three distinct directions.

When Bob shares the ray across two or more actual triples, the
[other orientation](../eight/PROOF.md) completes the exclusion. As before, input sizes count distinct directions
after merging parallel summands within inputs.

## The three-cycle case

First suppose at most one input containing $x$ is ternary. Select three
directions at every input, omitting $x$ wherever possible. The selected
graph has no repetitions. If there is no response, the
[chain argument](../../../round46/sparse/PROOF.md#chain-argument)
requires three whole cycle components with length one modulo three.
Each uses at least five Alice vertices. There are only fifteen. Thus all
three are ten-cycles and every Alice vertex lies on them. In particular
all selected Alice directions and the fifteen corresponding Bob
directions have degree exactly two in the quotient.

No **new** distinct Alice direction can be available at a larger
Alice input. Substitute it for one selected direction while keeping
all other selections, including Bob's, fixed. Again all fifteen Alice
positions must lie in three ten-cycles. Both Bob neighbours of the
removed direction must remain on cycles since each is adjacent to an
untouched Alice direction. The new Alice ray must therefore have
both as neighbours, impossible by uniqueness of a common perpendicular.
This also applies to an omitted $x$ if it did not occur on any retained
Alice input.

Call a Bob input useful if it can block any word on the original selected
Alice triples, using its **full** list of outcomes. Every direction at a
useful input must be one of the fifteen cycle directions, by saturation.
At least five useful inputs are needed, since the chain argument still
applies on their selected triples alone. These selected triples are
disjoint, so there are exactly five useful inputs. Any additional slot
at those inputs must be a copy of $x$ already present in the cycle
directions. Every unused Bob input has an answer compatible with all
selected Alice choices, and remains so if more copies of $x$ on Alice
are added.

The remaining whole measurements are therefore the five-by-five
ten-cycle instances, possibly enlarged on one side by $x$ at any
subset of the four other inputs. By interchanging the sides we may
place all enlargements on Alice. The verifier regenerates the five
representatives and checks their
[original certificates](../../../round46/repeated/CYCLES.md). It tries
all 15 marked directions and all 15 nonempty subsets per representative.
Among the 1,125 tests, exactly 32 enlarged supports still lack a
classical response. Each has a positive quantum loss certificate.

## Several actual triples containing x on Alice

Retain all true triples containing $x$, and any three rays other than
$x$ at every other Alice input. **Keep all Bob outcomes.** Let $r$ be
the number of retained Alice inputs containing $x$. As in the
[four-input proof](../PROOF.md#graph-constraints), first select $x$
on all of them. An exceptional cycle must remain among the $3(5-r)$
other Alice rays. Therefore $r\le3$. Deleting $x$ from all but one of
its inputs shows that the graph on distinct directions must contain
at least $4-r$ exceptional cycles overall.

Use the same [component enumeration](../PROOF.md#exhaustive-check)
including dummy Bob leaves. Two changes matter in [whole.cpp](whole.cpp).

1. Reject a colouring if two private directions have a common neighbour.
   All private directions lie in the plane perpendicular to $x$ because
   their triples are whole and sum to $I$. This proves the same private
   collision test as before. A dummy leaf cannot create a collision.
2. When covering a blocked set, try **every subset of size at least
   three** as a whole Bob input. In a true cover there is an input
   whose entire set of directions belongs to this blocked set. Every
   direction at that input has an edge to the selected Alice labels.
   No restriction on the actual number of Bob outcomes is imposed.
   The recursion may stop once a subfamily suffices to cover all words.

At any leaf, join two distinct private directions $p,q$ if some complete
chosen Bob input has each of its slots perpendicular to one or both of
them. Then $p^\dagger Gq=0$, since the Bob conditional rank-one matrices
at that input sum to the same positive definite $G$. This graph must
be a matching. Two neighbours of $p$ would span the private plane and
hence force $p^\dagger Gp=0$. The check depends only on the whole Bob
inputs and the whole repeated Alice triples.

| $r$ | Alice colourings | After private collision test | Search nodes | Leaves | Rejected by matching |
|---|---:|---:|---:|---:|---:|
| 2 | 21,825 | 3,840 | 872,808 | 1,026 | 716 |
| 3 | 9,586 | 186 | 7,034 | 448 | 448 |

The remaining 310 leaves give 95 keys. Each key lists the Alice groups
with their common direction marked, then the Bob groups with a bit mask
of their incident Alice vertices at each slot. It specifies the entire
induced incidence table up to relabelling. The code uses colour
refinement and individualization only to reduce duplicate work.
The replay checks that all Bob inputs appearing in these keys are triples.

## Recovering whole Alice inputs

The selected Alice lists at the 95 keys might initially be incomplete.
The following test checks a hypothetical **single extra answer** at any
one of the other $5-r$ inputs. A contradiction for it suffices even if
many inputs have extra answers. Write $f(a)$ for two minus the degree
of a selected ray into the recorded Bob inputs. This bounds all its
incidences into further Bob inputs, combined. For any word $W$ on the
other four selected Alice lists use only the set of its directions,
counting $x$ once.

Suppose the extra answer is a new direction $y$. Try every choice of
$t=0,1,2$ neighbours for $y$ among recorded Bob slots of degree one.
Two slots already sharing an Alice neighbour cannot both be used by
uniqueness of their common perpendicular. For every $W$ with $W\cup\{y\}$
unblocked by the recorded inputs, some unrecorded Bob input of at least
three distinct rays must block it. Necessarily
$$
   \sum_{a\in W} f(a) + 2-t\ \ge\ 3 .
$$
Only three choices survive, all with $t=0$. In each choice the verifier
finds two such words with a single free incidence each, at different
rays $p,q$ already sharing a recorded Bob neighbour. Both words would
need **both** incidences of $y$ into a single new Bob input, so that
input must be the same triple in both words. Its third direction must
be perpendicular to $p,q$. This repeats their recorded common
perpendicular on Bob, impossible.

If the extra answer is $x$, apply the same test with the budget
$\sum_{a\in W\cup\{x\}} f(a)$. At most one further input per key can
contain $x$ and exactly 33 keys allow this possibility. In each, the
recorded Bob inputs already block all words with this extra answer.

Thus every possible actual obstruction contains one of 95 base games
or 33 enlargements on **whole measurements**. Unused Bob inputs do not
affect the quantum contradiction. Together with the earlier 32
three-cycle enlargements these give 160 new
[integer certificates](loss.json.gz), 122 joint and 38 conditional.
The least verified lower bound on the sum of recorded forbidden
probabilities is $129/500000$.

## Replay

Run `python3 -B verify.py` with standard-library Python 3.9+ and a C++17
compiler. The [verifier](verify.py) regenerates both enumerations,
checks all finite extensions and validates exact positive loss by
[integer elimination](../../../round44/loss.py). Optional [discovery](propose.py)
uses the [Round 44 dependencies](../../../round44/requirements.txt) and
overwrites the local archive.
