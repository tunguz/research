# Two distinct hub inputs and two enlarged ordinary inputs

Consider the [five-input Alice search](../alice/PROOF.md) against at
most eight Bob inputs. The only high directions are Alice's $x,y$, at
different inputs. Neither hub input has extra answers. Two of the
three other inputs have more than three answers. There is no upper
bound on how many answers those two inputs have.

The common search selects three answers per input including the hubs.
It minimizes the number of pairs of selected ordinary answers with a
common Bob neighbour. Its output includes the retained Bob inputs $B$,
marks $X,Y$ on $B$, exact residuals $E,F$ outside $B$, and possible
old-position masks for each extra answer. The old positions are the
Bob neighbours of the thirteen selected ordinary answers, padded to
degree two as in the [common search](../alice/PROOF.md#thirteen-ordinary-positions).
A true instance supplies a branch in which the real hits are used.
Padded labels stand for no physical slot on that branch.

## Simultaneous extensions

For each record with candidate extras on two ordinary inputs,
[double.py](double.py) checks that the original $B$ already blocks all
words avoiding the hubs using just the choices on the three unaffected
inputs. This is a property of these records checked directly, even
before considering the available masks.

[pairs.cpp](pairs.cpp) chooses one extra answer from each enlarged
input. Their old-position masks cannot intersect. An old position
already has one selected ordinary neighbour, and Bob has degree at
most two. Give both answers fresh positions to bring their degrees up
to two. There can be one shared fresh position or none by the
four-cycle condition. Try both possibilities when both have room.

For each hub separately extend the marks on $B$ and residuals outside
$B$ to cover every word containing just that hub, allowing either or
both extra answers. For a missed word try marking the remaining
positions in a group of $B$ or using any nonempty subset of its unused
hits as the **entire** residual of a new Bob input. Use the same
singleton, matching and hub incidence rules as for the initial
[thirteen positions](../alice/PROOF.md#thirteen-ordinary-positions).
Pair the two resulting lists, using the same position names for the two
searches. No completion is required of a pair unless logically forced.
In particular no upper bound on unrecorded Bob answers is used.

On all seventeen Alice directions record pairs $p,q$ forced to satisfy
$p^*Gq=0$. These include pairs hitting a whole input of $B$, and a hub
paired with an ordinary answer hitting one of the hub's residuals.
A single simultaneous miss on exact data would contradict that zero.
The following additional tests use $G>0$ and the absence of repeated
directions.

* The known perpendiculars of $Gp$ and $Gq$ for distinct $p,q$ can have
  at most one direction in common.
* The three unaffected inputs are whole triples, hence orthonormal
  bases after normalization. A probe $Gp$ cannot be perpendicular to
  one of these triples. If it is perpendicular to two members then it
  equals the remaining direction projectively. This can occur on at
  most one such input.
* If a Bob position is perpendicular to two known perpendiculars of
  $Gp$, it is parallel to $Gp$. Then no third known perpendicular of
  $Gp$ is possible because all Bob degrees are at most two.

Every pair of actual extras, one on each enlarged input, is represented
in some surviving extension of the common record. Thus if all three
selected answers of an enlarged input are perpendicular to $Gx$, at
least one extension must allow an extra on that input outside this
plane. Otherwise even the complete input could not span. Check this for
both inputs and both hubs.

## Projecting to a game with complete measurements

A test lists Bob effects by their required zeros against Alice answers.
Keep $B$ with its required marks and use each original residual as a
test with a further effect for its hub. Also keep the simultaneous
hub tests from the [three-answer projection](../alice/PROOF.md#three-answers-at-each-alice-input).
The simultaneous tests need only the original answers and therefore
remain valid when extra answers are present.

For a candidate answer $v$ in a pair record and a hub $z$, take a
recorded residual for $z$ or a group of $B$ after removing its marks
for $z$. Delete positions hit by $v$ and call the remaining set $T$.
This certifies a test indexed by $(z,T)$. If $T$ is empty, then
$v^*Gz=0$. For nonempty $T$ use the test only when its positions can
be identified across the candidate records being combined.

The [shared-test construction](../alice/PROOF.md#tests-shared-by-many-extra-answers)
makes one test per retained $(z,T)$. Its Bob effects carry the hub,
all candidate labels requiring this test, and the positions of $T$.
For nonempty $T$, any position of $T$ determines the actual Bob input.
Every position of that input outside $T$ missed by $z$ must be hit by
every real answer requiring the test. For empty $T$ the two effects
come from the projection onto $G^{1/2}z$ and its complement in whitened
coordinates. Absent labels on Alice may have zero effect. If all labels
requiring a test are absent, the Bob effect assigned to those labels
may receive the whole measurement.

First use one label per old-position mask at each enlarged input. Keep
only tests with $T$ consisting of old positions and required by **all**
the surviving extensions for that mask. This allows all real answers
with one mask to be summed into one effect. Any real extra has at
least one partner on the other enlarged input. It need not have every
candidate partner. When every game in this projection blocks every
word, use these games directly.

### Fixing an extra answer

For the remaining records enumerate the actual marks on $B$ of each
hub. They must extend the known marks, avoid the positions hit by
the extras and satisfy the degree and four-cycle bounds. Check
singleton contradictions now using the exact marks, and repeat the
span test. In **every** surviving case the replay checks the following
property on at least one enlarged input. Every pair of possible masks
on that input intersects on an old position, including a mask paired
with itself.

This means that the input has **exactly one** extra answer. Two
different extras would share a Bob position with a selected ordinary
answer, giving degree three. Branch on the mask of this unique extra.
It contains an old hit, so there is room for at most one fresh position.
That position now has a common name in all extensions of this branch.

On the other enlarged input each real extra may be assigned one
surviving pair record with the fixed extra. Group these answers by
old-position mask and list of required tests. Now $T$ can also include
the fixed extra's fresh position. All test labels refer to positions
shared across the branch. The replay checks the words missed by the
resulting tests. Whenever such a word uses a variable extra label,
that label has a nonempty old mask. Thus each chosen label in this
word represents at most one actual answer.

Add one Bob test for each missed word, with one effect per chosen
Alice label required to vanish against that label. If a chosen label
is absent, assign the whole measurement to its effect. Otherwise
some actual Bob input blocks the word. Sum its effects by assigning
each to any chosen neighbour. This gives the required test.

The [simplification](../ordinary/augment.py) merges dominated answers
within an input and removes redundant tests. All real Alice outcomes
have been assigned to labels before these merges. Every permitted
branch thereby maps a hypothetical perfect quantum strategy to a
perfect strategy in one of the games checked below.

## Exact replay

Run `python3 -B double.py --workers 4` with Python 3.9 or later and a
C++17 compiler. This includes the common record generation. A shared
replay may pass the same $r=2$ records to `generate_keys` and check its
output with `verify_keys`.

| Stage | Count |
|---|---:|
| Common records with two candidate ordinary inputs | 27,776 |
| Single-hub extension recursion nodes | 54,354,251 |
| Paired extension attempts | 4,027,415 |
| Accepted extensions before deduplication | 284,670 |
| Common records with at least one surviving extension | 7,787 |
| Common records passing the span test | 1,606 |
| Common records using the first projection | 1,406 |
| Common records needing exact marks | 200 |
| Choices after fixing one extra answer | 1,442 |
| Projections for those choices | 2,692 |
| Distinct labelled games across both routes | 1,009 |
| Keys after relabelling | 162 |

The [archive](loss.json.gz) must match the generated keys exactly.
Of the 162 games, 136 have [conditional loss certificates](../../round44/PHASES.md),
with least certified loss sum $61/131072$. The other 26 use the
[combined Gram obstruction](../CONSISTENT.md), which rules out a
perfect strategy directly. The large games use only input regrouping
in place of full canonical labelling. This may preserve extra copies
of an isomorphic game, and every retained key is checked.
