# Two different Alice inputs carry the high directions, one other input grows

This is the $r=2$ case of the [Alice enumeration](../alice/PROOF.md)
where exactly one of inputs $2,3,4$ has more than three answers.
Inputs start at zero. Directions $x,y$ are in inputs 0 and 1. Use
the same notation $B,X,E,Y,F$ for whole Bob groups, forced hits in
those groups and exact residuals after removing the hits of either
direction. We need the original eight-input budget only in extending
the classical covers. The auxiliary quantum games may have more tests.

## Possible extra answers

Try every ordinary input $j$ for which the replacement tests allow
extras, even when other inputs also have candidates. For one extra
$v$ at $j$, name both its hits, padding privately to two. A hit on
an old column requires that column to have only one selected ordinary
neighbour. There are 79,484 choices of record and input.

[options.cpp](options.cpp) keeps **all** extensions of the covers of
words using $v,x$ but not $y$, and separately $v,y$ but not $x$.
As in the initial search, pivot on an unblocked word. Either add
mandatory marks to a group in $B$ or use an entire new residual
from unused hits. A hub cannot remove a position already hit by
two ordinary directions. Neither the singleton nor the two-hit
test can discard a true extension. Combine the two lists. Intersecting
residuals identify the same actual input because Bob has no repeated
directions. Their differences force further marks, and at most one
slot across all inputs can be hit by both $x,y$. Include fresh $v$
hits in these checks. A fresh column can also be hit by one hub.

Write $P(p)$ for the known partners orthogonal to $Gp$, where
$G$ is the common positive definite marginal. A union covering a
whole Bob group forces that pair into the relation. A unique joint
miss at another fully known input would contradict it. The four
unchanged Alice inputs are orthonormal triples. The verifier uses
these consequences.

* Two distinct $p$ have at most one common partner by invertibility.
* $P(p)$ cannot contain a full unchanged input. If it contains two of
  a triple, the remaining ray is $Gp$. This cannot happen at two
  different triples without a repeated ray.
* A column meeting two members of $P(p)$ must be $Gp$. If $P(p)$ has
  at least three members, that column would have forbidden high degree.

Of 3,297,283 pairs of extensions, 95,613 pass, leaving 30,734
record and input combinations. For ordinary words without $x,y$ that
might still need a new group, [the whole-group test](../alice/hub.py)
tries every subset of at least three unused hits, requiring compatibility
with touched exact residuals. Every such remaining option fails. Thus
$B$ suffices for the ordinary words in every surviving option.

## Putting mutually exclusive options in a single quantum game

[augment.py](augment.py) uses the [three-answer projection](../alice/simple.py)
for the original answers. Each extra option keeps its known hits on
$B,E,F$. For a new test using $x$, take the recorded residual $h$ and
put $T=h\setminus v$, writing $v$ also for its pair of hits. A residual
at a group of $B$ can overestimate the actual one, since some marks
are optional. Always the actual residual is contained in $h$.

For $T\ne\varnothing$, an old position in $T$ identifies **one**
physical Bob input. Combine all options requiring the same $x,T$
into a single test. Assign the $x$ hits to an outcome forbidden on
$x$, keep the remaining columns of $T$ with their original ordinary
hits and assign the rest to an outcome forbidden on every option
in the combined list. Indeed every such option hits every actual
residual column outside $T$. A position of $T$ already assigned to
$x$ can be represented by a zero effect. If no such option occurs,
assign the entire marginal to the option outcome. For empty $T$,
all relevant options are orthogonal to $Gx$ and a single binary
test works by projection in the whitened coordinates. Use the same
construction for $y$.

For words containing **both** hubs, if $x^\dagger Gy=0$ the binary
test in the original projection still suffices. Otherwise the actual
simultaneous residual at every group is nonempty. For 6,871 occurrences
of an option with remaining words, `complete` repeats the simultaneous
search including all of that option's additional marks and residuals.

* Intersecting residuals give a known simultaneous residual. Unmatched
  residuals and groups of $B$ after forced marks bound possible
  simultaneous residuals from above. If such an upper bound is hit,
  use it directly. Otherwise branch on the actual nonempty subset,
  allowing deletions only at positions with one ordinary neighbour.
* New groups use disjoint subsets of free hits. Thus every actual
  obstruction follows some branch. Tests with nonempty $T$ can be
  combined by the preceding argument with two hub outcomes.
* If $T$ is empty the test forbids $x,y,v$ respectively and suffices
  for all words using the three. If $v$ has an old hit, pool such
  options sharing that hit. At most one actual extra ray can use it
  because it already has a selected neighbour. Assign each ray to
  one surviving option only.
* For empty $T$ and two fresh hits, the program checks that a recorded
  single-hub residual uses both an old position and a fresh $v$ hit.
  The old part fixes the actual input and the single-hub residual
  outside that old part is nonempty. Every extra of this type must
  hit it. Hence there are at most two such rays, and the code allows
  two separate labels, each with its own test.

An absent label has zero Alice effect. Several actual rays assigned
to one label can be summed since all required tests hold for them
simultaneously. This is why independently generated options on **one**
input can be included together. Two enlarged inputs require the
[separate pair argument](../double/PROOF.md).

## Reduction and verification

Discard redundant tests, and merge a more constrained answer into
a less constrained one within the same measurement. Two binary
tests with a common forbidden set on one effect can be combined
by projecting onto its whitened span. For large lists the verifier
also tries merging answers while retaining only the intersection
of their forbidden sets. The resulting masks are always weaker.
Every output game is checked directly for absence of a classical
response. The choices of search order and compression thresholds
have no bearing on soundness.

The 44,285 original projections give 21,696 labelled games and
4,844 keys after relabelling. [The replay](verify.py) checks all
keys against the archive, using 253 joint loss bounds, 4,516
conditional loss bounds and 75 [simultaneous Gram obstructions](../CONSISTENT.md).
Run `python3 -B ordinary/verify.py --workers 12` from Round 49
for this branch including the initial Alice enumeration.

