# The remaining orientation at five by eight

Use the [same hypotheses](../five/PROOF.md) at five Alice inputs and
at most eight Bob inputs. The only repeated direction $x$ occurs on
Bob. Every direction, including $x$, has at most two distinct opposite
perpendiculars. Write $r$ for the number of Bob inputs that contain $x$
and have exactly three distinct directions.

**Result.** There is a deterministic classical response for every
such support, with no outcome-count restrictions. The earlier
[five-input proof](../five/PROOF.md) treats $r\le1$ and the opposite
orientation. Below the two-cycle search resolves the case $r=2$ and
any other case admitting a selection of Alice triples with two
exceptional cycles. For the last branch we first handle three Alice
answers per input, then recover all additional answers by comparing
the enumerations for different selections.

## Search split

The [previous proof](../five/PROOF.md#the-three-cycle-case) settles
$r\le1$. Suppose $r\ge2$. Select arbitrary Alice triples and use
the degree-two graph on distinct directions. Keep all Bob directions,
though $x$ will initially be omitted from groups larger than three.
If $x$ has no neighbour among selected Alice positions, every input
using it is automatically answerable there. The remaining selected
game is repetition-free. A failure requires three saturated ten-cycles,
as in the previous proof. All Bob slots on the five obstructing inputs
are then the indicated triples, since any additional slot would have
no neighbour. No further Alice direction is possible. It would have
no neighbour on those saturated cycles, and the other four selected
Alice inputs have a response against those five Bob triples by the
chain bound. Each other Bob input has at least three distinct answers
unblocked by those four choices, of which the extra Alice direction
could block only two. Thus the earlier five-input certificates apply.

Otherwise designate the Bob position of $x$. Setting $x$ at all its
inputs must still leave an obstruction, so the
[marked cycle reasoning](../PROOF.md#graph-constraints) forces a cycle
of length one modulo three avoiding those inputs. In the original
quotient graph retain $x$ once and delete the other $r-1$ copies from
the true triples. All remaining groups have size at least three
except for $r-1$ pairs. The chain bound requires at least $4-r$
exceptional cycles. Consequently the branch with just one such cycle
requires $r\ge3$.

[whole.cpp](whole.cpp) uses the [component enumeration](../PROOF.md#exhaustive-check)
on Alice positions, with $x$ outside the marked cycle. The complete
graph on the selected Alice positions includes all incident Bob
positions, even positions not eventually used in the cover. Padding
to degree two adds only dummy Bob leaves. Each Alice word blocks a
set of Bob positions. The code enumerates covers by disjoint groups,
with only the position $x$ reusable. Each group containing $x$ in
this search is a true triple. Its two private positions cannot be
hit by the same Alice vertex, and cannot share their Alice neighbours
with any earlier private positions, by the plane argument. If the
number of remaining Bob inputs is exactly the minimum number of
additional true triples required, each further choice must be such
a triple. The recursion can stop early when all words are covered.

**Restoring copies matters.** The pivot word always avoids blocking
$x$ if such a residual word exists. To follow a true cover choose a
Bob input blocking the pivot. Until all those words have been covered,
the chosen inputs cannot contain $x$, even as an omitted extra answer.
Afterwards, any chosen group without $x$ in the enumeration may also
have $x$ as an extra answer in the actual measurement. The verifier
tries every subset of these later groups for reinsertion.

## At least two exceptional cycles

At every search step, a group not containing $x$ can be **any**
subset of the pivot of size at least three. Thus Bob's measurements
are complete except for the copies to restore. There are 75,356
Alice colourings, 859,767 choices including the distinguished Bob
position, 970,520,977 search nodes and 1,463 leaves. Only triples
appear on the leaves before restoring copies.

The [extra-direction test](cases.py) rules out additional Alice answers
at every leaf. Write $U$ for the recorded Bob positions and identify
an Alice direction with its set of at most two neighbours. For a
hypothetical extra answer $y$ try every possible subset of $t\le2$
neighbours in $U$. They must have spare degree, cannot share an Alice
neighbour and cannot include two true private positions.

Choose a word on the four other Alice triples that remains unblocked
by all recorded groups, even with $y$. It suffices here to use the
groups before reinsertion. Let $f$ count distinct neighbours outside
$U$ of those four answers, including dummy positions. Even an unused
Bob input needs at least three answers. If $x$ is not blocked we
therefore need $f+2-t\ge3$. If $x$ is blocked, it may be reused, so
$f+2-t\ge2$. Also $f>0$ in this latter case. With $f=0$, the extra
direction alone would have to hit both private positions of another
true triple, which is impossible.

Only 229 cases survive, all with $t=0$. For each, the verifier finds
two residual words with a single spare incidence each, at respective
directions $p,q$ already sharing a recorded Bob neighbour. For each
word either $x$ is not blocked or the spare direction already hits
a private position. Thus the unused blocking input cannot be another
true triple containing $x$. In the latter situation the spare direction
cannot hit a second private position and $y$ cannot hit both. Hence
the blocker needs three positions outside $U$, consuming both
incidences of $y$ and the single spare incidence. It is the same
input for both words, since Bob positions outside $U$ cannot repeat.
Its third outside position would be a second common perpendicular
to $p,q$. This is impossible.

Every measurement used in the resulting quantum test is therefore
whole. Including reinsertion, 1,592 labelled cases reduce to 347
keys. Alice positions are ordered by colour refinement and breaking
ties individually. Each key is a list of complete Bob groups, each
answer specified by the bit mask of its incident Alice vertices in
that order. Equal keys give isomorphic tests. The [archive](loss.json.gz)
contains 216 joint and 131 conditional certificates, the least
certified sum of forbidden probabilities being $129/500000$.

## One exceptional cycle, ternary Alice

For this branch assume all Alice inputs already have exactly three
directions. The first pass uses Bob triples only. A true cover still
gives one in this relaxation, by retaining three positions at every
input and omitting $x$ wherever possible. The underlying incidence
graph used for enumeration keeps even positions discarded by this
relaxation. There are 1,676,593 Alice colourings. The 576 covering
leaves have [140 projections](one.txt) onto the component sizes,
Alice colours and position of $x$. The second pass on these projections
enumerates every group of size at least three when the group does not
contain the marked position, exactly as in the previous branch.
This restores full Bob groups and again gives 576 leaves. Trying the
optional copies produces 768 cases, reduced to 176 keys.
The [archive](one.json.gz) contains 70 joint and 106 conditional
certificates with minimum verified sum $159/200000$. The proof here
uses completeness on Alice. The following extension removes this size restriction.

## Additional Alice answers

Read the 576 leaves of the whole-input pass. Each includes the full
incidence graph on the selected Alice slots, with extra dummy leaves
to bring their degrees to two. Forget Bob group names, delete positions
with no neighbour, and distinguish the position $x$ from every other
Bob position. Preserve the Alice input groups. [extend.py](extend.py)
obtains 128 signatures, using the [explicit canonical masks](../../heavy/keys.py)
with one group for $x$ and one for the other Bob positions. These two
groups are for comparing graphs only. They are never used as quantum
measurements.

Assume some input has another direction $y$. At a given leaf write $U$
for the recorded Bob positions and $P$ for the private positions on
recorded true triples containing $x$. An actual direction $y$ can be
adjacent to zero, one or two old Bob positions, each of degree one
before it is added. They cannot share an Alice neighbour and at most
one can belong to $P$. Pad to degree two by new positions, including
dummy leaves as necessary. We may pad the full graph once and for all,
so that on changing a selection isolated Bob positions just disappear.

For every choice on the other four triples which remains unblocked
together with $y$, some additional Bob group must block that word.
Count the distinct blocked positions outside $U$. There must be three,
unless a new group can reuse $x$. In that case there must be at least
two, and $x$ must be blocked too. If only two are available, the new
group must be a true triple. One of its private positions is hit by
one of the old four choices since $y$ cannot hit both. That old choice
cannot already hit $P$. The implementation tests a weaker necessary
condition by also allowing other vertices incident to the same
available position. It is safe to use the original groups here before
restoring extra copies of $x$, since restoring them only makes fewer
words blocked.

For each of the 1,405 trials surviving these tests, substitute $y$ in
turn for each of the three selected answers on its input. **All three**
new signatures must occur on the list of 128. A selection isolating
$x$, or having at least two exceptional cycles, is already excluded by
the previous arguments. In the remaining case the enumeration of all
selections applies anew, with no need to preserve the order in which
Bob groups were chosen. This leaves 147 possible answers in 30 leaves.

Every survivor uses at least one old position. As each such position
had just one free incidence, each candidate can occur at most once.
Enumerate subsets of the candidates rejecting reuse of any old
position. There is at most one new position per candidate. It may be
fresh or coincide with a new position introduced earlier. The replay
allows every such identification, even some unnecessary ones. This
gives 411 nonempty simultaneous extensions.

Restore the possible extra copies of $x$ in the original groups. Test
all words on the enlarged Alice lists. For each unblocked word remove
the already used Bob positions other than $x$ from its set of blocked
positions. Pick a smallest such set. Every remaining true cover uses
some subset of it of size at least three as a whole Bob group. Branch
on all such subsets, remove covered words and erase used positions
except $x$ from all other sets as before. Stop at eight groups or as
soon as all words are blocked. At this stage we can even allow dummy
positions to be used and discard the private collision test. This
relaxes the search, while still including any actual completion.

The 888 resulting covers give 184 games on **whole measurements**.
The Alice sizes are $33334$ in 70 games, $33344$ in 74, $33335$ in 20
and $33345$ in 20. The [additional archive](extend.json.gz) supplies
16 joint and 168 conditional positive-loss proofs. The least certified
sum is $6191/1000000$. This exhausts the last branch with arbitrary
finite outcomes and all states.

## Replay

Run `python3 -B verify.py --workers 24` with standard-library Python 3.9+
and a C++17 compiler. The initial one-cycle enumeration took about
four minutes at this parallelism. The flag `--quick` uses the 140 archived
projections instead of regenerating them. Both modes recompute the
whole-input searches and check all 523 [integer loss proofs](../../../round44/loss.py).
Optional discovery uses `--export DIR` with an existing directory, then
`python -B propose.py DIR/two.json loss.json.gz` and
`python -B propose.py DIR/one.json one.json.gz` in a scratch copy with
the [Round 44 dependencies](../../../round44/requirements.txt).

Finally run `python3 -B extend.py` for the consistency and enlargement
steps and the remaining 184 certificates. An optional output path
writes the enlarged keys for [numerical discovery](../../heavy/propose.py).
