# Four inputs, two repeated directions and no high degree

**Theorem.** Let Alice have at most four inputs and Bob any finite
number. In a [full rank-one refinement](../../round43/COARSE.md) of
a strategy on two qutrits combine parallel terms within each input.
Suppose at most two directions occur at multiple inputs of their own
party, counting the two parties separately. Assume each direction is
perpendicular to at most two distinct opposite directions. Then the
support has a deterministic classical response. Both the shared state
and finite POVMs are arbitrary. A repeated direction on Bob's side
may occur arbitrarily often.

The [common-marginal reduction](../../round45/bounds/PROOF.md#reduction-to-a-finite-cover)
handles singular marginals. Otherwise Alice's rank-one sums at each
input are $I$ and Bob's conditional sums are $G>0$. Pad Alice to four
inputs with generic orthonormal bases avoiding old directions and
opposite perpendiculars. The graph on distinct directions joins
perpendicular pairs. It has maximum degree two and no four-cycle
since two different rays determine a unique common perpendicular.

A word chooses one Alice answer per input and hits every Bob position
adjacent to at least one chosen direction. A classical response fails
to exist exactly when every word hits some entire Bob input. Call
such an input a blocker. Keeping fewer Alice answers cannot uncover
a word. Replacing any Bob input by a subset of its answers cannot
decrease the words it blocks. The latter operation is used only in
the preliminary combinatorial search.

## Repeated rays and true triples

A true triple consists of all three distinct directions of an input.
Whitening by the inverse square root of its fixed sum sends it to an
orthonormal basis. In particular two true triples on the same side
sharing two directions would also share a third, impossible here.
Whenever at least two true triples contain one direction $x$, all
their other directions, called its companions, are distinct and lie
in a common plane. This follows by whitening and undoing the whitening.
A direction opposite two companions would be perpendicular to all
of them, violating the degree bound. This restriction applies across
all the true triples through $x$ together.

We use the [Round 47 four-input lemma](../../round47/copies/PROOF.md).
It covers disjoint triples except for at most one repeated direction,
provided all triples containing that repeated direction are true.
The other triples may be selections from larger inputs. The proof uses
only the degree, four-cycle and companion rules on the selected graph.
The replay includes its finite check.

No direction on Alice can occur at three or more inputs in a
counterexample. Choose that direction $x$ everywhere possible, and
at the one remaining input if any choose $a$ with $x^*Ga\ne0$,
possible by spanning. Expanding $G$ as the sum at each Bob input
gives a slot nonorthogonal to both. With no remaining input use
$x^*Gx>0$.

It remains to handle two distinct repeated directions. Distinguish
three placements.

* **Both on Alice.** Each occurs twice. When their two sets of inputs
  overlap, choose any triples containing the repeated directions at
  their occurrences, with no plane assumptions. The preliminary
  search below finds no cover. When the two sets of inputs are
  disjoint, all four Alice inputs must be true triples. Indeed omit
  the repeated direction at every larger input. If any omission was
  possible the only possible remaining repetition would occur on
  true triples. Retain any three Bob slots per input and apply the
  one-direction lemma.
* **One on each side.** Omit the repeated direction on each side
  wherever the input has at least four directions. Unless both still
  repeat the lemma applies. The two Alice inputs carrying their
  repeated ray are therefore true triples. At the remaining two
  inputs select three answers each.
* **Both on Bob.** Select three answers per Alice input. On Bob retain
  every true triple and every four-answer input containing both
  repeated directions. All other inputs can retain three directions
  avoiding both repeats. In the resulting selection any cover of
  Alice words must use each repeated direction at least twice.
  Otherwise, if $x$ occurs at most once, omit $y$ from every retained
  quadruple. All triples now containing $y$ are true and the lemma
  applies. Interchange the names for the other case.

These arguments apply to any subfamily of Bob blockers that suffices
to cover all selected words. In particular, a repeated Bob direction
needed by the preliminary search has a selected Alice neighbour.

At every Alice input free to choose its triple in the split and
both-Bob placements, we first reduce to at most nine directions.
The real vector space of Hermitian three-by-three matrices has
dimension nine. If there are more rank-one summands than this, a
nonzero real linear dependence among them has both signs by taking
traces. Subtract a multiple of the dependence from the coefficients
until at least one vanishes, keeping all nonnegative. Repeat to
obtain the same sum from at most nine summands. This preserves the
support on retained answers and cannot create a response. These
inputs have no repeated Alice direction. The prescribed true triples
are left unchanged.

Choose the free triples to minimize the number of unordered pairs
of distinct selected Alice directions sharing a Bob neighbour.
There is no requirement for the selected triples to span.

## Preliminary covers

[enumerate.cpp](enumerate.cpp) gives each distinct selected Alice
direction two neighbours, padding with fresh Bob leaves. A Bob
position not hit by any selected answer cannot belong to a blocker
of a selected word. The graph on the selected directions and their
neighbours is a union of paths with Bob endpoints and even cycles.
The code partitions the number of Alice directions into component
sizes. A positive size $l$ denotes a cycle with $l\ge3$ Alice
positions, a negative size $-l$ a path with $l\ge1$. On a cycle
Alice position $i$ hits Bob positions $i,i+1$ with wraparound.
Paths omit wraparound.

Colour Alice positions by input, using one shared position at the
two inputs of each repeated direction. The first Alice repetition,
if present, has inputs 0 and 1. The second has inputs 0 and 1, 1 and
2, or 2 and 3. Remove symmetries of each component by rotations and
reflections of cycles or reversal of paths. Sort components of the
same type and size. At each component retain a least word under the
input permutations stabilizing both repetition sets individually
and all earlier components up to their internal symmetries. The
lexicographically least colouring of a full orbit satisfies all
these conditions. The Bob repeated positions, if any, are assigned
after this step so these symmetries do not restrict them.

Build the 81 hit sets, ignoring repeated copies of the same set.
In the split placement no Bob position hitting two Alice companions
can be used. In each pivot hit set try every triple, and in the
both-Bob placement also each quadruple containing both repeated
positions. Remove hit sets containing the chosen input and erase its
positions in the other sets except for the reusable repeated
positions. Reject a set smaller than three. Each chosen group
consumes at least one nonreusable column. At most 24 columns exist,
so this recursion needs no bound on Bob's number of inputs.

A projected triple containing a repeated Bob direction must be true,
allowing the companion checks. Only one true triple can contain
both repeated positions. A real cover can always follow one of
the branches by taking a blocker of the pivot. The search can stop
as soon as all words are covered.

| Placement | Coloured graphs | Choices of Bob repeats or Alice cases | Search nodes | Covers | Graphs for second pass |
|---|---:|---:|---:|---:|---:|
| Bob, Bob | 245,271 | 27,779,614 | 4,442,457,467 | 933 | 298 |
| Split | 631,130 | 8,184,171 | 121,601,232 | 15 | 11 |
| Alice, same two inputs | 191,122 | 191,122 | 1,582,818 | 0 | 0 |
| Alice, one common input | 960,492 | 960,492 | 8,469,674 | 0 | 0 |
| Alice, disjoint | 389,515 | 389,515 | 1,743,786 | 989 | 12 |

For the disjoint placement the final column also applies the
companion check on the two pairs of true Alice triples. The counts
of nodes include unsuccessful branches.

## Restoring complete measurements

The second pass in [verify.py](verify.py) keeps only the surviving
incidence graphs and the identities of the repeated positions.
It discards the preliminary Bob grouping. Rebuild the cover from
scratch, now trying every subset of a pivot of size at least three
as a whole Bob input. Check the companion rule on actual triples.
If two Alice rays $a,c$ hit a whole Bob input together then
$$
  a^*Gc=\sum_b(a^*b)(b^*c)=0 .
$$
No other input can have exactly one position missed by both, as this
would give exactly one nonzero term. Check this for all pairs. Each
repeated Bob direction must occur twice or more among the blockers.
In the split placement it must occur in at least two true triples,
since otherwise omitting it at larger inputs would reduce to the
one-direction lemma.

To recover an omitted Alice answer $u$ at a free input, try every mask
of zero, one or two hits on old positions, including positions unused
in this cover. They must be positions having just one old neighbour
and cannot share that neighbour. Fill any spare capacity of $u$ with
fresh positions. Replacing any selected direction at this input by
$u$ cannot decrease the minimized count. For a replacement, the
number of lost pairs is exactly the number of the removed direction's
positions hit by another selected direction. Compute the gain by the
same rule after replacing it. There is no double counting because of
the four-cycle prohibition.

For each word using $u$ and three selected answers missed by all
recorded blockers, the available positions are precisely its hits
outside the recorded groups plus hits on the reusable directions.
Padding can give a superset. Repeat the whole-input search for these
remaining words, retaining the singleton and companion constraints
on the enlarged list. In the split placement no extension survives.
Both-Alice already has complete triples.

### The both-Bob projection

Use one Alice label per surviving extra mask. A nonempty mask
identifies at most one actual answer because any old position already
has a selected neighbour. For an empty mask with further blockers
needed use six labels, sufficient after reduction to nine answers and
selection of three. An empty mask requiring no further blockers needs
only one label, as all such effects can be summed. Give unused labels
zero effect. Repeated Alice occurrences in the other placements use
one answer label per input where they occur.

Keep every recorded whole Bob input with the zeros from the selected
directions and the new masks. For an extra label $u$ requiring a
further blocker, take each remaining hit set from the preceding
search. Form an auxiliary Bob input with an effect labelled by $u$
and one effect per **old** position in that hit set, retaining all
the recorded zeros on that position. This measurement exists in
any putative strategy. If the label is absent, put the entire sum on
its effect. Otherwise a true blocker of the corresponding word exists
outside the recorded inputs. Retain each old position of that blocker,
using zero effects on absent positions. Sum all its fresh positions
into the effect labelled by $u$. They are hit only through $u$ in
this word. The resulting positive operators sum to $G$. The replay
also checks every word in the projected game, including simultaneous
extra labels at different inputs.

[Dominated answers](../../round49/ordinary/augment.py) may be merged
into answers with fewer required zeros and redundant Bob tests
discarded. The [labelling routine](../../round47/heavy/keys.py)
orders the resulting inputs and answers. For more than eighteen
Alice labels the code only regroups by input, which can leave
isomorphic copies. Every retained key is tested.

| Placement | Whole covers | Covers admitting extras | Extra masks | Labelled games | Keys |
|---|---:|---:|---:|---:|---:|
| Bob, Bob | 807 | 157 | 577 | 626 | 238 |
| Split | 15 | 0 | 0 | 12 | 6 |
| Alice, disjoint | 23 | 0 | 0 | 15 | 4 |

## Replay

Run `python3 -B verify.py --workers 6` with Python 3.9 or later and
a C++17 compiler. The replay includes the one-repeat check, both
search passes, exact equality of generated keys with the
[archive](loss.json.gz), and all 248 integer proofs. Of these,
197 are [joint loss bounds](../../round44/PHASES.md), with least
certified sum $303/1000000$. The other 51 are
[simultaneous Gram obstructions](../../round49/CONSISTENT.md)
to perfect play. A quantum advantage on the original support would
produce a perfect realization of one of the checked games.

For optional numerical discovery, `--export PATH` writes the keys.
The proposals came from [dual.py](../../round44/dual.py) and
[discover.py](../../round49/discover.py). Discovery is not part of
the exact replay.
