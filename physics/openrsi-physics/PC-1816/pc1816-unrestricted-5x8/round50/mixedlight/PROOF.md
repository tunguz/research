# One repetition per side with at most one true Alice triple

**Theorem.** At five Alice inputs against at most eight Bob inputs,
let the only repeated directions be $x$ on Alice and $y$ on Bob.
Assume at most one Alice input containing $x$ has exactly three
distinct directions. If every direction is perpendicular to at most
two distinct opposite directions, a deterministic classical response
exists on the support. This holds for arbitrary shared two-qutrit
states and finite POVMs. There is no restriction on the number of
true triples through $y$.

Use the [full rank-one refinement](../../round43/COARSE.md) and
combine parallels within each input. The [small-support argument](../../round45/bounds/PROOF.md#reduction-to-a-finite-cover)
handles singular marginals. In the remaining case write $I$ for the
common Alice sum and $G>0$ for the sum of conditional Bob effects at
each input. There are at least three directions per input. A word
chooses one answer per Alice input. It hits a Bob direction if some
chosen answer is perpendicular to it. A blocker of the word is a Bob
input hit in full. Assume every word has a blocker.

## Restrict first, designate the repeated ray last

The ray $x$ occurs in two or three Alice inputs. Otherwise choose it
everywhere possible. If one input remains, its answers span, so choose
$a$ there with $x^*Ga\ne0$. Each expansion of that entry as a sum
over a Bob input has a nonzero term. If no input remains, use
$x^*Gx>0$. Either choice gives an unblocked word.

On Alice keep the **entire** list at one input containing $x$, using
the true triple through it if there is one. Delete $x$ at all its
other occurrences. Call the resulting lists reduced. All reduced
lists have size at least three and their directions are distinct
across all five inputs. Every word still has a blocker. They need
not be whole measurements.

The combinatorial part of the [Round 47 search](../../round47/copies/eight/PROOF.md)
applies to these lists. It uses Bob completeness for the private
plane rule and never needs Alice completeness. We retain the full
graph and the Bob inputs from that search. We defer the quantum
test until all deleted copies of $x$ are restored.

In particular when there is no true Alice triple through $x$, the
retained input has at least four answers. An initial selection of
triples may omit $x$ even there. When testing an extra answer, the
search may also replace a selected $x$ by that answer. These are
valid selections from the same reduced lists. After recovering
every answer of the reduced lists, try **every** answer as the
retained $x$, including those obtained as extra answers.

## Saturated ten-cycles

Select three directions from each reduced list. If $y$ occurs on
at most one true Bob triple, select three positions at each Bob
input, omitting $y$ whenever possible. If instead $y$ has no
neighbour among the selected Alice directions, discard the Bob
inputs containing it and take three positions on the others.
In either case only Bob inputs blocking at least one selected
word with their original full answers need be kept.

There is no repetition among the selected triples on either side.
By the [chain bound](../../round46/sparse/PROOF.md#chain-argument)
there must be three cycles of length one modulo three. No four-cycle
is possible since two distinct rays determine their common
perpendicular. Thus all fifteen selected Alice directions and fifteen
Bob positions are saturated on three ten-cycles. Every retained Bob
input uses only these positions, so there are exactly five retained
inputs. Their only possible additional answers are copies of $y$
already on the cycles.

There can be no further answer $v$ in the reduced Alice lists. It
cannot meet any of the fifteen saturated Bob positions. Choose a
word on the four other selected Alice triples avoiding the five
selected Bob triples, possible by the same chain bound with only
twelve Alice positions. Adding $v$ cannot hit any missing cycle
position. Each discarded Bob input has at least three directions
outside the cycles. Indeed the only possible cycle direction there
would be $y$. When $y$ lies on a cycle its one possible true triple
is already among the five selected inputs, and elsewhere it could
only occur at an input of size at least four. The other four Alice
answers cannot hit outside positions and $v$ can hit at most two.
This contradicts blocking.

The [cycle enumeration](../../round46/repeated/cycles_verify.py)
gives five representatives. Try the extra copies of $x$ as below
before adding any copies of $y$ on the five useful Bob inputs.
A word unblocked by the smaller Bob lists stays unblocked on adding
answers. There are 32 Alice enlargements left. Try no Bob enlargement
and also each of the fifteen positions as $y$ at any nonempty subset
of the four other inputs. Check every word on the enlarged lists.
There are 252 cases, reducing to 191 keys.

## A marked Bob position

In the remaining search $y$ has a selected neighbour and occurs
in at least two true Bob triples. Setting $y$ at all its inputs
and removing its at most two neighbours leaves an obstruction on
disjoint lists. The chain bound forces a cycle of length one modulo
three avoiding those inputs. In the original graph, deleting $y$
from all but one true triple and from every larger input shows
that with only one such cycle there must be at least three true
triples through $y$.

[The verifier](verify.py) reuses the [Round 47 enumeration](../../round47/copies/eight/whole.cpp)
on paths and cycles. It includes all neighbours of the fifteen
selected Alice directions, padding them to degree two with dummy
Bob leaves. Every further Bob input needed to block a word on those
directions must lie among its hits. The designated position $y$
can be reused. True triples through $y$ have all their companions
in one plane by whitening with $G^{-1/2}$. No Alice direction can
hit two of them, since it would hit all of them. The search covers
words avoiding $y$ first and restores the optional copies of $y$ in
later inputs via [completions](../../round47/copies/eight/cases.py).

* With at least two qualifying cycles there are 1,463 leaves.
  The [spare-incidence test](../../round47/copies/eight/PROOF.md#at-least-two-exceptional-cycles)
  eliminates every further answer of a reduced list, including 229
  trials forced to repeat a common perpendicular.
* With one cycle the first pass gives 140 graph projections and
  the whole-input pass has 576 leaves. When some reduced list
  has an extra answer, every possible selection of triples must
  also belong to this one-cycle branch. Both other branches would
  forbid that extra. Use [selection consistency](../../round47/copies/eight/extend.py)
  against the 128 graph signatures for all single substitutions.
  Enumerate simultaneous enlargements and all further Bob inputs
  needed by them as in [Round 47](../../round47/copies/eight/PROOF.md#additional-alice-answers).

At this point every branch represents the complete reduced Alice
lists and a subfamily of whole Bob inputs blocking every word on
them. Before restoring $x$, reject a pair of answers $p,q$ for
which one recorded Bob input has no positions missed by both and
another has exactly one. The first forces $p^*Gq=0$ while the second
forces a single nonzero term in the same entry.

## Restoring the copies

Choose any two or three Alice inputs, designate any answer of one
as $x$ and insert it at each of the others. For words using $x$,
it suffices to check those taking it **at every occurrence**. Any
other word using it hits a superset of the same Bob positions.
Words avoiding $x$ already had blockers.

For each remaining unblocked word erase all positions used in
recorded inputs except $y$. On a smallest remaining hit set, try
every subset of at least three positions as a whole additional
Bob input. Delete the words it blocks, erase its positions except
$y$ from all other sets, and continue up to the eight-input limit.
This is the same [cover recursion](../../round47/copies/eight/extend.py)
as for extra answers. Every possible blocking position is represented
since a copy of $x$ has exactly the same hits as the retained answer.
In fact no successful completion needs further Bob inputs.

| Branch | Reduced covers | Rejected by marginal | Restorations | Keys |
|---|---:|---:|---:|---:|
| At least two qualifying cycles | 1,592 | 0 | 9,726 | 1,771 |
| One, reduced lists ternary | 768 | 0 | 5,794 | 1,039 |
| One, reduced lists with extras | 888 | 864 | 208 | 45 |

Each [key](../../round47/heavy/keys.py) gives the complete forbidden
table after relabelling. Separate occurrences of one ray have separate
answer labels. The union including the saturated case contains 2,988
keys. The [archive](loss.jsonl.gz) proves 930 [joint loss bounds](../../round44/PHASES.md)
with least certified sum $137/200000000$, and 2,058 [simultaneous
Gram obstructions](../../round49/CONSISTENT.md). Thus none admits
perfect play, contradicting the original realization.

Run `python3 -B verify.py --workers 12` with Python 3.9+ and a C++17
compiler. The `--quick` option skips only regeneration of the 140
[one-cycle projections](../../round47/copies/eight/one.txt).
`--export PATH` writes the keys. Optional certificate discovery used
[dual.py](../../round44/dual.py) and [discover.py](../../round49/discover.py).
