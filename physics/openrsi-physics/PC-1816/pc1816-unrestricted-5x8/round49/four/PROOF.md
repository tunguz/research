# Four inputs, two high-degree directions and no repetitions

**Theorem.** One party has at most four inputs, the other any finite
number. In a [full rank-one refinement](../../round43/COARSE.md) of a
two-qutrit strategy combine parallel terms within each input. Assume
neither party repeats a direction at different inputs and at most two
directions in the two lists combined have three or more opposite
perpendiculars. Then the quantum support admits a deterministic
response. The shared state and finite POVMs are arbitrary.

## Choosing spanning triples

Use the [small-rank reduction](../../round45/bounds/PROOF.md#reduction-to-a-finite-cover)
and write the rank-one sums as $I$ on Alice and $G>0$ on Bob. Assume
Alice has four inputs. If necessary add orthonormal bases chosen
generically to avoid repeated directions and new perpendicularities.
A response on the extended list gives one on the original list.

Join directions across the parties when perpendicular. A ray of degree
at least three is called high. The graph has no four-cycle by uniqueness
of a common perpendicular in dimension three. A word chooses one Alice
ray at each input. It hits the Bob vertices adjacent to any of its
choices. A Bob input blocks a word if all its vertices are hit. Assume
every word is blocked.

At each Alice input choose **three linearly independent rays**, retaining
all high Alice rays. This is possible since at most two prescribed rays
at an input are distinct and the full input spans. Keep Bob inputs
whole. Every selected word must still be blocked. The following
argument shows that there must be two high rays even on the selection.

Recall the [chain bound](../../round46/sparse/PROOF.md#chain-argument).
In a graph of maximum degree two without a response there is a
witness of $k$ whole input groups, without isolated vertices in its
induced subgraph. If their total size is $3k+s$, that subgraph must
have at least $3+s$ cycle components of length one modulo three.
Every such component uses at least five vertices on each side.

With no high vertex this would need fifteen Alice positions. With
one high vertex, delete it. Designate by $t$ the indicator that its
input belongs to the witness and by $e$ the excess over triples in
the witness before deletion. Then $b$ exceptional cycles satisfy
$b\ge3+e-t$ and $5b\le12$. So $b=2,t=1,e=0$, and the two ten-cycles
use ten Alice slots on all four Alice inputs. Every cycle vertex is
saturated in the selected game, so a high Bob vertex would have at
most two neighbours. For a high Alice vertex there is one ordinary
Alice position outside the cycles. The witness has a multiple of
three Bob slots, at least ten and at most twelve since all slots
outside the cycles need a neighbour after deletion. Hence there are
two more Bob slots and both meet the lone ordinary position. Restoring
the high Alice vertex within the witness leaves maximum degree at most
two. The chain bound gives a response there. Every outside Bob input
can avoid the high Alice vertex, the only possible remaining conflict,
by positivity of $G$. This is the four-input argument of
[Round 47](../../round47/heavy/PROOF.md#two-cycles-on-whole-inputs),
which needs no completeness on the selected Alice triples.

Delete both high vertices in the selected game. No group becomes
empty. The same bound now gives $b\ge 3-2=1$. Each cycle of the
required residue uses $5,8,11,\ldots$ Alice vertices and survives
unchanged as a component before deletion. If both high rays are on
Alice, only ten ordinary Alice vertices remain. If a high Bob ray
exists, its three or more neighbours are off these cycles. Thus it
suffices to mark one cycle of half-length five or eight.

## Exhaustive covering search

[graphs.py](graphs.py) uses one bit per selected Alice ray to represent
each Bob column by its Alice neighbours. The four cases are BB for
two high Bob rays, AB for one on each side, AA for two high Alice
rays at different inputs, and SS for two at the same input.

* Name the marked cycle in order. Its Bob masks consist of the
  consecutive pairs of Alice positions with wraparound. Assign Alice
  input labels to the positions, three per input. Place the high
  Alice positions last with fixed input names. Reduce cycle words by
  rotations and reflections and permutations of the input labels fixing
  those names. Try all orders of the remaining ordinary input labels.
* For the exterior first specify the high Bob columns. In AB choose
  whether the high Alice ray meets the high Bob column and choose
  its ordinary degree. In BB order the two degrees and choose the
  intersection size, zero or one. These choices determine these
  neighbourhoods up to relabelling the ordinary exterior positions.
* Generate every set of further two-element columns containing at
  least one ordinary Alice bit. Do not repeat a pair already sharing
  a column. Respect degree two at ordinary Alice positions and pad
  the remaining capacity with singleton columns. A dummy column need
  never be used in a real cover. Permutations of the exterior ordinary
  vertices fixing each high column are safe because every ordering
  of their input names was allowed.

Only columns hitting no ordinary Alice position still need to be
supplied. Unhit columns make their entire Bob input unnecessary for
covering the selected words. [cover.cpp](cover.cpp) supplies one
symbol per high Alice ray for columns hitting just that ray ($X,Y$).
These symbols can be used at many inputs. Within one input a symbol
represents all columns with this same singleton mask. There is also
one symbol $W$ for a column hitting both high Alice rays, available
only once by uniqueness of a common perpendicular. All other columns
are individual, even if two have identical masks.

Form the 81 hit sets, giving priority to a small residual set avoiding
the special symbols. Branch over every subset of the pivot of size at
least three and every pair containing $X$ or $Y$. Such a pair may
represent a full input by having two or more columns at a singleton
symbol. A singleton cannot suffice, since the sum $G$ is positive
definite. Delete covered sets and erase used symbols from the others,
except $X,Y$ which can be used again. A remaining set too small to
contain a group is a contradiction. Following a true blocking input
at each pivot preserves a branch until a sufficient subfamily has been
recorded. A group compressed to two symbols is printed with a repeated
singleton mask.

There is no assumed budget on Bob inputs. With $a$ high Alice rays
and $b'=2-a$ high Bob rays, the ordinary Alice incidences can reach
at most $2(12-a)-5-b'$ Bob columns. The cycle costs at least five
extra incidences and each high Bob ray uses at least two ordinary
incidences. At most one further group without any such columns is
needed. Such a group could block only words containing both high
Alice rays together and must include both singleton symbols by
positivity. In particular the recursion depth guard at 17 is ample.

The search uses two further necessary tests on complete Bob inputs.

* If only one column is missed by a high Alice ray $p$, this column
  is parallel to $Gp$, by applying the Bob sum to $p$. Two such
  inputs would repeat it.
* An input blocking a pair $p,q$ forces
  $p^\dagger Gq=\sum_b (p^\dagger b)(b^\dagger q)=0$. No other
  input has a unique term nonzero in this sum.

A singleton residual is used in these tests only if its column is
individual, excluding $X,Y$. Checking a subset of the pair tests
suffices for pruning.

| Placement | Half-length | Labelled graphs | Search nodes | Covers | Spanning survivors |
|---|---:|---:|---:|---:|---:|
| BB | 5 | 235,060 | 5,364,801 | 500 | 0 |
| BB | 8 | 0 | 0 | 0 | 0 |
| AB | 5 | 1,235,000 | 61,879,483 | 11,135 | 84 |
| AB | 8 | 11,110 | 447,605 | 0 | 0 |
| AA | 5 | 675,620 | 79,210,394 | 3 | 3 |
| AA | 8 | 13,696 | 741,182 | 0 | 0 |
| SS | 5 | 195,360 | 38,368,784 | 0 | 0 |
| SS | 8 | 3,216 | 270,616 | 0 | 0 |

The spanning test rejects any column perpendicular to all three
selected rays of an Alice input.

## Restoring every Alice outcome

[verify.py](verify.py) checks each of the remaining 87 records.
All ordinary Alice rays have degree two within the recorded groups.
Each group is printed with three columns, of which at most one
distinct mask is a private singleton $X$ or $Y$. So any doubled
singleton has at least two actual representatives, since the group
must have at least three directions. Keep one representative for
each printed position. On the original selections the representatives
preserve blocking.

Suppose some input also has a ray $u$ outside the three chosen there.
It has degree at most two. Try its zero, one or two hits on the
representatives. It can only meet singleton masks or a high Bob
column and cannot meet two columns already sharing a neighbour.
For each choice inspect all words on the other three selected inputs.
If the recorded representatives fail to block such a word with $u$,
even the whole recorded groups cannot block it. Any further input
can see none of the ordinary selected rays, by saturation. If no
high Alice ray occurs in the word this is impossible, since that
input cannot block $u$ alone. If exactly one high Alice ray $p$
occurs, then $u^\dagger Gp=0$ by the pair identity above.

This eliminates 540 AB trials and 63 AA trials by an unblocked word
with no high Alice ray. All remaining trials force a duplicate ray.

* In AA both $u^\dagger Gp=u^\dagger Gq=0$ are forced for the two
  high Alice rays. The verifier finds an already selected ray
  perpendicular to both $Gp,Gq$ via recorded pair obstructions.
  The two vectors are independent by invertibility of $G$.
* In AB the trial must include the high Bob column $b$ and forces
  $u^\dagger Gp=0$ for the high Alice ray $p$. The verifier finds
  an already selected ray perpendicular to both $b,Gp$ and another
  perpendicular to $Gp$ but not $b$. Thus $Gp$ and $b$ are independent.

Uniqueness of a common perpendicular contradicts distinctness in
132 AB trials and 21 AA trials. Consequently all four Alice triples
are complete.

## Exact quantum contradiction

Within the recorded Bob inputs sum all effects with identical masks,
including any additional copies of a singleton mask within one input.
The [Round 47 canonical encoding](../../round47/heavy/keys.py) gives
eight complete games. [The archive](loss.json.gz) gives a strictly
positive joint loss certificate for each, with minimum
$201249/1000000$ on these predicates. [Integer elimination](../../round44/loss.py)
checks every certificate using only the required zeros. The original
perfect support would give a perfect realization of one of those games,
a contradiction.

Run `python3 -B verify.py --workers 6` in this directory. The replay
uses standard-library Python 3.9+ and a C++17 compiler. Optional
numerical discovery uses `--export PATH` for the keys and then
`python -B ../../round47/heavy/propose.py LOG PATH 4` with the
[Round 44 dependencies](../../round44/requirements.txt).

