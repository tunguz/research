# Opposite repetitions with two or more ternary Alice inputs through X

**Claim.** Consider five Alice inputs and any finite number of Bob inputs.
Use the [rank-one reduction](../../round45/bounds/PROOF.md#reduction-to-a-finite-cover)
for arbitrary finite POVMs and any two-qutrit state, merging coincident rays
within each input. Assume exactly one direction $X$ on Alice's side and
one $Y$ on Bob's occur at multiple inputs, and no direction hits more than
two distinct opposite directions. If at least two Alice inputs through $X$
have exactly three rays, a perfect deterministic response exists.

Run `python3 -B verify.py --workers 7` in this directory. It uses C++17
and the Python standard library, rebuilds both projection archives, generates
the exact list of games to test, and checks every archived proof. The flag
`--quick` starts from the archived projections. The output games can also
be written as JSON with `--export FILE`.

## Geometry used in the search

Assume no perfect deterministic response. The reduction gives positive
rank-one terms summing to $I$ at each Alice input and to $G>0$ at each
Bob input, with vectors absorbing weights. A hit between directions $p,b$
means $p^\dagger b=0$. Every word picking an Alice direction per input must
hit every slot of some Bob input, which we say blocks the word. Call the
slots of one input a group. No pair of distinct directions on a side can
share two distinct hits, by uniqueness of the common perpendicular.

If $p,q$ hit a whole Bob group between them, then
$$p^\dagger Gq=\sum_b(p^\dagger b)(b^\dagger q)=0.$$
They cannot jointly miss exactly one slot of another group. Call them
forced partners. Two distinct directions cannot have two common forced
partners since $G$ is invertible. If $p$ misses just one slot $b$ of a
group, then $Gp$ is parallel to $b$ by the same sum. Two partners of $p$
hit by $b$ also imply this parallelism. In either event $p$ must miss $b$
and every partner of $p$ must hit it. Further, a complete ternary Bob
group is orthogonal in the $G^{-1}$ metric, since whitening gives three
rank-one terms summing to $I$. If $p$ hits two known $G^{-1}$-orthogonal
partners of $b$, again $b$ is parallel to $Gp$ and all those partners must
be hit by $p$. These tests also apply with parties interchanged, using $I$
for the sum of the Alice terms.

Write $r$ for the number of ternary Alice groups through $X$. In each
such group the two private directions other than $X$ lie in $X^\perp$.
All $2r$ are distinct. Since $r\ge2$, no Bob slot can hit two of them,
as it would hit all. Any $p$ with two private forced partners must have
$Gp$ parallel to $X$, possible for at most one direction and impossible
for a private direction by positivity. Thus the forced pairs among
private directions form a matching. Dually, the private slots of true
Bob triples through $Y$ lie in $(G^{-1}Y)^\perp$. The analogous restrictions
hold once two such groups are known. A collision of hits on the two private
slots of the first such group therefore rules out a second.

At most three Alice groups can contain $X$. Otherwise select it everywhere
possible and, at the one remaining group if any, pick a $p$ with
$p^\dagger GX\ne0$ by spanning. No group can block this word. Hence
$r=2$ or $3$. Keep all $r$ ternary groups and choose three non-$X$ directions
at each of the $m=5-r$ remaining groups, called ordinary groups. Such choices
exist even if a larger group contains $X$. Prefer $p^\dagger GX\ne0$ when
available among the non-$X$ directions. Thus at most $3-r=m-2$ ordinary
groups can have all three directions forced partners of $X$, since each
such group must actually contain $X$.

## Covering words containing X

`core.cpp` uses the $3m$ ordinary choices and one copy of $X$. Project
the hit graph onto these $3m+1$ directions, keeping a single Bob vertex
per distinct hit direction. Pad Alice degrees to two with dummy Bob
leaves. Connected components are alternating paths with Bob endpoints
and cycles of length at least six. The search enumerates multisets of
component lengths, coloring the Alice positions by ordinary group or $X$.
It takes paths up to reversal and cycles up to rotation and reversal,
sorts equal shapes, and renames ordinary groups under permutations
fixing the previous component strings up to their symmetries. The
lexicographically least representative of each orbit survives.

Try every choice of a Bob vertex as $Y$, and also no mark. Select $X$
at all $r$ ternary groups. The $3^m$ remaining choices give masks of
Bob vertices hit. Pick an unblocked word and try each subset of its mask
of size at least three as a complete Bob group. Delete blocked words and
remove the group's vertices except reusable $Y$ from all remaining masks.
A mask of size below three fails. Apply the geometric tests above and
remember collisions on private Bob slots. The branch following actual
blocking groups uses no dummy leaves. Each step uses at least two new
vertices among at most $2(3m+1)$, independently of the number of Bob inputs.

Discard unused vertices. `norm.cpp` relabels the recorded groups by
signatures, preserving both special directions. Only equal records are
merged. All future hit choices are made afresh subject to the recorded
incidences.

## Covering the words avoiding X

`full.cpp` tries the contacts of each private Alice direction on the
recorded Bob slots. Each can use up to two singleton columns respecting
the common-perpendicular and private-slot restrictions. These choices
are disjoint between private Alice directions. Order the pairs and their
members by symmetry. For each unblocked word the spare degrees
$2-\text{number of distinct recorded hits}$ must sum to at least three,
or two if the word already hits a recorded $Y$. When $r=2$ the two
chosen private directions must be forced partners if the ordinary
directions are saturated and the only reusable hit, if any, comes from
the private pair too. Test compatibility across all four pair choices.

Remove saturated directions from each missing word, retaining a marker
if the word hits a recorded $Y$. Keep inclusion-minimal masks, since a
future group blocking a smaller mask also blocks a larger one. Two
remaining directions without a marker force a pairing. If $Y$ is still
unknown, try all subsets of up to two available directions as its contacts,
including the empty set. Debit their degrees and mark each mask meeting
them. This preserves inclusion. Contacts involving $X$ are deferred for
new groups.

Choose a missing mask with the fewest available hits. Enumerate additional
complete groups blocking it. A marked mask may use $Y$. Every fresh
slot has one or two contacts among the remaining directions with at least
one in the mask. Try the full contact sets, respecting degrees, private
restrictions and uniqueness of common hits. Enumerate them in sorted order,
allowing repeated singleton sets. Debit the contacts, check forced pairs
and sole misses on known incidences, and recurse until all words are
blocked. Tests on new slots omit pairs involving $X$ at this stage.
The recursion allows any group size up to the available hits. There are
at most $3m+2r+1\le14$ selected directions, hence at most 28 occupied
Bob vertices and at most 14 chosen groups because each needs two fresh
vertices. This bound concerns the subcollection needed to cover the
chosen words. Further Bob groups may exist.

`reduce.cpp` relabels the results, preserving ordinary and private groups
separately. `check.cpp` restores all possible further $X$ contacts up
to degree two and applies the geometric tests in both orientations.
On Alice's side only complete groups are used for the completeness
identities. Words with $X$ chosen at a nonempty subset of the $r$ ternary
inputs already contain the hits from choosing it at all of them.

## Additional Alice answers

The ordinary groups may have further answers. Test one such answer at
a time in `check.cpp`. Its recorded contacts are any zero, one or two
eligible singleton slots subject to the same hit restrictions, or the
existing contacts of another copy of $X$ when $r=2$. With the new answer
fixed, test all ordinary choices on the other groups, and either $X$
at all ternary groups or every private choice. For an extra copy of $X$
it suffices to take the first alternative. Each missing word must pass
the spare-degree test with $X$ counted once.

If $Y$ is recorded, also require a simultaneous extension for these missing
words. For this necessary test one may keep three slots per further
blocking group. When a group has more than three slots, take three other
than $Y$, so only actual triples through $Y$ use its mark and their
private restrictions remain valid. The same recursion on contacts now
uses at most 15 Alice directions, hence at most 15 groups counting those
already recorded. The shortened groups are used only to screen options.
When no extra option survives at a group, the selected three directions
there form the whole group. Repeat the dual tests with this information.

## Projected quantum games

In `cases.py`, give each surviving option its own answer label,
summing effects with the same label and allowing zero for absent labels.
Recorded Bob groups are complete. The cross-party forbidden entries are
the recorded hits, including all occurrences of $X$ and $Y$. Within
either party's input one may merge an answer into another whose forbidden
set is contained in its own. This weakens the zero requirements while
preserving completeness. Duplicate inputs and inputs with a free Bob
answer may be dropped. A direct game is used when the recorded groups
block every word after these operations and no single extra needs a
further group.

`extra.py` deals with 243 remaining records.

* In 194, every missing word uses only answers whose two distinct
  incidences are exhausted, as checked by the verifier. A further group
  can reuse at most $Y$, so such a word cannot actually occur. At least
  one of its extra labels must be absent. Enumerate maximal subsets of
  extra labels avoiding these combinations. Any smaller choice is included
  by padding absent labels with zero.
* In 49, some word using one extra label $v$ is missing. No extra $X$
  occurs in these records. For **each** missing word with one extra label,
  the verifier checks that exactly one old direction $p$ has one spare
  incidence, with all others saturated and repeated $X$ counted once.
  If the word hits $Y$, it checks that a true triple through $Y$ is
  recorded. An omitted blocking group must use the spare incidence of
  $p$. Indeed, without it $v$ would need to hit three fresh slots, or hit
  both private slots of a second triple through $Y$, both impossible.
  The fresh direction hit by $p$ occurs in a unique group since only $Y$
  repeats on Bob's side. Thus **every** actual answer assigned to $v$
  requires this same group. Keep its slot hit by $p$, set aside $Y$ if
  the word hits $Y$ and the group contains it, and sum the other slots
  into one hit by every answer assigned to $v$. A reserved $Y$ slot can
  be zero when absent, and is hit by all recorded $Y$ users when present.
  If $v$ itself is absent, put the whole group sum on the slot assigned
  to $v$, with zero elsewhere. These auxiliary groups can be introduced
  independently for every such word. The verifier checks that they
  suffice even for all simultaneous choices of the extras.

Every projected game would therefore admit a quantum realization of
all its required zeros. To see this directly for the conditional matrices,
purify $G$ in an eigenbasis and use Bob effects
$(G^{-1/2}B G^{-1/2})^T$ for terms $B$ summing to $G$. The projected
Alice effects sum to $I$ and all required probabilities vanish.

## Exact contradiction and counts

Relabel with [Round 47's canonical forms](../../round47/heavy/keys.py).
The verifier matches the generated key set exactly to `loss.jsonl.gz`
and checks a positive lower bound for the sum of forbidden probabilities
of each game using [Round 44's integer checker](../../round44/loss.py).
Both joint and conditional Gram certificates use integer positive
definiteness tests and rational lower bounds. The smallest certified
bound on these projected games is $1/2163061$, contradicting simultaneous
zeros. This number refers to the projected games only.

| Stage | $r=3$ | $r=2$ |
|---|---:|---:|
| Initial colorings | 415 | 28,368 |
| Relabelled covers containing $X$ | 148 | 313,347 |
| Complete cover leaves | 155,726 | 605,099 |
| Relabelled projections | 5,262 | 72,156 |
| Restorations of $X$ | 5,262 | 72,216 |
| Passing geometry and extra tests | 2,041 | 54,356 |
| With possible extras | 0 | 29,829 |
| Residual records | 0 | 243 |
| Direct keys | 1,112 | 19,676 |
| Keys from residual records | 0 | 152 |

The union has 20,839 distinct keys, with 13,862 joint and 6,977 conditional
certificates. The two projection archives encode groups as lists of
nonzero contact masks terminated by zero. Bits starting at zero index the
$3m$ ordinary Alice directions, bit 9 is $X$, bits 10 through $9+2r$ are
the private directions, and bit 16 marks $Y$.

