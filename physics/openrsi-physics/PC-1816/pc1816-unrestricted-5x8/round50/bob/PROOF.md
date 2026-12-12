# Two repeated Bob directions with at most three incidences in total

**Theorem.** Alice has five inputs and Bob at most eight. In a
[full rank-one refinement](../../round43/COARSE.md) with parallel
directions combined within each input, suppose precisely two directions
$x,y$ repeat, both on Bob. No direction has more than two distinct
perpendiculars on the opposite side. If either $x$ or $y$ has at most
one, the support admits a deterministic response. This holds for
arbitrary shared two-qutrit states and finite POVMs.

## Selection

Use the [small-rank reduction](../../round45/bounds/PROOF.md#reduction-to-a-finite-cover).
Alice vectors have rank-one sum $I$ at each input. Bob's conditional
vectors have common sum $G>0$. An Alice choice *hits* each Bob
direction perpendicular to it. Assume for contradiction that every
word of five choices hits some Bob input in full. If $x$ has no
neighbour, remove its inputs and apply [Round 47](../../round47/copies/eight/PROOF.md).
Each removed input can answer $x$. The same applies to $y$.

Call $x,y$ marks. An ordinary direction on Bob is used only once.
Every Alice direction hitting a mark is called a contact. There
are at most three contacts. At most one hits both marks by uniqueness
of the common perpendicular. Select three Alice answers per input,
retaining **every** contact. Among such selections minimize the number
of pairs sharing an ordinary neighbour. Pad all Alice degrees to two
using separate new ordinary leaves. This adds no shared pair.

A true triple is a whole three-direction input. After whitening by
$G^{-1/2}$ each true Bob triple becomes an orthonormal basis. At
most one true triple contains both marks, since two would repeat the
third direction. If at least two true triples contain the same mark,
all their remaining directions are distinct and in one plane. No
Alice direction can hit two of them, since it would hit all of them.

## First pass

[search.cpp](search.cpp) records padded incidence graphs, including
ordinary columns that may never be used. The profile code for a
single Alice input is $a+3b+9c$, for $a$ contacts hitting $x$ only,
$b$ hitting $y$ only and $c$ hitting both. The character after 9 is
`:`. The [driver](verify.py) enumerates all possibilities with both
degrees positive and sum at most three, up to permutations and
interchanging the marks.

| Profile | Ordinary colourings | Graphs before isomorphism reduction |
|---|---:|---:|
| `40000` | 205,535 | 1 |
| `90000` | 34,672 | 95 |
| `:0000` | 205,535 | 320 |
| `31000` | 1,000,750 | 365 |
| `91000` | 1,000,750 | 1,627 |
| `41000` | 2,127,496 | 13,119 |
| `61000` | 2,127,496 | 15,857 |
| `31100` | 4,284,526 | 30,372 |
| `50000` | 245,271 | 35,100 |

Begin with the $15-d$ selected Alice answers avoiding both marks,
where $d$ counts contacts. With their ordinary Bob neighbours they
form paths with Bob endpoints and cycles. There are no four-cycles.
Call a cycle exceptional when its length is one modulo three. Its
Alice length is then $5,8,11,\ldots$. Write $b$ for their number.

We need $b\ge3-d$. Indeed, fix the marks on every Bob input that
contains one, removing the contacts. The remaining words must
still be blocked by inputs containing neither. The
[chain argument](../../round46/sparse/PROOF.md#chain-argument)
requires the indicated number of cycles. A cycle persists upon
restoring the other incidences because the degrees on it are
saturated. With an empty Alice list the bound is vacuous.

Enumerate multisets of signed component sizes, using negative Alice
length for paths. Colour the Alice vertices by input, using reversals,
cycle rotations, order among equal components and permutations of
equally marked inputs preserving preceding components. A least
representative of each orbit survives. At every stage a word is
represented by the union of its hit columns. Pick an uncovered word,
branch on a blocker within its remaining set, remove covered words
and erase used ordinary columns from other sets.

1. Cover words hitting neither mark using disjoint ordinary triples.
2. Add the $x$-only contacts successively, testing words avoiding $y$.
   A contact can use a remaining ordinary leaf or a fresh position.
   Two $x$-contacts cannot use the same ordinary position. Branch
   on ordinary triples and on $x$ with an ordinary pair. Enforce
   the private plane condition on the pairs. Then do the same for
   $y$-only contacts with $x$ avoided. A new leaf of an $x$-contact
   may also be used by a $y$-contact. Both stages retain the already
   selected blockers. If the old ordinary hits of a new word do not
   suffice for a further pair, its new incidence must complete a
   chosen blocker or supply a missing free position.
3. Add any contact hitting both. For words hitting both marks,
   try disjoint ordinary pairs, allowing also at most one singleton.

These relaxations contain every real cover. In step 2 an input
blocking a pivot has at least three ordinary positions or is a true
triple through the indicated mark. In step 3 only a true triple
through both marks could have fewer than two ordinary positions.
Dropping positions can only increase blocking.

For the reservation of marked pairs in step 2 let $d_y$ be the number
of contacts hitting $y$. Consider the final cover of the words
avoiding $y$, at the end of the $x$ stage. If it uses $r$ pairs with
$x$, delete all but one occurrence of $x$ when $r>0$. The total
deficit below three is $d_y+\max(0,r-1)$. There can be at most
$b+\delta$ exceptional cycles, where $\delta=1$ if there are two
$x$-only contacts and zero otherwise. A new cycle must go through
$x$. With $r=0$ no new cycle is possible, since each contact has
just one ordinary incidence. For $t=3-b-d_y>0$ the chain bound thus
requires $r\ge t+1-\delta$. The same reasoning applies to the
$y$ stage. These reservations are disjoint.

[reduce.cpp](reduce.cpp) uses [canon.hpp](canon.hpp) to label the
fifteen vertices by input triples, flags for each mark, and adjacency
for shared ordinary positions. All other ordinary positions are
leaves determined by padding. Equal keys supply an explicit
isomorphism. There are 96,856 first-pass graphs and **50,424**
representatives in [graphs.txt.gz](graphs.txt.gz).

## Whole measurements

[lift.cpp](lift.cpp) starts again with all 243 words. At each pivot
try **every subset of at least three** remaining hit columns. Reuse
only the marks. The search enforces the true-triple conditions above
and these necessary tests on each whole group $T$.

* If an Alice choice $p$ misses just $v$ in $T$, then $Gp$ is parallel
  to $v$, by expanding the common sum. This determines which other
  choices $q$ satisfy $q^\dagger Gp=0$.
* If $p,q$ miss no common column, that inner product is zero. If
  they miss exactly one common column it is nonzero.
* Two distinct $Gp$ probes cannot have two distinct common
  perpendiculars. If $Gp$ has three or more known perpendiculars,
  no Bob column can hit two of them. It would be parallel to $Gp$
  and have degree at least three.

The search can stop once every selected word is covered. This yields
**322,422** covers. Every recorded group is whole when following a
real strategy. No optional copies have to be restored.

[extras.cpp](extras.cpp) now tests a possible extra Alice answer at
each input. It avoids both marks. Its two padded incidences can use
columns of current degree one or fresh positions. Disallow a second
common perpendicular. Replacing any selected noncontact cannot reduce
the chosen pair count. In addition, whenever a replacement leaves
both marks hit, its graph must occur in the whole-cover list for
**some** profile, possibly with exchanged marks. This argument also
applies when replacing a contact, without the pair-count test. The
first pass and lift required only the selected incidences, so they
apply to these other selections even when some contacts are omitted.

For each candidate test all words obtained with the other four
selected triples. Require a cover of the residual words within the
remaining input budget, reusing only marks. Apply the true-triple plane rule
to the candidate and selected answers together, and enforce consistent
sole misses and zero versus nonzero pair constraints on all these
groups. Recheck the plane rule whenever the simultaneous search adds
a further group.

## Simultaneous additions

[complete.py](complete.py) starts with all candidates, describing each
by its old hits and capacity for fresh hits. Original selected answers
are compulsory. At each node project onto the recorded Bob groups
and both marks. A candidate can be dropped if some word using it and
four selected answers has insufficient remaining hits to reach three
at a new input. With one input left the same three positions must be
available for every such residual word for this candidate. With none
left, every such word must already be covered.

Use the [Round 48 compression and relaxation](../../round48/bob/enlarge.py).
Within an input one can transfer an effect to a slot with a subset
of its forbidden pairs. If the projected answers are all covered,
this gives a quantum test by adding null effects at absent candidates
and combining equal answers. The relaxation drops inputs or individual
prohibitions only while retaining coverage.

Otherwise take an uncovered projected word. Branch on the absence
of any optional projection in this word, deleting all its candidates.
In the remaining case all projections occur. Use a selected answer
wherever one is available with the indicated projection. Try each
possible witness for the other projections. A real word of these
answers must hit a new whole input. Enumerate every subset of
available old hits, allowing reuse of the marks, and every number
of fresh slots within the total capacity, requiring at least three
slots in all. For a sole optional projection with one input left,
intersect the hits from every residual choice of the four compulsory
inputs before adjoining the extra answer's other possible hits.
Name fresh positions in order of appearance. Expand every candidate
by all allowed subsets of the newly named positions and debit its
capacity accordingly. This contains the true list, including any
coincidences. Each branch adds an input or removes candidates.
An input using any unnamed ordinary position cannot be one already
recorded, and the eight-input bound ensures termination.

## Replay

The completion search visits 644,066 states and produces 507,496
tests before relabelling and deduplication. The 31,590 distinct
keys agree exactly with the [archive](loss.jsonl.gz). The
[integer verifier](../../round44/loss.py) certifies 1,676 joint
and 29,914 conditional lower bounds. The least bound on the sum
of forbidden probabilities in an auxiliary game is $1/22220077$.
All are positive. This contradicts perfect play on the original
support, which would supply a perfect realization of at least
one of the auxiliary games.

Run `python3 -B verify.py --workers 12` from this directory with
a C++17 compiler. Using `--quick` takes only the 50,424 incidence
graphs from the archive, then regenerates the whole covers, checks
all extra outcomes, compares the key sets and replays every integer
certificate. The full search partitions colourings into 29 shards
by their generation index. Their assembly order is fixed in the
driver because the first member of each isomorphism class supplies
its labelled representative. Use `--export PATH` to write the
keys instead of checking the certificates.
