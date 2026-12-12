# One true Bob triple suffices for a two-cycle reduction

**Theorem.** Alice has five inputs and Bob any finite number. In the
[full two-qutrit refinement](../../round43/COARSE.md), suppose a direction
$x$ on Bob has at least three distinct Alice perpendiculars. All other
directions on both sides occur at only one input each and have at most
two opposite perpendiculars. Allow $x$ at arbitrarily many inputs, at
most one of which has exactly three distinct directions. Then the
quantum support has a deterministic classical response for every shared
state and all finite POVMs.

## Reduction to the earlier enumeration

As in [Round 47](../../round47/heavy/PROOF.md#two-cycles-on-whole-inputs),
remove singular marginals by the small-support argument. Join
perpendicular directions in the full-rank model with Alice sum $I$
and Bob sum $G>0$. Delete $x$ at every Bob input of size at least
four. The resulting trimmed inputs have at least three slots each.
They suffice for finding a response. We postpone every quantum test
until the omitted outcomes have been accounted for.

Suppose no response exists. Delete the last $x$ if present and apply
the [chain argument](../../round46/sparse/PROOF.md#chain-argument).
Let $e$ count excess slots over ternary size in the witnessing groups
just before that last deletion. Let $t$ indicate inclusion of the
group of the last $x$. The number $b$ of cycles of length one modulo
three satisfies
$$
    3+e-t\le b,\qquad 5b\le15+e.
$$
Thus $e\le1$ and $b$ is two or three. Three cycles use all five
Alice inputs and leave at most one slot outside the cycles. The cycle
slots are saturated even in the original graph, so this is impossible
with at least three neighbours of $x$. Consequently $t=1$, $e=0$ and
$b=2$. The last occurrence belongs to a true triple. Both cycles have
length ten, since any larger option uses at least thirteen Alice
positions and leaves at most two neighbours of $x$. They touch at
least four complete Alice triples. All Bob groups meeting the cycles
are triples **after trimming**.

Retain three slots at the fifth Alice input if it is larger, choosing
them to preserve at least three neighbours of $x$ overall. The same
argument applies to **any** such selection. Any subfamily of trimmed
Bob groups blocking all selected words still needs those two cycles
and the group of $x$. Indeed a third cycle would require fifteen
Alice slots disjoint from the neighbours of $x$, and deleting groups
cannot create new cycles in a degree-two graph. All useful trimmed
Bob slots have selected neighbours. The ten cycle slots and at most
$10-3+1$ further slots give at most 18 reached Bob positions, so the
eight-group search limit suffices for any number of original inputs.

This is exactly the Bob branch of the
[Round 47 cover enumeration](../../round47/heavy/PROOF.md#generating-the-covers).
The replay uses its graph generator and C++ search on 252,960 graphs
with input names, visiting 92,077,778 nodes. The 13,230 leaves give
10,274 distinct labelled records. All have exactly four Alice inputs
meeting the cycles. Call them the fixed inputs. The remaining Alice
input is free to vary, including all originally unselected answers.

| Fixed neighbours of $x$ | Total selected neighbours of $x$ | Records |
|---:|---:|---:|
| 0 | 3 | 9,830 |
| 1 | 4 | 348 |
| 1 | 3 | 96 |

## Varying the fifth input

If no fixed answer meets $x$, the fifth input has at least three
neighbours $p,q,r$ of $x$ and some non-neighbour $y$ by spanning.
Try $p,q,y$ at that input, keeping all trimmed Bob groups including
the true triple. Now every degree is at most two. Nonexistence of
a response forces three ten-cycles by the chain bound. These saturate
all fifteen Alice positions.

Switch $q$ for $r$. Once again three ten-cycles must saturate all
positions. In the first selection the other Bob neighbour of $q$
besides $x$ also met an unchanged Alice position. That position still
has both incidences, so the Bob neighbour must still be on a cycle.
It cannot meet $r$ because its two distinct neighbours in the first
selection already exhaust its degree in the original graph. This
contradiction settles the first row.

With one fixed neighbour, select two further neighbours $a,b$ on the
fifth input and a non-neighbour $y$. This always brings the selected
game to the last row, including when the preceding selection had
degree four. All 96 resulting records have five trimmed Bob triples.
The twelve fixed Alice slots and $y$ have degree exactly two into
these recorded groups. In particular no other Bob group can block
a word formed from the four fixed inputs and $y$. Its only possible
neighbour-bearing direction is a copy of $x$.

## Whole measurements

Suppose a further fifth answer avoids $x$. Again no outside group
can block a word with that choice. After removing copies of $x$,
there are at least three outside slots and the new answer has degree
at most two. In the five recorded groups the new answer can meet only
Bob slots of degree one. Try every subset of size at most two, excluding
pairs already sharing a neighbour by the four-cycle prohibition. For
each subset some word on the four fixed inputs remains unblocked,
even in the trimmed groups. Thus $y$ is the sole non-neighbour of $x$
in the full fifth input.

Merge all fifth answers other than $y$ into a single answer with its
one required zero at $x$. Merge Bob outcomes having equal resulting
masks within the same group. For each record try all 16 subsets of
the four groups other than the true triple for restoration of $x$.
Test every word on the merged inputs. For words using $y$, the actual
restoration must still block all words since outside groups cannot
help. For words using the merged answer the verifier checks directly
that the trimmed table already blocks them even with only its one
required zero. Extra copies of $x$ preserve that property.

Only the empty restoration survives in every record. Thus the five
Bob inputs are whole and so are all Alice inputs. Four distinct
canonical tables remain. Each admits an [integer joint certificate](loss.json.gz)
of strictly positive total forbidden probability by the
[Round 44 method](../../round44/loss.py), with smallest bound
$67261/1000000$. This proves the contradiction on the recovered
measurements.

Run `python3 -B verify.py` here with Python 3.9+ and a C++17 compiler.
[The verifier](verify.py) accepts `--workers N` and uses only the standard
library for the Python replay. For optional discovery, use
`--export /tmp/games.json` and
`python -B ../../round47/heavy/propose.py /tmp/proofs.jsonl /tmp/games.json 4`
with the [Round 44 dependencies](../../round44/requirements.txt).
