# Five inputs with both high-degree directions opposite

**Claim.** Suppose Alice has five inputs, Bob has any finite number,
no direction repeats within either party, every Alice direction has
degree at most two and at most two Bob directions have degree above
two. A perfect two-qutrit strategy then admits a perfect classical
response. Use the [full refinement](../../round43/COARSE.md) and count
degrees in the full zero graph. No spectral or projectivity restriction
is needed.

## Reducing the classical search

Work by contradiction at full marginal rank. Alice's directions span
at every input, as do the conditional columns at each Bob input.
Choose three Alice positions per input such that no one Bob column
is perpendicular to all three. An independent triple always works.
Among **all** selections satisfying this no-common-column test, minimize
the total number of unordered pairs of selected Alice positions
sharing a Bob neighbour. Include pairs across inputs as well as within.
This choice, which need not itself span, is used again below.

Pad the degree of every Alice position to two with private dummy
columns. This does not change the objective. Each selected position
is now an edge between two columns. The graph on columns is simple
because a rectangle of zeros on four distinct party-labelled directions
is impossible. Let $h$ be the number of columns incident to at least
three **selected** positions. It can be 0, 1 or 2. Keep even columns
that will eventually have no role in the classical cover.

A word chooses one selected answer at each Alice input and hits the
union of their column pairs. Some whole Bob input must lie in this
union, or Bob can respond to the word. Take arbitrary triples in all
Bob inputs for a first pass. All words still fail. Delete the $h$
high columns from those triples and work in the bipartite graph
on positions. Its maximum degree is two. A classical response here
would work in the original game too.

By the [Round 46 chain argument](../../round46/sparse/PROOF.md#chain-argument)
some $k>0$ whole groups after deletion have nonzero homology at weight
$k-1$. If these groups lost $t$ positions, then among their $3k-t$
vertices there must be at least $3-t\ge3-h$ cycles of length one
modulo three. Indeed, only such cycles save a third relative to
one third of the vertex count. Isolates are impossible. Each cycle
uses at least five columns by bipartiteness and the missing rectangle.
Its vertices have degree two already, so it is also a full component
on the padded selection before deletion. In particular, the 30
incidences reach at most

$$30-5(3-h)-2h=15+3h\le21$$

columns. The bound counts the excess degree on cycles and on high
columns separately. At most seven disjoint whole Bob inputs can be
needed to block these words, irrespective of the original input count.

### A restriction when there is just one such cycle

If $h=2$ and the padded selection has just one exceptional cycle,
then $t=2$, the witness includes that entire cycle, and all other
components of the witness have order divisible by three. This follows
by equality in the weight bound. A path of order one modulo three
has no homology, and a path or cycle of order two modulo three
would increase the required weight by one third.

Before grouping columns into triples, `possible` in [search.cpp](search.cpp)
tries all unions of Alice groups including the cycle, then all subsets
of ordinary columns on each remaining piece. The routine `runs` tests
the induced component orders, including isolated vertices. Append
both high columns and all cycle columns. This gives a list of possible
sets of Bob columns in the witness **before** deletion. No triple
in a witnessing cover can straddle this set and its complement.
A column outside the padded selection could only be isolated in
the witness and hence is never necessary. We impose this restriction
only in the first pass.

## Exhaustion and recovery of measurements

Cut the simple graph at its high columns $x,y$. Apart from cycles,
its pieces are paths between leaves, from a high column to a leaf,
or between high columns, allowing a return to the same high column.
Cycle and return lengths are at least three edges. At most one
length-one $xy$ piece is possible. The program lists sorted multisets
of pieces of total length 15, up to exchanging $x,y$, with the required
degrees and cycle count. It colours the edges with the five Alice
input labels, three times each. It keeps canonical rotations and
reflections of cycles, reverses paths with interchangeable ends,
sorts identical pieces by their colour words, and prunes by label
permutations preserving each preceding coloured piece up to its
symmetries. These tests retain a lexicographically first colouring
in every orbit. Finally it checks the no-common-column condition.

For the 243 Alice words, take a smallest remaining hit set and try
each contained triple. Remove all words it blocks, and erase its
columns from the remaining sets because Bob has no repeated direction.
A residual set of size below three fails. Stop on the first complete
cover for each graph.

| $h$ | Colourings | Pass triple test | Search nodes | Retained graphs |
|---:|---:|---:|---:|---:|
| 0 | 1,206 | 1,206 | 460,836 | 8 |
| 1 | 67,765 | 65,523 | 24,482,976 | 15 |
| 2 | 115,777,560 | 106,239,275 | 772,429,838 | 2,713 |

For all 2,736 retained graphs, `lift` starts over without the
witness restriction. Branch on **every** subset of size at least
three in the chosen word, specified by its three least bits and
an arbitrary subset of larger bits. In particular an actual cover
by whole Bob inputs can follow this search until every word is
blocked. Unused inputs can be set aside. The 1,704,934 nodes give
21,188 covers, all with only triples. Of these, 2,103 use four
inputs and 19,085 use five.

### Restoring Alice's unselected answers

For one extra Alice answer $y$ in group $g$, [recover.py](recover.py)
tries all pairs of columns, including up to two fresh columns outside
the padded graph. They need only be named for this one test. The
pair must be new and can promote at most $2-h$ columns of degree two.
Let $d$ be the selected degrees, with zero on fresh columns.
For every $v\in g$ that $y$ could replace while preserving the
no-common-column test, minimality requires

$$
 \sum_{z\in y} d(z)-|v\cap y|\ \ge\
 \sum_{z\in v} (d(z)-1).
$$

The left counts pairs gained after removing $v$, the right pairs lost.
For each word on the other four groups that survives with $y$, erase
all columns of the chosen Bob inputs. Any remaining obstruction must
come from disjoint new whole inputs. Try covering those residual sets
by arbitrary disjoint triples as above. In fact every surviving $y$
has **no** residual words. The verifier checks this assertion.

Add all surviving answers simultaneously, even mutually incompatible
ones, projecting to the chosen Bob inputs. Within a group absorb a
stronger forbidden set into any contained weaker one, and merge
identical Bob columns within inputs. These operations preserve a
perfect quantum strategy by adding the corresponding effects.
Answers absent from the actual strategy may have zero effect.
A direct word check verifies that each enlarged game still has no
classical response even with several extra answers used together.

[Canonicalization](../../round47/heavy/keys.py) leaves 3,066 keys.
For every key, [verify.py](verify.py) checks positive loss in exact
arithmetic by [Round 44](../../round44/loss.py). There are 2,975
joint and 91 conditional certificates, with smallest value
$63/250000$. Thus none of the original strategies can have been
perfect. This minimum concerns the auxiliary games only.

## Replay

From Round 49 run `python3 -B bob/verify.py --workers 12`. It compiles
the C++17 enumeration, compares the full graph list to `graphs.txt.gz`,
restores the inputs and matches the keys exactly to `loss.jsonl.gz`.
`--quick` trusts only the saved first-pass list. `--export PATH` also
writes the sorted games for [certificate discovery](../../round47/heavy/propose.py).

