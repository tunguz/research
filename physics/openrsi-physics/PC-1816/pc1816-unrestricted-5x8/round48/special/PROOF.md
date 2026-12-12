# Four inputs and one exceptional direction

**Theorem.** Suppose one party has at most four inputs, with any finite
number on the other side. Use the [full rank-one refinement](../../round43/COARSE.md)
of a two-qutrit strategy and combine parallel summands within each input.
Count directions separately on the two sides. Suppose every direction
except possibly a single $x$ occurs on only one input and has at most two
distinct perpendicular directions opposite. The multiplicity and degree
of $x$ are unrestricted. Then the support admits a deterministic
classical response. The result applies to arbitrary finite POVMs and
all shared states.

## Common reductions

[Singular marginals](../../round45/bounds/PROOF.md#reduction-to-a-finite-cover)
already give a response. In the full-rank model the measured Alice rays
have rank-one matrices summing to $I$ at every input and the conditional
Bob rays have sum $G>0$. Call the four-input side Alice, padding with
unconstrained labels if necessary. Equivalently, for fewer than four
inputs one may add generic projective measurements avoiding all existing
rays and opposite perpendiculars. There are only finitely many conditions
to avoid, each of measure zero for a random basis. Join perpendicular
pairs of directions by edges. A word selects one Alice ray per input.
A Bob input blocks that word if every one of its rays has a selected
neighbour. A classical response exists exactly when some word is
unblocked. No two vertices on a side can share two neighbours by
uniqueness of the common perpendicular in dimension three.

An input of three distinct rays is called a true triple. Opposite the
exceptional $x$, every input has at least one non-neighbour. At most one
input has exactly one. Indeed, if the fixed sum on that side is $M$,
applying it to $x$ shows that the sole non-neighbour is proportional
to $Mx$ and cannot repeat.

First suppose that $x$ occurs in at most one true triple. Omit it at all
inputs of size four or more. The
[Round 47 one-direction argument](../../round47/heavy/PROOF.md#two-cycles-on-whole-inputs)
still applies at four inputs. To spell this out, delete the last $x$
if present. Failure of a response requires a collection of whole
remaining groups witnessing the [chain obstruction](../../round46/sparse/PROOF.md#chain-argument).
Write $e$ for their total excess over ternary size before that last
deletion, and $s$ for the indicator that they include its group. There
are $b$ whole cycles of lengths one modulo three satisfying
$$
    b\ge 3+e-s,\qquad 5b\le 12+e.
$$
Thus $s=1$, $e=0$, $b=2$. Both cycles have length ten and are saturated.
All four Alice groups are included. If $x$ belongs to Bob it can now
have only two neighbours, and restoring it yields a degree-two graph
where three cycles would be needed. If $x$ belongs to Alice, just one
other Alice vertex remains outside the cycles. There are no isolated
vertices in the witness. The Bob count there is divisible by three
and between ten and twelve, so two further Bob vertices both meet
that one Alice vertex. Restoring $x$ inside the witness again gives a
response by the chain bound. Outside Bob inputs can avoid $x$, since
all other Alice vertices are saturated. The same argument with no
last deletion rules out a failure without $x$.

Henceforth $x$ belongs to at least two true triples. Their other
directions are called private. They are all distinct and lie in a
common plane, since whitening the fixed sum on that side makes the
triples orthonormal bases sharing one direction. No opposite ray
can meet two private directions. It would then meet all of them,
contrary to its degree bound.

## Repetition on Alice

If $x$ occurs at three or more inputs of any sizes, choose it throughout.
At the one remaining input if present choose an $a$ with
$x^\dagger G a\ne0$, possible by spanning. Every Bob input has a ray
nonorthogonal to both, by expanding the displayed quantity using that
input. Thus only two occurrences need attention, both true triples.

Keep arbitrary triples at the two other Alice inputs. At each Bob input
keep three rays preferring non-neighbours of $x$. At least one per
triple is a non-neighbour, and at most one triple can have only one.
[small.cpp](small.cpp) tests 45 words, the 36 using both private pairs
and the nine choosing $x$ twice. Each Bob slot is encoded by its one or
two Alice neighbours, at most one private. A slot with no neighbour
makes that input unnecessary. Two slots may have the same singleton
neighbourhood, while each two-element neighbourhood is used at most
once. Generate all triples of such slots that block any test word,
subject to the degree limits and the requirement on $x$.

There are 31,223 candidate triples. Count incidences other than those
at $x$ as cost. A triple of cost one through six blocks respectively
at most $0,0,9,12,12,14$ of the 36 private words. In particular the
number remaining must be at most three times the remaining cost budget,
initially 20. The recursion selects an unblocked word with fewest
available incidences, rejecting if fewer than three remain, and branches
over every triple that blocks it. It tracks used incidences, used
two-element neighbourhoods and whether the unique possible triple
meeting $x$ twice has been used. At the first word, choosing $x$ twice,
keep only the least triple under the 64 relabellings preserving that
word, both private pairs as an unordered collection, and both ordinary
inputs as an unordered collection. Applying such a relabelling to an
entire cover preserves feasibility. The 70,191,833 nodes yield no cover.

## Repetition on Bob

Choose three Alice slots per input, preferring non-neighbours of $x$.
Let $X$ be the selected neighbours. Call words avoiding $X$ free words.
The possible nonzero profiles of $|X|$ by input are permutations of
$1^i0^{4-i}$ for $1\le i\le4$ and $2,1^i,0^{3-i}$ for $0\le i\le3$.

Each true Bob triple containing $x$ that can block a word gives a pair
of private slots. The two neighbourhoods in each pair are nonempty
sets of one or two Alice slots. All such sets across all pairs are
disjoint by the common-plane observation. Each contains at most one
element of $X$ by the four-cycle prohibition. If there are no such
useful triples, discard the useless ones and drop $x$ from every
larger input. The remaining repetition-free degree-two graph on the
selected Alice triples and at least ternary Bob groups gives a response
by the chain bound. This also settles $X=\varnothing$.

For every other Bob input select three slots other than $x$. If $x$ is
absent from the original input, include a $b$ nonorthogonal to $x$.
This triple cannot block every free word. Indeed, at an Alice input
with three selected non-neighbours, $b$ hits at most two. When there
are fewer, all the non-neighbours were retained and their span contains
$x$, by applying the full Alice sum $I$ to $x$. Again $b$ must miss
one. These choices give a free word missed by the triple.

Consequently, if a selected ordinary triple hits every free word, it
comes from an input with $x$ available. Remove all free words from
its blocking set. At every input these rules still give an upper bound
on the words the full input can block.

[search.cpp](search.cpp) first enumerates nonempty collections of useful
private pairs, up to six pairs. Keep the lexicographically least sorted
collection under permutations of Alice inputs and their answers
preserving $X$. Every prefix of a least collection is least, since
a reduction of the prefix would also reduce the full sorted collection.
For each such collection branch over ordinary triples to cover the
remaining words. A private slot or an ordinary slot of size two consumes
its entire two-element neighbourhood, which cannot occur again.
Charge the incidences of $X$ once and allow each Alice slot at most
two incidences overall. As above branch on a word of minimum remaining
capacity. The code checks that each ordinary triple blocks at most
$9/2$ words per incidence, so the same bound applies to all unblocked
words using the remaining budget.

| Neighbour counts | Private collections | Ordinary search nodes | Covers |
|---|---:|---:|---:|
| 1000 | 6,732 | 7,663,669 | 0 |
| 1100 | 65,652 | 4,268,227 | 0 |
| 1110 | 118,338 | 1,033,638 | 7 |
| 1111 | 65,685 | 131,420 | 4 |
| 2000 | 11,835 | 3,168,081 | 0 |
| 2100 | 121,156 | 2,380,868 | 0 |
| 2110 | 282,257 | 835,273 | 3 |
| 2111 | 191,964 | 157,774 | 2 |

## Recovering all outcomes

All 16 surviving covers have three private pairs and two ordinary
triples. Every selected Alice slot is saturated. Thus no outside Bob
input can block a selected word, as its only possible neighbour-bearing
slot is $x$. Each ordinary triple is needed for a free word missed by
the other. It must already be a whole Bob input because a further
slot would be $x$ or have no selected neighbour.

Now suppose an extra Alice answer exists at any input. Its at most
two neighbours cannot block any outside Bob input even in conjunction
with old Alice choices. The only possibility would be a true triple
containing $x$ and two private slots both adjacent to that extra answer,
forbidden by the common plane. Among the five recorded inputs the extra
answer can meet $x$ and slots of degree one only. Test every such set
of at most two neighbours, rejecting a pair with a shared old neighbour
or two private slots. In every trial some choice on the other three
Alice triples remains unblocked. Thus every recorded measurement is
whole. For each resulting $4\times5$ table a
[joint certificate](loss.json.gz) gives strictly positive total forbidden
probability by [integer elimination](../../round44/loss.py). The least
bound is $63233/1000000$.

Run `python3 -B verify.py` here with Python 3.9+ and GCC or Clang with
C++17 and 128-bit integers. The [verifier](verify.py) performs both
enumerations, all extension checks and the integer replays.
[Optional discovery](propose.py) regenerates the archive with the
[Round 44 dependencies](../../round44/requirements.txt).
