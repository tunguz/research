# A necessary incidence for every candidate in three families

Use the conditional formulation of [Round 43](../../round43/COARSE.md).
Refine Alice's effects into nonzero rank-one terms. On Bob's side refine
the positive conditional matrices on Alice into nonzero rank-one terms
$bb^\dagger$ with common sum $G$. If a deterministic answer works for these
refinements, its original labels work too. Thus any counterexample must
still have no deterministic response after refinement. The results here
are necessary conditions on **every** such refinement. The state and
both measurements may be complex. Arbitrary mixed states and any finite
numbers and ranks of Bob effects are allowed.

Choose a spanning triple of Alice rays at each input. In particular a
rank-one projective input supplies its own triple. A Bob **slot** is one
conditional rank-one summand at one input. Call the slot *multiple* if
its vector is perpendicular to at least two **distinct** rays among the
chosen Alice triples. A ray repeated by Alice counts once. The slot's
direction is then fixed by the two perpendicularities. Count slots with
multiplicity across Bob's inputs.

**Necessary numbers of multiple slots for a perfect quantum strategy with
no perfect classical response**

| Inputs | Alice has arbitrary POVMs, chosen spanning triples have no inter-input repetitions | Alice uses rank-one projective bases, allowing shared rays |
|---|---:|---:|
| 4×11 | at least 1 | at least 1 when at most one distinct ray occurs in multiple bases |
| 5×8 | at least 2 | at least 1 for every incidence type |
| 6×7 | at least 2 | at least 1 for every incidence type |

The first column applies to **each** such choice of triples. The same
bounds apply with fewer Bob inputs since the arguments use upper budgets.
The bounds concern slots. Two slots may belong to one input. These
results leave strategies with the requisite incidences open. In particular
they do not decide the unrestricted question. This test uses the zero
structure of the actual conditional rays. A solver that guesses which
Alice slots are proportional must respect that choice when applying it.

## A cover problem on Alice labels

The common sum $G$ is invertible in a possible counterexample by the
[small-support argument](../../round43/controls/RIGIDITY.md#proof).
A word chooses one of the selected rays on each Alice input. It suffices
to examine inclusion-minimal *sets* of labels in words. The same ray can
occur at several inputs, and exclusion depends only on which rays appear.

First suppose there are no multiple slots. If one conditional vector has
no perpendicular among the selected rays, that Bob setting excludes no
word, so discard it. Otherwise each vector has one target label. Write
$T_y$ for the union of these targets at Bob input $y$. It excludes
precisely the words containing $T_y$. We have $|T_y|\ge2$, since the
conditional vectors span three dimensions. For a two-label target
$\{a,b\}$, necessarily
$$
 a^\dagger G b = \sum_j (a^\dagger b_{yj})(b_{yj}^\dagger b)=0.
$$
Each summand vanishes by the target property. Relax any longer target
to an arbitrary three-element subset, which may only increase its
coverage. Thus we seek a cover by at most the allowed number of pairs
and triples, with restrictions on the pairs. This reduction permits
any number of conditional rays per input.

Let $H$ be the graph of selected target pairs. Here are the three tests
used in [verify.py](verify.py).

1. No neighbourhood in $H$ contains an entire chosen spanning triple.
   Otherwise $Ga$ would vanish at its center $a$.
2. There is no four-cycle. Indeed two distinct labels have independent
   $G$-images, whose common perpendicular is one line. Their common
   neighbours cannot include two distinct rays.
3. When Alice's triples are orthonormal bases, let $O$ be the graph of
   pairs in the same basis. For $h\in O(a)$ the neighbourhood $H(a)$
   cannot contain two distinct members of $O(h)$. They span $h^\perp$,
   so $Ga$ would be proportional to $h$, contradicting $a^\dagger G a>0$.
   This test is disabled for disjoint triples, so those cases allow
   arbitrary spanning triples and arbitrary Alice POVMs.

Repeated identical projective inputs may first be merged. If necessary
pad back to the stated count with fresh generic bases sharing no rays and
avoiding every existing Bob perpendicularity. This is possible since
only finitely many incidences are forbidden, each on a proper
measure-zero subset of the unitary group. A word surviving on the merged
family would answer every duplicate with the same label, and adding
inputs cannot make a previously excluded word survive.

## Exhaustive replay

A projective incidence profile is specified by the family of subsets of
input indices at which repeated labels appear. Two such subsets cannot
share two indices, since two orthonormal qutrit bases with two common
rays are identical. An index occurs in at most three subsets. Complete
the missing labels privately and reject any resulting $O$ with a
four-cycle by the common-perpendicular argument at $G=I$. The verifier
grows all families of subsets of size at least two, identifies permutations
of the input indices, and applies the four-cycle test to completed
profiles. Every one-subset extension of every representative is tried.
A permutation relating two partial families also maps all their possible
extensions. This covers every actual profile, even if a surviving
combinatorial profile has no realization.

At each cover node, pick an uncovered minimal word. Branch on all pairs
and triples in it still available. Later branches omit targets already
tried at this node, so a cover belongs to the branch of its first
target hitting this word. Pair additions undergo the tests above.
The sum of the largest remaining individual coverage counts up to the
budget is an upper bound even when the chosen targets overlap. The
verifier closes the node if this sum is too small. It checks a positive
control allowing a relaxed 27-triple cover on three disjoint triples.

| Inputs | Projective profiles tested | Search nodes | Relaxed covers |
|---|---:|---:|---:|
| 4×11 | 4 of 9 | 1,218,963 | 0 |
| 5×8 | 20 of 20 | 105,578 | 0 |
| 6×7 | 50 of 50 | 205,596 | 0 |

For 4×11 the four profiles are the disjoint case and one ray repeated
across two, three or all four bases. The five other profiles are
outside this test. The disjoint case of each row uses only tests 1
and 2. The two larger rows reproduce the profile counts of the
[earlier census](../../round12/shared_ray_exclusions/PROOF.md)
independently. No prior file or external solver is needed.

## Why one multiple slot still fails for disjoint triples at 5×8 and 6×7

Take a uniform random word, independently over the chosen triples. Now
every label belongs to a single input. Any prescribed pair of distinct
labels has probability at most $1/9$ of occurring together. With no
multiple slots the union bound already suffices. Suppose just one slot is
multiple, at Bob input $y$. If $y$ kills no words, discard it. If the
other slots there have at least two different singleton targets, its
coverage is again at most $1/9$. Both cases fail since there are fewer
than nine Bob inputs.

Otherwise all other slots at $y$ have the same target $a$ at input $x$.
There is at least one other slot since the conditional vectors span.
Choosing either of the remaining two labels at $x$ disables $y$. We
consider both branches, with the other inputs still uniform and independent.

Among the remaining settings count separately the two-label targets
containing one of these two alternatives and one label from a different
input. Each is active on just one branch. Let $k$ be the number of
other settings, counting any unused budget as empty. Each of these
$k$ settings covers at most $1/9$ conditionally on either branch. A
longer target still requires at least two further distinct labels when
it can fire. On the branch with fewer active two-label targets of the
separated kind, let their count be $d$. Then $2d+k\le n-1$, where $n$
is the Bob budget. To avoid those $d$ targets, omit their opposite
labels. No more than two labels at one input can be omitted by test 1.
Writing $d_i\in\{0,1,2\}$ for the distinct omissions at the other
$m-1$ inputs, we therefore need
$$
 \prod_i (3-d_i)\le k\,3^{m-3},\qquad \sum_i d_i\le d.
$$
The checker enumerates all these integers. No case survives at 6×7.
At 5×8 the only possibility is $k=3$, $d=2$, two omissions on the same
input, and equality at 27 words. Both branches must have exactly two
omissions. All three other settings must cover exactly nine words each
on **both** branches. Hence their targets avoid $x$ entirely and have
exactly two labels each.

On either branch the 27 surviving words fix the one remaining label on
the input with the two omissions. Three pairs, each covering nine words,
must all contain this fixed label. Their opposite labels must exhaust one
whole other input to make their masks disjoint. The checker independently
enumerates the possibilities, finding exactly three such covers according
to the choice of that other input. Each contradicts test 1. This proves
the two-slot bound.

Run `python3 -B verify.py` in this directory with standard-library
Python 3.9 or later. The continuous reductions are the arguments above.
The program replays the integer counts, incidence enumeration and
exhaustive cover tests.
