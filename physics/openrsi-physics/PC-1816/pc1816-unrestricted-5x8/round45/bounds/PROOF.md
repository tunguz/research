# How many Bob inputs need a slot perpendicular to several Alice rays?

**Round 45 theorem.** Consider arbitrary finite POVMs and any shared
two-qutrit state whose support predicate has no perfect classical response.
Decompose every Alice effect into rank-one summands. On each Alice input
choose any spanning list of their rays, with **all chosen rays distinct
across and within the lists**. Use the conditional matrices on Alice for
the Bob effects and decompose these too into rank-one summands. A Bob
**slot** is one nonzero such summand. Call it **multiple** if its ray is
perpendicular to at least two chosen Alice rays.

For every choice of these decompositions and lists, at least one of the
following holds.

* Some Bob input consists entirely of multiple slots.
* At least $K$ **different Bob inputs** each contain a multiple slot.

Use the largest applicable $K$. List lengths are sorted. An entry is a
coordinatewise lower bound, so 3344 means at least 3, 3, 4, 4 rays.

| Inputs | $K=1$ | $K=2$ | $K=3$ | $K=4$ | $K=5$ |
|---|---|---|---|---|---|
| 4×11 | 3333 | 3344 | 3455 | 4444 | 5555 |
| 5×8 | | | 33333 | 44444 | 55555 |
| 6×7 | | | 333333 | 444444 | 555555 |

The Bob input counts are upper bounds. For longer lists, take a spanning
triple and fill up to the stated size within each list. Every multiple
for this sublist remains one for the original lists. If $r$ is the minimum
number of slots at a Bob input, the theorem implies at least $\min(r,K)$
multiple slots. In particular $r\ge3$, so even disjoint spanning triples
require **three multiple slots at 5×8 and 6×7**, improving the
[Round 44 bound](../../round44/bounds/PROOF.md) of two. Three slots in
one input remain possible under this test. The theorem does not exclude
strategies satisfying either alternative or those lacking disjoint lists.

## Reduction to a finite cover

For a Bob effect $E$, let $B$ be the positive conditional matrix defined
by $\operatorname{Tr}(AB)=\operatorname{Tr}((A\otimes E)\rho)$. On each
Bob input these sum to Alice's marginal $G$. Refinement is legitimate
since a positive entry in the refined support gives a positive entry for
the original answers. A classical response within any selected lists
therefore suffices. The refined probabilities have the form
$|a^\dagger z|^2$ for Alice and Bob summands $aa^\dagger,zz^\dagger$.

Here $G$ must be invertible. To see this, compress to its support. In
dimension one, nonzero answers work. In dimension two write each nonzero
matrix as a positive scalar times $I+v\cdot\sigma$ in the Pauli basis,
with $|v|\le1$. Choose a unit direction avoiding perpendicularity to
every nonzero Alice vector and with nonnegative dot product against the
marginal vector. Alice's sum is the identity, so she can choose a
strictly positive dot product on any input with a nonscalar effect and
a nonzero scalar otherwise. Bob's sum is $G$, so he can always choose
a nonnegative dot product. The selected pairs all have positive trace
product since the only possible obstruction is a pair of antipodal unit
vectors. Thus full rank is necessary, and the slots at every Bob input
span three dimensions.

A word picks one label from each Alice list. A Bob input excludes the
word if every slot is perpendicular to some chosen label. All words must
be excluded. Discard inputs excluding no words. At every remaining input
each slot has at least one perpendicular label. A slot with exactly one
such label forces that label in every word the input excludes.

Suppose both alternatives fail. Every useful input has a forced label,
so under the uniform independent distribution it excludes at most
$1/\min_i s_i$ of the words, where $s_i$ are the list lengths. There
are at least $\min_i s_i\ge K$ useful inputs. Designate exactly $c=K-1$
of them as exceptional, including every useful input with a multiple.
Pick one forced label at each exceptional input. Delete all these labels
from their lists, allowing repeated choices. No exceptional input can
exclude any residual word.

At every other useful input the set of forced labels has size at least
two by spanning. Retain it if it is a pair. Otherwise relax it to any
three of its labels. This gives at most $n-c$ pair or triple targets,
where $n$ is the Bob budget. Each residual word must contain a target.
For any genuine pair $\{a,b\}$,
$$
 a^\dagger G b=\sum_j(a^\dagger z_j)(z_j^\dagger b)=0
$$
because every slot at this input is perpendicular to $a$ or $b$.
In the graph of pair targets a neighbourhood cannot include an entire
uncut list, since $Ga$ cannot vanish. Also two labels cannot share two
neighbours. Their independent $G$-images have only one common
perpendicular ray. There are no analogous restrictions imposed on triples.

## Testing the deleted words

Some residual covers still fit this relaxation. We test two situations
where their unused capacity is insufficient on the deleted words.
A search path records one input for each chosen target, and **spare**
counts every remaining nonexceptional input allowed by the budget.
This includes duplicates and targets that exclude no residual words.

### Concentrated deletions

Suppose $c\ge2$ different labels were deleted at one input $X$, leaving
only $a$ there. Each deleted label corresponds to its own exceptional
input. Because the original list spans, choose deleted labels $b_1,b_2$
so that $a,b_1,b_2$ are independent. At the exceptional input for $b_i$,
$$
 G b_i=\sum_j z_{ij}(z_{ij}^\dagger b_i).
$$
Expanding the nonzero determinant of $Ga,Gb_1,Gb_2$ shows that one can
choose slots $z_1,z_2$ respectively with $z_i^\dagger b_i\ne0$ and
$Ga,z_1,z_2$ independent.

Fix another input $Y$. Let $N$ be the labels there joined by chosen
pair targets to $a$, so all are perpendicular to $Ga$. Consider words
using $b_i$ at $X$, a label in $N$ at $Y$, and only labels nonperpendicular
to $z_i$. Such a word avoids all exceptional inputs. Its own is disabled
by $z_i$, and the others require a different label at $X$.

* If $|N|=1$, its label cannot be perpendicular to both $z_1,z_2$ as
  well as $Ga$. At least one such word exists by spanning elsewhere.
* If $|N|\ge2$, each $z_i$ is perpendicular to at most one label in $N$,
  and no such label is perpendicular to both. We can choose two different
  labels, one for each word. On every further list we can also choose
  distinct labels nonperpendicular to the respective $z_i$. Both sets of
  choices are nonempty by spanning. If they were the same singleton the
  other two or more labels would be common perpendiculars to $z_1,z_2$.
  Thus there exist two words differing at every input.

By disjointness, no one nonexceptional input can exclude both words.
None of the targets containing $a$ or a label in $Y\setminus N$ can
contribute. The spare count plus the number of chosen targets avoiding
those labels must therefore be at least $\min(2,|N|)$. The verifier
checks this for each $Y$.

### Split deletions

Suppose two exceptional inputs force one deleted label each at distinct
inputs $X,Y$, and no spare inputs remain. Let $b$ be the deleted label
at $Y$. Assume a surviving $a$ at $X$ is joined by pair targets to
every surviving label at $Y$. If every chosen target contains another
label at $X$ or a surviving label at $Y$, all words with $a,b$ must be
excluded by the exceptional input forcing $b$ alone. Every slot there
must then be perpendicular to $a$ or $b$. Otherwise, select at each
other input a label nonperpendicular to that slot, possible by spanning.
Consequently $a^\dagger G b=0$ as well. This makes $Ga$ perpendicular
to the entire original list at $Y$, an impossibility.

## Exact replay

Run `python3 -B verify.py` here with standard-library Python 3.9 or
later. No prior computation, solver or stored certificate is required.

The verifier enumerates all distributions of $c$ exceptional labels,
including every possible multiplicity of coincident choices. It sorts
lists by residual and original sizes. Labels within each list are
interchangeable in the relaxation. If the product of the two smallest
residual sizes exceeds the budget, uniform measure precludes a cover.
When only one label remains on the first list the verifier also tries
every possible number of distinct pair neighbours of this label per
other input. Removing these neighbours costs at least one target apiece.
All further contributing targets require at least two remaining labels
outside the first list, so the same product bound applies again.

Other cases use an exhaustive search adapted from Round 44. At each node
choose an uncovered word and branch on all still available targets
contained in it. Later branches omit targets already tried there. A
completion belongs to the branch of its first such target. Reject pairs
violating either graph condition. An upper bound on coverage is the sum
of the largest individual uncovered counts within budget, even if these
overlap. On reaching a residual cover, test the two conditions above,
treating all spare inputs optimistically. Three positive controls include
a relaxed cover with an extra spare input. No claimed case passes.

| Lists | Deletion profiles | Closed by volume | Search nodes | Covers rejected by concentrated test | By split test |
|---|---:|---:|---:|---:|---:|
| 3333 | 1 | 0 | 562,440 | 0 | 0 |
| 3344 | 2 | 0 | 417,240 | 0 | 0 |
| 3455 | 10 | 2 | 413,535 | 17,998 | 0 |
| 4444 | 6 | 3 | 147,643 | 12,672 | 0 |
| 5555 | 11 | 11 | 0 | 0 | 0 |
| 33333 | 3 | 0 | 182,204 | 9,828 | 408 |
| 44444 | 6 | 6 | 0 | 0 | 0 |
| 55555 | 11 | 11 | 0 | 0 | 0 |
| 333333 | 3 | 1 | 57,734 | 1,320 | 0 |
| 444444 | 6 | 6 | 0 | 0 | 0 |
| 555555 | 11 | 11 | 0 | 0 | 0 |

