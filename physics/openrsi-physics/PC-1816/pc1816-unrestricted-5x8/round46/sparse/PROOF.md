# A sparse forbidden graph cannot give a perfect quantum advantage

**Theorem.** Take a finite two-player game with at most six inputs on
one side, any finite number on the other, and at least three answers at
every input. Use one vertex per local input–answer pair. Join opposite
vertices when that joint answer is forbidden. Assume

1. each vertex has degree at most two, and
2. no two vertices on each side form an all-forbidden rectangle.

If a finite-dimensional quantum strategy wins perfectly, a deterministic
classical strategy wins perfectly. The proof permits mixed states and
arbitrary POVMs. It needs only the specified forbidden pairs, even if more
probabilities vanish. It also applies directly to the full zero graph
of a quantum support.

In particular, in a search below question product 45, use the full
rank-one refinements of [Round 43](../../round43/README.md#model-and-scope)
on both sides. A candidate at full marginal rank has at least three
slots per input. If there are no repeated rays within either party's
entire list, two different rays cannot have two different common
perpendiculars. Thus **one conditional or measured ray must annihilate
at least three distinct opposite directions**. They lie in a common
complex plane. Repetitions or dependent triples by themselves need
not suffice. A support in which every three slot vectors are independent
on each side is excluded at all 3,123 profiles of Round 45, and at
larger counts too. Here all slots of the refinement are used. Selecting
a subset that no longer resolves the original measurement may lose
the quantum obstruction.

## From a classical response to a finite list of graphs

A response is an independent transversal, an independent set meeting
each input group once. For background, [Haxell and Wdowinski, Theorem 4](https://arxiv.org/pdf/2309.12150)
show that three cycles of lengths congruent to one modulo three can
admit a partition into triples with no independent transversal. Simply
checking that the graph is sparse would miss a genuine obstruction.
We derive the specific reduction below from scratch and test the
residual graphs by exact quantum loss bounds.

### Chain argument

For a graph $H$ use vector spaces $C_j(H)$ over $\mathbb F_2$ with
basis the independent sets of cardinality $j$, including the empty set
at $j=0$. The boundary deletes each vertex in turn and sums the
results, with $\partial\emptyset=0$. Each double deletion occurs twice,
so $\partial^2=0$. At weight $j$ the homology is the kernel of the
boundary modulo the image from weight $j+1$.

If there is no independent transversal, some nonempty set $S$ of $k$
whole inputs induces a graph with nonzero homology at weight $k-1$.
To prove this, suppose each such homology vanishes. Start with
$z_\emptyset$ the empty face with coefficient one. Inductively find
a chain $z_S$ of weight $|S|$ supported in the union of the groups of
$S$, with
$$
 \partial z_S=\sum_{i\in S}z_{S\setminus\{i\}}.
$$
The right hand side is a cycle by double deletion, so this is possible.
Map a face to its set of input names if these are distinct, and to zero
otherwise. This commutes with boundary. In the only potentially nonzero
repeated case, two deletions of one repeated name cancel. By induction
the image of $z_S$ is the single face $S$, since its boundary is the
sum of the distinct codimension-one faces and it is the only possible
face of that weight. Taking all inputs yields a transversal, a contradiction.

### Paths and cycles

At a vertex $v$, chains avoiding $v$ form a subcomplex for $H-v$.
Modulo this subcomplex the chains are the faces containing $v$, hence
the chains of $H-N[v]$ shifted up by one, where $N[v]$ includes $v$
and its neighbours. A nonzero homology class at weight $r$ therefore
requires nonzero homology of $H-v$ at $r$ or $H-N[v]$ at $r-1$.
Indeed if its projection bounds, subtract a lifted boundary to obtain a
cycle avoiding $v$. An isolated vertex makes all cycles bound, by
adjoining it to faces omitting it and sending the other faces to zero.
The resulting map $s$ satisfies $\partial s+s\partial=1$.

Use $P_n$ for a path on $n$ vertices. Pick the neighbour of an endpoint
as $v$. Deleting it leaves an isolated vertex. Removing $N[v]$ leaves
$P_{n-3}$ for $n\ge3$, and removes both vertices of $P_2$. The empty
graph contributes weight zero and a singleton has no homology. Thus
the only possible contributions to the total weight from a path are
$n/3$ when $n=0\bmod3$, $(n+1)/3$ when $n=2\bmod3$, and no possibility
when $n=1\bmod3$. The same branching argument works with other
components left in place.

For a cycle $C_n$, deleting $v$ gives $P_{n-1}$ and removing $N[v]$
gives $P_{n-3}$. The possible weights for residues $0,1,2$ are
respectively $n/3,(n-1)/3,(n+1)/3$. This lists necessary conditions
only. The verifier checks the recurrences and independently computes
the boundary ranks through sixteen vertices.

Every component is a path or an even cycle. The only components with
weight below a third of their size are cycles of length one modulo
three, each short by $1/3$. Call their number $b$. They have length
at least ten by the rectangle condition. If the $k$ inputs have
$3k+e$ slots, nonzero homology at weight $k-1$ therefore implies
$$
  b\ge 3+e,\qquad 5(3+e)\le 5b\le 18+e.
$$
The last inequality counts vertices on the side with at most six
inputs. Hence $e=0$, $b=3$ and every other component has weight
exactly a third of its size. In particular all inputs in $S$ are
ternary. This step works with any finite number of inputs on the other
side.

The three cycles are either $3C_{10}$ or $2C_{10}+C_{16}$. At most
three vertices remain on the small side. No remaining vertex on the
other side is isolated, so there can be at most six there. The only
possible other components have lengths divisible by three. Counting
whole inputs gives the following exhaustive list.

| Inputs in $S$ | Components |
|---|---|
| $5\times5$ | $3C_{10}$ |
| $6\times6$ | $2C_{10}+C_{16}$ |
| $6\times6$ | $3C_{10}$ together with $C_6$, $P_6$ or two $P_3$ |
| $6\times7$ | $3C_{10}$ together with three $P_3$ centred on Alice |

**Extension back to the original game matters.** In the first row all
vertices are saturated. Any remaining Alice input can choose arbitrarily
and each remaining Bob input can avoid its at most two neighbours.
In all other rows there is no Alice input outside $S$. At most two
unused incidences on Alice can reach outside Bob inputs, from endpoints
of paths in the third row. Every outside Bob input has at least three
answers. Thus a classical response on $S$ always extends. Also a perfect
quantum strategy on the original game restricts to one on $S$, since
we kept whole inputs.

## Finite quantum checks

The first and third rows are handled in the
[short-cycle computation](../repeated/CYCLES.md), including the three
ways to complete two disjoint three-vertex paths to a six-cycle by
opposite edges. It checks 5 and 879 representative partitions,
respectively, with 894 rational certificates and a classical search
for the remaining deletion subcases.

For the second row (`long`) the cyclic components have 8, 5 and 5 Alice
vertices. For the last row (`fork`) they have 5, 5 and 5, followed by the
three centres. On a cycle index Alice and Bob positions modulo its
half-length. Alice $i$ is adjacent to Bob $i$ and $i+1$. In the last
row the additional three Alice positions have disjoint pairs of Bob
leaves. [enumerate.cpp](enumerate.cpp) colours the 18 Alice positions
by input, three per colour. The first component is enumerated up to
dihedral symmetry and colour permutations. The permutations preserving
each preceding component up to its own dihedral action act on the next.
Every such action extends to the remaining positions. All permutations
of the three centres are available. There is no restriction that
components respect input groups.

Each of the $3^6$ Alice words blocks a set of Bob positions. A classical
strategy fails exactly when each blocked set contains a whole Bob
triple. Choose a smallest residual blocked set. Enumerate every triple
inside it. On choosing one, discard all sets containing the triple and
remove its three positions from every other set. A set of fewer than
three positions cannot be covered. Every covering partition is visited
by following a contained triple at each step. If all sets are covered
early, only the selected triples are used for the quantum test. Dropping
the unused Bob **inputs** here is safe since the remaining game already
admits no classical response. The proof never removes an answer from a
measurement while keeping that measurement.

[orbits.py](orbits.py) represents each retained partition by interleaving
Alice and Bob input names around each cycle, marking unused Bob slots by
`X`. It uses rotations, reflections, permutations of equal components
and independent input renamings by first occurrence. Reversing the Alice
indices by $i\mapsto j-i$ sends Bob index $i$ to $j+1-i$. For the three
paths the encoding lists each centre with its leaves, allowing any order
of paths and both orders of leaves. The key determines an actual
isomorphic instance, sufficient even if not all symmetries are used.

| Graph | Alice colourings | Search nodes | Leaves | Keys | Joint / conditional certificates | Least certified sum |
|---|---:|---:|---:|---:|---:|---:|
| Long cycle | 141,794 | 1,091,330,671 | 9,514 | 1,162 | 24 / 1,138 | $351/250000$ |
| Three paths | 56,936 | 768,082,350 | 94,217 | 2,142 | 26 / 2,116 | $43/250000$ |

For every key the sum of forbidden probabilities has a strictly positive
lower bound by the [integer Gram checks](../../round44/PHASES.md).
The certificate data are the multipliers of linear identities and
inequalities. The replay verifies positive definiteness with integer
pivots, along with the rational trace correction. This rules out a
perfect quantum strategy in every remaining case. Combining the four
rows proves the theorem.

## A clause for denser profiles

Even when the original graph has higher degrees, retain any one slot
per distinct ray, then delete representatives with degree above two
in that quotient. In a qutrit realization the quotient has no four-cycle.
Let $t_i$ be the number left at input $i$ and let
$D=\sum_i\max(0,3-t_i)$. If a group becomes empty, $D\ge3$ already.
Otherwise absence of a classical response still holds after these
deletions. Apply only the chain argument to a witnessing subset of
groups. It requires at least $3-D$ cycles of length one modulo three.
A cycle in an induced subgraph of a degree-two graph is a whole component.
In particular when $D<3$, on **each** side at least $5(3-D)$ retained
vertices lie on cycles. This weaker counting condition is encoded by
[exceptional.py](../exceptional.py). The arbitrary-dimension quantum
part of the theorem is not used on these incomplete measurements.

## Replay

Run `python3 -B structure.py` for the small finite checks,
`python3 -B ../repeated/cycles_verify.py` for the first and third rows,
and `python3 -B verify.py` for the other two. The last two require a
C++17 compiler supporting `__builtin_popcount`, e.g. Clang or GCC.
`verify.py --workers N` changes parallelism. `--certificates` skips
partition generation for the two local archives and checks their
integer proofs only. Discovery with [propose.py](propose.py) used the
optional SDP environment from Round 44. No floating-point computation
is needed for replay.
