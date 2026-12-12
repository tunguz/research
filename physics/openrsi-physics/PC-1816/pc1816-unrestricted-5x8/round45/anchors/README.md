# Five retained Cabello inputs and three arbitrary inputs

**Theorem.** In each case below, every two-qutrit strategy satisfying the
prescribed zeros has a deterministic classical response for its support.
The state may be pure or mixed. Bob has at most eight finite measurements.
Alice has five ternary measurements with all fifteen effects nonzero.

* **Five anchors.** Assume Alice's effects have rank one. Retain any five
  distinct anchors with label frequencies $3,2,0$. This covers 18 subsets,
  prescribing 40 zeros on the grouped outcomes. Up to three other Bob inputs
  are arbitrary.
* **Six anchors.** With frequencies $2,2,2$ Alice's effects can have
  arbitrary ranks. There are 27 such subsets. Up to two other Bob inputs
  are arbitrary.

A Bob anchor may have **any finite number of outcomes**, partitioned into
three blocks. All slots in a block obey the same required zeros. There are
no rank or positivity hypotheses on Bob. Every six-anchor choice with a
triply occurring label contains a five-anchor choice above, so for
rank-one Alice this also extends all 84 choices of
[Round 44](../../round44/signed/README.md) to arbitrary Bob blocks.

Run `python3 -B verify.py` in this directory. The [exact verifier](verify.py)
uses the standard library, [Round 44's sign and plane definitions](../../round44/signed/verify.py)
and the [reference mask](../../round43/controls/cabello.json).
It verifies the finite steps below, including the complete three-input
cover test. The continuous reductions are analytic. Its `matches` function
assumes the given Alice order and tries Bob input permutations and groupings.
`active=True` asserts nonzero Alice effects and `projective=True` further
asserts their rank-one property.

## Required zeros and reduction of ranks

Label Alice's first measurement by $0,1,2$ and the others by
$S=I,D_2,D_1,D_0$, where $D_i$ flips coordinate $i$. These are labels.
Each of the latter measurements has outcomes $t=0,1,2$. The anchors
are the nine pairs $(k,t)$. For the pair $i,j$ complementary to $k$,
require the following zeros.

* Bob's axis block vanishes against Alice outcomes $i,j$ of the first
  measurement. Both plane blocks vanish against outcome $k$.
* Against Alice's $(S,t)$ the minus block vanishes if $S_{ii}S_{jj}=1$.
  Otherwise the plus block vanishes.

Write $G$ for the Alice marginal. Bob's conditional matrices sum to $G$
on each input, and zeros mean orthogonal ranges. Singular $G$ gives a
classical response by the [small-support proof](../../round43/controls/RIGIDITY.md).
Assume $G>0$ and sum each Bob block. For every represented $k$, the
axis block has range in the eigenvalue-one space of Alice's first effect
$A_k$ and the other two blocks have range in its kernel. Their sum has
full rank, so $A_k$ is a projection commuting with $G$. At least two
different $k$ occur. The remaining effect is then a projection as well.
All three are nonzero and sum to the identity, so they are coordinate
axes in a basis with $G$ diagonal.

Each plane block is supported in $e_k^\perp$. **No plane block can have
rank two.** If it did, its two designated signed effects of label $t$
would both have range $\mathbb C e_k$. There is another retained anchor
$(l,t)$ with $l\ne k$. The two sign settings just used have opposite
relative signs on the pair complementary to $l$. Thus both plane blocks
there annihilate $e_k$, contradicting $G_{kk}>0$. Since the two plane
blocks at an anchor sum to a positive definite matrix on their plane,
both must now have rank one. The axis block also has rank one. Each
nonzero constituent of a block is proportional to the block, so any
classical response using these blocks lifts to the original Bob outcomes.

## Splits and the signed bases

Two rank-one plane blocks decomposing a positive diagonal plane sum are
either the two axes in some order (a split) or both have both coordinates
nonzero. A split forbids one coordinate in a designated Alice effect,
with the forbidden coordinate exchanged under a relative sign flip.
In the other branch either both coordinates belong to its diagonal
support or neither does. Here the diagonal support of a positive matrix
is the set of its positive diagonal entries. The verifier checks all
three branches at each anchor.

For five anchors Alice's rank-one triples are orthonormal bases. Their
supports must contain a permutation, and two columns cannot have exactly
one common coordinate. Of $18\cdot3^5$ assignments only the 18 unsplit
ones pass these necessary tests.

For six anchors each signed effect must annihilate two designated
plane rays from different pairs. Unless both are the same coordinate
axis, the effect has rank one. The support tests `fits` encode this
precisely for a possible nonzero effect. With two unsplit pairs the
only possible mask is full. With a split and an unsplit pair the
forbidden coordinate either forces a second zero or leaves the other
pair present. With two splits the forbidden coordinates are distinct
(one possible mask) or the same (three possible masks in a plane).
Hence a unique mask forces rank one. The three masks chosen at each
setting must cover all coordinates. If all ranks are forced to one,
the column overlap test applies. Further, a coordinate pair cannot be
present in just one effect of forced rank one, since its off-diagonal
entry would be nonzero and could not cancel in the sum.

The $27\cdot3^6$ assignments leave 27 unsplit choices and 48 all-split
assignments. On every surviving all-split support, each coordinate pair
is present in at most one effect at every signed measurement. All effects
therefore have zero off-diagonal entries by completeness. Choose an axis
and, at each Alice input, any effect positive on that axis. Each Bob
input has an outcome positive there as $G>0$, giving a classical response.
In the unsplit case every signed effect has rank one, so the
[Round 44 six-anchor theorem](../../round44/signed/README.md) applies.
Its finite proof can be replayed with `python3 -B ../../round44/signed/verify.py`.

For five anchors it remains to treat the unsplit branch. Coordinate
and label permutations reduce all subsets to
$(0,0),(1,0),(2,0),(0,1),(1,1)$. Use the
[sign transport argument](../../round44/signed/README.md#transporting-signs)
for the two frequent labels. It uses only these five anchors. Briefly,
on a coordinate pair $i,j$ the two projected slopes of a designated
Alice column have ratio a negative real number by inverse-metric
orthogonality of the plane blocks. On the first label each sign flip
changes two slopes around the coordinate triangle, so every two
change factors have product one. Each factor is $-1$, fixing the first
column after undoing the signs. On the second label two signs differing
by a flip of an omitted coordinate give the same projected slope after
undoing signs. Together with orthogonality to the first full column
this fixes the same line. The two retained pairs connect all four
signs, so the second column is also fixed. Its slope changes are again
$-1$. The third column is their orthogonal completion. Thus the four
bases are $SU$ for a unitary $U$ with
$$
 |U_{i0}|^2=|U_{i1}|^2=p_i=\frac{1/G_{ii}}{\sum_j 1/G_{jj}},
 \qquad |U_{i2}|^2=1-2p_i.
$$
If any $p_i=1/2$, the [duplicate-basis argument](../../round43/SPLITS.md#the-duplicate-basis-branch)
supplies a classical response. Assume $0<p_i<1/2$ throughout.

For each complementary pair $i,j$ put $H_t=U_{it}\overline{U_{jt}}$.
By the nondegenerate triangle of sides $p_i$, the only real relation
among the $H_t$ is their sum. Consequently Round 44's incidence list
`plane_list` applies unchanged. It gives the exact possible signatures
(sets of annihilated Alice slots) of a ray. There are 85 in the generic
case, and 77 when $p_h=1/4$ for some $h$. This can hold for at most one
$h$. In particular the five retained inputs have exactly the prescribed
signatures. A signature with at least two slots determines a unique line.

## Off-diagonal cancellation for every pair

A conditional ray $b$ contributes $b_i\overline b_j$ to the off-diagonal
entry. Write this as a positive multiple of $\sum_t v_t H_t$ with real
coefficients, allowing the zero vector. Terms from a ray annihilating
axis $i$ or $j$ vanish. A triple containing axis $k$ gives the
perpendicular projected column, with coefficient $-S_{ii}S_{jj}$ on
its label. Two slots in the same signed basis give the remaining
column, with coefficient $S_{ii}S_{jj}$ on that column. This also
settles exceptional triples.

For the remaining pair of slots, write them as $x=SU_t$ and $y=TU_u$
with $t\ne u$ and $T=SD_h$ up to overall sign. The useful identity is
$$
 v_t=T_{ii}T_{jj}(1-2|U_{hu}|^2),\qquad
 v_u=S_{ii}S_{jj}(1-2|U_{ht}|^2),
$$
with zero third coefficient. To derive it put $c=x^*y$. The following
matrix is a positive multiple of the projector onto the common perpendicular.
$$
 (1-|c|^2)I-xx^*-yy^*+cxy^*+\overline c\,yx^*.
$$
Remove $S$ by conjugation. Then $c=-2\overline U_{ht} U_{hu}$.
For $h=i$ or $h=j$ substitution gives the two displayed coefficients
directly. Otherwise replace $\overline U_{ht} U_{hu}$ by
$-\overline U_{it} U_{iu}-\overline U_{jt} U_{ju}$ in the cross terms
and use the unit column norms. Restoring $S$ gives the formula.
The verifier also compares these directions with explicit perpendiculars
in Gaussian integer arithmetic at weights $(3,4,5)/12$ and $(5,12,13)/30$.

For any two labels $a,b$, the difference $v_a-v_b$ depends only on
the off-diagonal contribution up to its positive scale, since the
coefficient ambiguity is a common shift. The weighted differences over
one Bob measurement must sum to zero. Every difference is affine in
$2p_h\in(0,1)$ or constant. Flag a possible positive sign if either
endpoint is positive, and likewise for a negative sign. A signature
of size less than two receives both flags. If no remaining signature
has the positive flag, any signature with a negative flag is strictly
negative throughout the open interval and must be removed. Iterate
for both orientations on every coordinate and label pair. This argument
covers all parameter values simultaneously, including interior zeros of
the affine expressions.

## Checking the three remaining inputs

Refine free Bob inputs into rank-one terms. Pad to three by duplicating
an existing input if needed. The verifier finds 75 Alice words surviving
the five retained inputs. For each signature $z$ let $H(z)$ be the set
of these words meeting $z$. A free input excludes the intersection of
$H(z)$ over its used signatures.

A set of available signatures passes the necessary tests if, after
the preceding removals, every Alice slot has a positive neighbour,
every slot pair with exactly one simultaneous positive neighbour at a
retained anchor has a simultaneous positive neighbour, and at least
three signatures remain if all determine unique lines. The pair rule
follows by expanding the nonzero $G$-inner product in the conditional
rays of each measurement. The last test follows from full rank.
Failure of these tests is preserved on taking subsets.

Some free input must exclude at least 25 words. Generate all intersections
of the $H(z)$ of size at least 25, then keep inclusion-maximal sets $A$
for which the available signatures $\{z:A\subseteq H(z)\}$ pass.
Enlarging $A$ only weakens what the two other inputs must cover. For
each such $A$, join signatures $z,w$ on opposite inputs when
$A\cup H(z)\cup H(w)$ contains every surviving word. Any completion
induces a complete bipartite subgraph. Enumerate intersections of
neighbour sets on one side, pruning only failing sets. Check the
common neighbours of each surviving intersection on the other side.
Every maximal complete bipartite subgraph arises this way.

| Incidence stratum | Intersections of size at least 25 | Maximal passing sets | Two-input completions |
|---|---:|---:|---:|
| Generic | 28,508 | 222 | 0 |
| $p_0=1/4$ | 32,014 | 202 | 0 |
| $p_1=1/4$ | 32,014 | 202 | 0 |
| $p_2=1/4$ | 32,690 | 210 | 0 |

This proves the five-anchor exclusion. The two other five-anchor
frequency profiles, $3,1,1$ and $2,2,1$, are outside this argument,
as are unrestricted supports without these prescribed anchors.
