# Six retained inputs, every choice

**Theorem.** Alice has five active rank-one triples. On any six distinct
Bob inputs retain just the 48 indicated zeros of any six of Cabello's nine
three-outcome inputs. Assume the three conditional matrices on each retained
Bob input are nonzero of rank one. At most two further Bob inputs can be
arbitrary finite POVMs. Every such two-qutrit support has a deterministic
classical response. The result holds for every shared state subject to these
rank hypotheses. No extra positive probabilities are required.

This covers all 84 choices. [Round 43](../../round43/SPLITS.md) covered
three choices with six anchors and all choices with seven. The active
condition here concerns the conditional matrices on Alice's space. It
holds for full-Schmidt-rank pure states and physical rank-one Bob triples.
It need not follow from the ranks of the physical Bob effects for mixed
states. The result therefore applies to the refined support search. A
coarse three-label measurement with arbitrary effect ranks is a different
problem.

Run `python3 -B verify.py` here. [The verifier](verify.py) uses just the
standard library and the [reference mask](../../round43/controls/cabello.json).
It checks the finite arguments below. The analytic steps are by hand.
`matches(mask, active=True)` tests the sufficient zero condition, allowing
Bob input and outcome permutations, with Alice in the prescribed order.

## Coordinates and labels

Each Bob conditional family sums to a common marginal $G$. At marginal
rank at most two, the [hemisphere argument](../../round43/controls/RIGIDITY.md#proof)
gives a classical response. Assume $G>0$. Write Alice's first triple
as the coordinate basis and label the remaining four settings by diagonal
signs $S=I,D_2,D_1,D_0$, where $D_i$ flips coordinate $i$. The signs
are labels until the proof establishes their geometric meaning.
The signed settings have outcome labels $t=0,1,2$.

A Bob anchor $(k,t)$ has one conditional ray annihilating both coordinates
$i,j$ complementary to $k$, and two other rays annihilating $e_k$.
Require Alice's $(S,t)$ to be orthogonal to the minus ray if
$S_{ii}=S_{jj}$ and to the plus ray otherwise. These are eight zeros.
The nine ordered zero patterns in the control agree with these definitions.
The axis ray is $e_k$ and the others lie in its complementary plane.
At least two $k$ occur among any six anchors, so $G$ is diagonal.
Put $g_i=G_{ii}$ and $d_i=1/\sqrt{g_i}$.

The two rays in each plane decompose the positive diagonal plane sum.
They either coincide with the axes in some order (a **split**) or both
have both coordinates nonzero. The verifier checks the three alternatives
per anchor on all $84\cdot3^6=61,236$ assignments. For each signed
setting, the support of its unitary must contain a permutation and no
two columns can have a unique common coordinate. This leaves 34 candidate
supports. For an unsplit anchor the two coordinates of its designated
Alice column are either both present or both absent. For a split, the
forbidden component vanishes. Intersecting these requirements at each
setting leaves only the following branches.

* The 84 unsplit choices.
* 108 assignments with one split, at a label occurring just once.
* 24 assignments with six splits. In each, every surviving signed frame
  is a permutation of the axes up to phases. Choose the same axis
  everywhere on Alice. Since $G>0$, each Bob input has a compatible
  response.

## Transporting signs

Call a label frequent if at least two of its anchors occur. It has no
split in the first two branches. The retained coordinate pairs connect
the three coordinates, so frequent columns have no zero entry.
For an unsplit pair $i,j$ the two possible ratios of components $j/i$
are $z$ and $-g_i/(g_j\overline z)$, from inverse-metric orthogonality of
the two conditional rays. Indeed whitening by the inverse square root of
their plane sum makes the weighted columns unitary. Taking ordinary
perpendicular slopes gives the stated ratio pair.

If a label occurs three times, multiply ratios around the directed
triangle. Each sign flip changes two ratios by negative real factors.
Each two factors have product one, so every factor is $-1$.
After undoing $S$, that column is fixed up to phase, with squared moduli
$$
 p_i=d_i^2/\textstyle\sum_j d_j^2.
$$
The profile of occurrence counts is $3,3,0$, $3,2,1$ or $2,2,2$.

For $3,2,1$, consider the twice-occurring label. For each retained pair
the settings differing by a flip of the omitted coordinate have the
same projected ratio after undoing their signs. Both columns also lie
perpendicular to the fixed complete column. The fixed-ratio plane contains
the omitted axis, so the two constraints intersect in just a line.
The two pairs connect the four sign choices modulo overall sign, giving
one fixed column. Hence on its two retained pairs the change factors
are $-1$, forcing the same squared moduli $p_i$. In both $3,2,1$ and
$3,3,0$ the remaining column is the orthogonal completion. All bases
therefore have the form $SU$. The possible singleton split forces its
column to vanish on both coordinates of the split pair by changing signs.
That would give an axis perpendicular to a full column, an impossibility.

If the third column vanishes at any coordinate, the [duplicate-basis
argument](../../round43/SPLITS.md#the-duplicate-basis-branch) gives a
classical response independently of Bob. In brief, the corresponding
$p_h$ equals $1/2$, so $D_h$ interchanges the frequent columns up to
phase and preserves the third. Alice has at most three distinct bases
and $G$ is nonscalar. Sampling each basis with probabilities $a^*Ga$
gives whitened unit directions $G^{1/2}a/\sqrt{a^*Ga}$ whose expected
sum of three squared pair overlaps is $3\operatorname{tr}(G^2)>1$.
An excludable triple has sum at most one by Cauchy–Schwarz on the
three groups of effects annihilating the respective vectors, as proved
in the linked argument.

### The profile $2,2,2$

Each label's two retained pairs have a common center $c$ and leaves $i,j$.
After undoing signs, rescale each column to have entry $d_c$ at its
center. Its leaf $i$ has form
$$
 d_i\, a_i\, r_i^{S_{cc}S_{ii}},\qquad |a_i|=1,\quad r_i>0.
$$
This follows immediately from the ratio pair. For two columns with
the same center, orthogonality at independently varying leaf signs
forces the product of their $r_i$ at each leaf to be one. If all three
centers coincide this forces all $r_i=1$.

For columns of different centers $c,c'$ let $j$ be the outside coordinate.
Fix $S_{cc}S_{c'c'}=\sigma$ and vary $S_{cc}S_{jj}=\tau$.
In their inner product only the term at $j$ varies, by the factor
$(r_j r'_j{}^\sigma)^\tau$. Therefore $r_j=r'_j=1$ by using both values
of $\sigma$. This settles three distinct centers.

For centers $0,0,1$ up to relabelling, the three rescaled columns have
the following form with $s=S_{00}S_{11}$, positive $r,h$ and unit phases
$a,b,c,d,e,f$.
$$
 X=(d_0,d_1 a r^s,d_2 b),\quad
 W=(d_0,d_1 c r^{-s},d_2 d),\quad
 Y=(d_0 e h^s,d_1,d_2 f).
$$
Subtract the two signs in $X^*Y=0$ and in $W^*Y=0$.
If $r=1$ then $h=1$. Otherwise the two differences imply $c=-a$.
Now $X^*W=0$ forces $\overline b d$ real, so $d=\pm b$.
If $d=b$, the difference $(X-W)^*Y$ cannot vanish since $r+r^{-1}>0$.
If $d=-b$, adding the two sign versions of $(X+W)^*Y$ gives
$2d_0^2 e(h+h^{-1})=0$, impossible. Thus again every factor is one.

Consequently $U$ is fixed after removing signs and all columns have
squared moduli $p_i$. Row normalization forces $p_i=1/3$ and $G=I/3$.
Up to row and column phases, and conjugation, $U$ is Fourier. Dephasing
its initial column and row leaves the two cube roots in either order
in the other columns, with opposite orders by orthogonality.

## Exact incidence list

In every remaining case two columns have squared moduli $p_i<1/2$.
On any row pair $i,j$, the numbers $H_t=U_{it}\overline{U_{jt}}$ sum
to zero and are pairwise noncollinear. For the two frequent columns
this follows from the nondegenerate triangle in their inner product
with side lengths $p_i$, and the zero sum gives it for every pair.
In particular signed projections of different labels never agree.
The retained inputs thus have exactly the reference support.

For a prospective extra conditional ray, record the Alice slots in its
perpendicular plane. The following list distinguishes exact incidences.

* A plane containing two axes has no signed ray. With just one axis
  it has either no signed ray or exactly the two of one label with
  equal projected ratio. These give 18 triples.
* Without an axis, two slots of one label cannot occur because their
  span contains an axis. A triple must use three distinct labels.
  If exactly two have equal signs, remove that common sign. The
  remaining column, flipped at $h$, is in the span of the other
  two precisely when its squared modulus at $h$ equals $1/2$.
  This is possible only for the third column and $p_h=1/4$. At most
  one $h$ works since all $p_i<1/2$. The four exceptional triples
  then consist of the frequent columns at a sign $S$ and the third
  column at $SD_h$ modulo overall sign.
* For three different signs, remove one common sign, leaving two
  different flips at $i,j$ on columns $u,v$. Dividing the determinant
  by its unflipped value gives
  $1-2|u_i|^2-2|v_j|^2+4\overline u_i\overline v_j(u_i v_j-u_j v_i)$.
  It has nonzero imaginary part by the noncollinearity above.
* Include every pair outside these triples, each singleton, and the
  empty set. All 15 Alice rays are distinct, so an incidence set of
  size at least two determines the extra ray uniquely.

## Compatibility between the two free inputs

If fewer than two free inputs occur, duplicate a retained input to
pad the strategy. Enumerate all Alice words surviving the six anchors.
For any two conditional rays on opposite free inputs, the union of
their incidence sets must hit every surviving word. Otherwise these
two rays supply compatible Bob answers. Refine arbitrary positive
matrices on the free inputs into rank-one terms for this test.

Form the bipartite graph on two copies of the incidence list, with
edges specified by this union test. The two sets of signatures used by
the measurements lie inside a maximal complete bipartite subgraph.
Each side must pass the following monotone tests.

1. Every Alice slot has a positive neighbour, since $G>0$.
2. If two Alice slots have exactly one simultaneous positive neighbour
   at some anchor, their $G$-inner product is nonzero. Therefore they
   need a simultaneous positive neighbour on each side.
3. If every signature on a side has size at least two, at least three
   distinct signatures must occur, since its rays must span.

Each maximal side equals the intersection of neighbour sets of the
other side. The verifier enumerates those intersections and recovers
the opposite by common neighbours, discarding a set and its subsets
only when a monotone test fails. Counts below include extra exceptional
strata even when other constraints might exclude them.

| Profile | Subsets | Strata per subset | Maximal ordered pairs per stratum |
|---|---:|---:|---:|
| 3,3,0 | 3 | 4 | 24 |
| 3,2,1 | 18 | 4 | 2 |
| 3,2,1 | 36 | 4 | 0 |
| 2,2,2 | 3 | 1 | 12 |
| 2,2,2 | 18 | 1 | 4 |
| 2,2,2 | 6 | 1 | 8 |

For each surviving ordered pair, the verifier rejects at least one side
even allowing the actual measurement to use a subset of its signatures.

**Transverse cancellation.** On the coordinate pair complementary to $k$,
a conditional ray contributes an off-diagonal term to $G$. A signature
consisting of two slots of the same signed basis forces the remaining
column. Its contribution is a positive multiple of $S_{ii}S_{jj} H_t$
for that column. A triple with axis $k$ forces the perpendicular to the
designated projected column, giving a positive multiple of
$-S_{ii}S_{jj}H_t$. When every term on the side has one of these forms,
cancellation requires either both signs of some $H_t$ or all three
labels with a common sign. Indeed the only real relation among the
three $H_t$ is their sum. A side violating this condition cannot
decompose the diagonal $G$. This test settles all non-Fourier cases.

**Scalar tests.** Any unresolved side has only signatures of size at
least two and $G=I/3$. Enumerate its subsets of size at least three.
For a coordinate pair, exactly one simultaneous positive neighbour
would contradict diagonality. A second test uses exact Fourier rays
computed by conjugated cross products of incident Alice columns in
$\mathbb Z[\omega]$. If some used unit direction has squared overlap
at least $1/3$ with every other used direction, evaluating the proposed
decomposition of $I/3$ on that direction exceeds $1/3$ because its own
positive term has overlap one. The two tests finish the remaining
pairs. This proves the exclusion for all six-anchor choices.
