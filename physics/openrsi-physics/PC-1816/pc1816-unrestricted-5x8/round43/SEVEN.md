# Any seven of the nine labelled Bob inputs

**Theorem.** Keep the indicated partial support of any seven inputs of
the Cabello construction. Allow any eighth Bob measurement, with any
finite number of outcomes. Every two-qutrit strategy satisfying those
conditions has a perfect classical response for its support. The
measurements and shared state are variables. This includes mixed states
and arbitrary ranks of the original effects on both sides.

This obstruction uses neither a spectral grid nor the fixed-Alice lower
bound. Its finite steps are checked by [seven.py](seven.py). The proof
below gives the continuous steps. The separate [six-input rule](controls/RIGIDITY.md)
is stronger for the nine choices containing two complete coordinate-pair groups.

## The prescribed entries

Alice has five three-outcome settings. The first has labels `0,1,2`.
Label the other four by the diagonal sign matrices $S=I,D_2,D_1,D_0$,
where $D_i$ flips coordinate $i$, and label their outcomes by $t=0,1,2$.
These are labels only. Bob's nine possible anchors are indexed by
$(k,t)$ with complementary coordinate pair $\{i,j\}=\{0,1,2\}\setminus\{k\}$.
Select seven distinct anchors. On each require the following first tile,
where a 1 means strictly positive and a question mark is free.

| Alice | Bob axis | Bob plus | Bob minus |
|---|---|---|---|
| $k$ | ? | 0 | 0 |
| $i$ | 0 | 1 | 1 |
| $j$ | 0 | 1 | 1 |

Require in addition that the signed Alice outcome $(S,t)$ has a zero
against minus if $S_{ii}=S_{jj}$ and against plus otherwise. Thus we use 56 zeros and
28 positives out of 315 entries, leaving all others free. The
control realizes the specified entries. The verifier identifies all nine
anchors by their labelled zero sets, independent of the phase order.

## Ranks and the exceptional effect

Use Bob's conditional matrices on Alice, with common sum $G$. We can
assume $G>0$ by the [small-support argument](controls/RIGIDITY.md).
Each $k$ occurs. The first tile splits the space into the eigenvalue-one
and zero eigenspaces of Alice's effect $A_k$ since the conditional
axis is supported on the former and the two other matrices on the
latter, and their sum is invertible. Hence all $A_k$ are projections
commuting with $G$. Each is nonzero by a positive entry in another tile.
Choose these as the coordinate axes, so $G=\mathrm{diag}(g_i)$.
The axis outcome is on $e_k$. Each other conditional matrix is supported
in the complementary plane, with both diagonal entries positive.

A signed Alice effect whose label occurs at least twice has rank at
most one. It must annihilate vectors supported on two different pairs,
each with both coordinates nonzero. (A plane effect of rank two contains
such vectors too.) The two vectors are independent. Every nonzero
solution of the two orthogonality equations has all three coordinates
nonzero by propagation along the two edges of the coordinate triangle.
The label multiplicities are either $3,2,2$ or $3,3,1$.

* In the first case every signed setting is therefore an orthonormal basis.
* In the second, call the two frequent effects $P,Q$ and the singleton
  $V$ at a given signed setting. The equation $P+Q+V=I$ and the singleton
  zero give $(P+Q)b=b$ for some nonzero $b$ in its prescribed coordinate
  plane. Neither $P$ nor $Q$ can vanish or have the same range as the
  other, because neither full-coordinate line could contain $b$.
  Also $V$ has rank one or two. If it has rank one, the setting is an
  orthonormal basis. If it has rank two, its kernel is a line inside the
  prescribed plane.

In particular both conditional plane outcomes of every frequent label
are rank one. Each must annihilate a full-coordinate vector for one
of the sign choices. Their directions are orthogonal for the inverse
metric on the plane, since applying the inverse square root of their
sum to two weighted columns gives a square unitary.

## What the signs force

Consider a label with all three anchors present. Write $z_{ij}$ for
the unflipped Alice ratio of coordinate $j$ to coordinate $i$. The
two possible ratios for this pair are $z_{ij}$ and
$-g_i/(g_j\overline{z_{ij}})$, according to the relative sign.
Indeed these are the perpendicular slopes to the two conditional
rays as in [the two-pair calculation](controls/RIGIDITY.md).
The change factor on each directed edge of the cycle $01,12,20$ is
negative real. Flipping one coordinate changes two edges. Since the
product around the cycle remains one, every two change factors have
product one. Thus all are $-1$. This proves the exact sign relation
on the column and fixes its squared moduli after normalization to
$$
 p_i = \frac{1/g_i}{\sum_j 1/g_j}.
$$

In case $3,3,1$ this applies to both frequent columns. Their mutual
orthogonality is consequently independent of the sign choice.
If they are nonorthogonal, every $V$ has rank two. Let $k$ be the
singleton's omitted coordinate. Use the Alice word choosing $e_k$
and all four singleton outcomes. At each anchor omitting $k$ the
axis outcome answers this word. At every other anchor either plane
outcome does, since it has positive $k$ component and all four
kernels lie in $e_k^\perp$. At the extra input some conditional
outcome has positive $k$ component since $g_k>0$. This answers
the word everywhere. If the frequent columns are orthogonal, a
rank-two $V$ would have a one-dimensional kernel equal to one of
those columns, by diagonalizing $P+Q$. Neither lies in the prescribed
plane. Hence the third column is their orthogonal completion at every
sign. If any of its components vanishes, the [duplicate-basis argument](SPLITS.md#the-duplicate-basis-branch) already gives a classical response. Otherwise all components are nonzero. In particular the singleton conditional plane rays are rank one.

In case $3,2,2$ take the complete column as reference. For either
remaining column and a retained pair, two sign settings differing by
the omitted coordinate flip (up to global sign) have the same
projected ratio on that pair. After undoing their signs, both columns
are therefore in the same plane of fixed projected ratio and are
perpendicular to the same complete column. The plane contains the
omitted axis, on which the complete column is nonzero. The intersection
is a line. Two different retained pairs connect all four sign settings
by these identifications. Thus all columns transform by the indicated
signs. The change factor is now $-1$ on both retained pairs, so the
moduli on those edges force the same normalized squared moduli $p_i$
as above.

## The plane test

In either remaining case the four signed bases are $SU$ with $U$
unitary, all entries nonzero, and two columns with squared moduli
$p_i$. Every $p_i<1/2$ by row normalization and positivity of the
third entry. For the two equal-modulus columns the three summands of
their inner product form a nondegenerate triangle, since they have
lengths $p_i$ of sum one. In particular the projected ratios of the
two columns on any coordinate pair cannot be real multiples of each
other. The same holds for every pair of columns. For fixed rows
$i,j$, the three complex numbers $\overline U_{it}U_{jt}$ sum to
zero by row orthogonality. Two are noncollinear by the triangle
argument, hence every two are. Multiplying coordinates by signs
preserves this noncollinearity between different labels.

This proves that the retained anchors have exactly their reference
support. The plane rays see just their two designated signed zeros
and the omitted axis. The axis ray sees just the two other axes.
For any nonzero vector of the extra input, its zero set is formed
by the Alice rays in one plane. It is contained in one of the
following 183 sets.

* Any two slots (105 sets).
* One axis and the two signed slots of a single label having the same
  projected ratio on the complementary pair (18 sets). A plane containing
  two axes has no signed ray. A plane containing one axis can contain
  signed rays only at one projected ratio, as just proved.
* Three signed slots of distinct labels, excluding any whole basis
  (60 sets). With no axis present two signed slots of one label are
  impossible, since their span contains the axis where their signs
  differ up to overall sign.

The verifier enumerates the surviving Alice words of the seven
anchors and tests which sets in this list meet **every** such word.

| Seven-input subsets | Surviving words | Eligible sets |
|---:|---:|---:|
| 18 | 16 | 0 |
| 9 | 29 | 0 |
| 9 | 20 | 1 |

In the final row the sole set consists of two axes. The vector must
annihilate both, since any singleton is contained in several different
pairs. Every vector in the range of each extra conditional matrix
would have to meet this test to exclude all surviving words. They cannot
all be confined to a single line while summing in outer products to
$G>0$. This completes the proof.
