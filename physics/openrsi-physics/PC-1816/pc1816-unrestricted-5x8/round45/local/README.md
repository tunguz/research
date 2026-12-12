# Which support constraints survive a change of setting?

A reduced measurement here has nonzero rank-one effects that are linearly
independent as Hermitian matrices over the reals. In particular no two
of its rays are proportional. We use the [Round 43 convention](../../round43/REALIZE.md)
with $K_{ic}=a_i^\dagger b_c$. Each row setting resolves $I_3$ and each
column setting resolves the same invertible $G$ of trace one. A support
entry is 1 exactly when $K_{ic}\ne 0$. The transpose works with row
vectors $\overline{G^{-1/2}b_c}$ and column vectors
$\overline{G^{1/2}a_i}$. The amplitudes are $K^{\mathsf T}$, the sums
are $I_3$ and $\bar G$, and independence is preserved by invertible
congruence and conjugation.

## A complete single-block criterion

**Theorem.** For a single pair of settings, each having 3, 4 or 5 reduced
outcomes, a support can be realized at *some* full-Schmidt-rank pure
qutrit state exactly when

1. every row and column contains a positive entry, and
2. no two rows and two columns make an all-zero rectangle.

Spanning forces the first condition. Two distinct row rays in one
measurement have a one-dimensional common perpendicular. Two independent
column rays cannot both lie on it, which proves the second condition.

The finite sufficiency proof is [census.py](census.py). It represents a
row by the bit set of its **zeros**. Enumerating sorted lists of nonfull
sets exhausts all supports with nonempty rows up to row permutations.
A zero intersection of all sets enforces nonempty columns. Pairwise
intersections must have at most one bit. The checker uses all column
permutations, sorting each resulting list of rows, and keeps the
lexicographically least list. The number of labelled tables per orbit is
the number of distinct sorted lists times the multinomial number of row
orders. Transposition exchanges the two dimensions. Square cases keep
the two parties distinguished.

| Row count | Column count | Permutation orbits | Labelled supports |
|---:|---:|---:|---:|
| 3 | 3 | 15 | 247 |
| 4 | 3 | 30 | 1,633 |
| 4 | 4 | 79 | 17,537 |
| 5 | 3 | 52 | 9,571 |
| 5 | 4 | 168 | 161,151 |
| 5 | 5 | 447 | 2,280,961 |
| Total for these orientations | | 791 | 2,471,100 |

For each representative the script constructs rows $x_i$ and columns
$y_c$ in Gaussian integers. The search uses simple row arrangements,
bilinear cross products and a seeded choice of free coefficients. The
separate check uses integer arithmetic on real and imaginary parts to
verify every zero **and nonzero** of $x_i y_c$, spanning via a nonzero
three-vector determinant on each side, and independence of each family's
rank-one matrices by fraction-free elimination on the nine real Hermitian
coordinates. Conjugating all vectors on one side preserves that rank.

To see why this is a realization, put $S=\sum_i x_i^\dagger x_i$ and
$T=\sum_c y_c y_c^\dagger$. Both are positive definite. Set
$$
a_i=S^{-1/2}x_i^\dagger,\qquad
b_c=S^{1/2}y_c/\sqrt{\operatorname{tr}(ST)}.
$$
These have the required frame sums, with
$G=S^{1/2}TS^{1/2}/\operatorname{tr}(ST)$, and preserve support and
independence. All 791 constructions pass. Thus stronger necessary tests
for arbitrary states in this size range have to couple several settings.
The construction permits a different state for each block.

## One setting tested by many probes

Let $A$ have the $n$ frame vectors as columns. Complete its three
orthonormal rows to a unitary by adjoining $n-3$ rows $Q$, with columns
$q_i$. An arbitrary nonzero probe $b$ produces $A^\dagger b$ in
$\ker Q$, and every nonzero vector in this kernel arises that way.
A set $S$ of positive slots occurs exactly when it is nonempty and
removing any one $q_i$ from $Q_S$ preserves the rank. Indeed each
coefficient can then be nonzero in some dependence, and the finite union
of proper coordinate hyperplanes cannot cover the complex kernel.

After deleting any two columns, $Q$ must still have rank $n-3$.
Otherwise a nonzero linear combination of its rows is supported on
those two slots, giving a dependence of the corresponding columns of
$A$. This is impossible in a reduced measurement. The possibilities
for the supports are as follows.

* **Three slots.** Every nonempty subset occurs.
* **Four slots.** At most one $q_i$ is zero. The number of nonzero
  complementary columns selected by a probe must differ from one.
  There are five families.
* **Five slots.** Every three $q_i$ span dimension two. If one
  $q_k=0$, the remaining four have distinct directions. A probe
  selects either $\{k\}$ or at least three of the four other slots,
  with $k$ optional. Otherwise repeated directions form zero, one or
  two disjoint pairs. Allowed probes are those pairs, triples
  containing no such pair, and every subset of size four or five.
  There are $5+1+10+15=31$ families.

Each class can occur. For nonzero complementary columns choose any
directions realizing the indicated classes and whiten $Q$ on the
left, then take its orthogonal complement. Every four columns of $A$
span dimension three when all $q_i$ are nonzero. A real dependence
among at most five distinct projectors would equate two positive sums
with the same range of dimension at most two, since the smaller side
has at most two terms. Neither side can be a singleton. This would put
at least four rays in one plane. The four-slot case also spans three
dimensions when one $q_i$ is zero. For the five-slot case with one
zero use an axis and four planar rays with independent projectors,
for instance the planar control below. The exceptional axis has
unit weight, hence zero complementary column.

In [filter.py](filter.py), `families(n)` returns the allowed sets
of bit masks with bit $j$ describing positive slot $j$ in that input.
All probes of one frame must fit the **same** family. The probe can
come from another setting's vectors or any linear functional on the
frame, including a row of a common Gram matrix. The family test by
itself makes no assertion about simultaneous realizability with other
frame sums.

## Relations across inputs

**Shared axis.** A three-slot frame is an orthonormal basis. In a
larger frame we infer that a particular slot $i$ is an axis only
when there is a probe supported on that slot alone. Applying
$\sum_j a_j a_j^\dagger=I$ to the probe shows that it is proportional
to $a_i$, so every other vector in the frame is perpendicular to $a_i$.

Suppose two such axes have common zeros at two columns whose supports
differ. Those columns are independent, so the axes coincide. All their
companions now lie in a single plane. A probe vanishing on two
companions of different supports must vanish on every companion.
For instance, in the first sweep's phase survivor numbered 2627,
rows 0 and 4 belong to different triples. They both vanish at columns
1 and 30, distinguished by row 6. Their companions 1 and 3 differ at
column 0. Column 4 vanishes on both but is positive on row 2. These
eleven entries suffice for the contradiction. All indices start at zero.

**Square minor.** For four rows $u_0,\dots,u_3$ and four columns
$c_0,\dots,c_3$ suppose column $c_j$ is positive exactly on
$u_j,u_{j+1}$ among those rows, taking indices modulo four.
The determinant has just two terms with opposite signs. Rank at most
three gives $\prod_j K_{u_j,c_j}=\prod_j K_{u_{j+1},c_j}$.
Their phase difference is zero modulo two half turns.

**Planar cross ratio.** If four rows $i,h,k,l$ in a single reduced
measurement share a zero column, their rays lie in a plane. Suppose
column $c$ vanishes there only at $i$ and column $d$ only at $h$.
Then
$$
\frac{K_{kc}K_{ld}}{K_{kd}K_{lc}}\notin\mathbb R .
$$
Indeed the two evaluations are independent coordinates on the planar
row covectors. Their change of coordinates preserves real independence
of rank-one matrices. The first two rays become the coordinate axes.
If the ratio were real, rephasing the coordinates and rays would make
both remaining rays real. Four real symmetric two-by-two projectors
in a space of dimension three cannot be independent.

For a positive control use an axis and four planar vectors $(1,0)$,
$(1,2\omega^j)$ for $j=0,1,2$, with $\omega$ a primitive cube root of
unity and weights $3/4,1/12,1/12,1/12$. The planar sum is the identity
and the last three complex off-diagonals form a noncollinear triangle,
so these projectors are independent. Take a second setting with the
same axis and the normalized planar sum and difference basis. Choose
conditional columns $(0,1,0),(2,-1,0),(0,0,1)$ divided by $\sqrt 7$.
This realizes the positive planar example in [test_local.py](test_local.py).
Changing the second setting's planar support to the two diagonal entries
forces a real ratio by a two-term Gram cancellation and is impossible.

**Aligned terms.** If a pair of rows has no common positive entry in
one opposite setting, its Gram sum vanishes in every setting. In any
other setting with at least three common positive entries, those terms
cannot all have the same phase. The test asks for exact phase identities
forcing that alignment.

The last three tests use [Round 44's phase equations](../../round44/PHASES.md).
The verifier replays integer combinations, checking the full left side
and the required parity. For a real ratio either parity gives a
contradiction. No magnitude estimate or division by a nonunit enters
the proofs. `discover(mask)` returns a JSON certificate or `None`.
`verify(mask, certificate)` returns a sufficient set of row-major cell
indices on the same fixed active reduced profile. Both zeros and positive
entries are premises. A surviving mask is undecided.

## Replay

From the Round 45 directory use a standard Python 3 installation.

```sh
python3 -B local/census.py
python3 -B local/test_local.py
```

The tests independently enumerate complementary ranks, replay the new
rules and their transposes, check altered certificates and run both
Round 43 controls. They also pass all 791 single-block representatives
through the support filter. Neither command uses a numerical solver.
