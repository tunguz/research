# Active triples need only the zeros

Suppose Alice uses five rank-one triples and the retained Bob inputs
have three nonzero rank-one conditional effects each. Then the
[six-input](controls/RIGIDITY.md) and [seven-input](SEVEN.md)
exclusions hold with **only** the 48 or 56 stated zeros, respectively.
No positive entries need be assumed. All remaining Bob measurements
are free. This version applies to the active refined masks searched by
`solve.py`. The separate results with positive entries allow arbitrary
ranks on the retained inputs too.

Assume full marginal rank as before. The four zeros of each first tile
force the conditional axis onto its line and the other two outcomes
into their coordinate plane. The marginal is diagonal since there are
at least two axes. The two plane rays span the plane and their weighted
outer products have diagonal sum. They either both have two nonzero
components or are the two coordinate axes in one of two orders. Call
the latter case a split.

## Finite calculation

[The verifier](splits.py) enumerates three choices per anchor, with
each choice shared across all four signed Alice settings. For every
signed setting its $3\times3$ unitary must have a support containing
a permutation and no two columns overlapping at exactly one coordinate.
There are 34 binary matrices passing those two necessary tests.
An unsplit pair requires the two Alice components in its designated
column to be both present or both absent. A split pair requires the
component at its designated forbidden axis to vanish. The verifier
intersects the corresponding sets of matrices for each signed setting
separately and prunes a branch only on an empty intersection.

| Chosen anchors | Choices of subset | Possible plane assignments per subset |
|---|---:|---:|
| Two complete coordinate-pair groups | 3 | 1 |
| Seven, label counts 3,2,2 | 27 | 1 |
| Seven, label counts 3,3,1 | 9 | 3 |

The single surviving assignment in the first two rows has no splits,
so all the required positives of the respective theorem follow.
In the last row only the singleton can split. The two complete
columns still have the sign and modulus relations of the
[seven-input proof](SEVEN.md). The third column, as their orthogonal
completion, transforms by the same signs, so its coordinate support
is independent of the signs. A split would force both of the pair's
components to vanish as the sign changes. The third column would
then be an axis, which cannot be orthogonal to the first full column.
Thus this case too reduces to the seven-input proof.

In particular the 72 zeros of all nine anchors force the **entire**
Cabello support for active triples. Any two complete groups give the
six-input rigidity argument through its identification step, forcing
$G=I/3$ and the signed Fourier bases. Each designated Bob plane ray
is then fixed by its axis zero and the designated signed zero, since
the corresponding Alice rays are independent. The other signed columns
have distinct coordinate ratios even up to sign, as for the three
cube roots of unity. The control verifies the resulting labelled table.
This support identification does not restrict an arbitrary *coarse*
realization of the 72 zeros to active triples.

## The duplicate-basis branch

This last argument is also used directly in the unrestricted-rank
seven-input theorem. At this step the signed Alice settings have already
been shown to be orthonormal bases $SU$, and two columns $u,v$ of $U$
have identical squared moduli $p_i\propto1/g_i$ with $G$ diagonal.
If the third column vanishes at coordinate $h$, row normalization
gives $p_h=1/2$. In particular $G$ is nonscalar. Rephase $v$ so that
$v_h=-u_h$. The two remaining terms of $u^\dagger v$ have magnitudes
summing to $1/2$ and must add up to $1/2$. Both have positive real
phase. Hence $v=D_h u$. This flip interchanges the first two columns
and preserves the third, leaving just two signed measurements up to
relabelling. With the axes, at most three distinct Alice measurements
remain.

Here is a short argument for this particular three-input case. In each
of the three bases, independently choose a unit column $a$ with
probability $a^\dagger G a$, and set $x=G^{1/2}a/\sqrt{a^\dagger G a}$.
The expectation of $xx^\dagger$ in each draw is $G$. Thus for some
choice of the three columns
$$
 \sum_{i<j}|\langle x_i,x_j\rangle|^2
 \ \ge\ 3\operatorname{tr}(G^2)>1 .
$$
The strict inequality uses the nonscalar trace-one marginal. Repeated
settings may use the corresponding relabelled choice.

If a Bob input excludes that word, whiten its conditional effects by
$G^{-1/2}$ and group them according to a chosen annihilated vector.
This gives $E_1+E_2+E_3=I$ with $E_i x_i=0$. For distinct $i,j,k$,
$$
 |\langle x_i,x_j\rangle|^2
 =|\langle x_i,E_k x_j\rangle|^2
 \le \langle x_i,E_k x_i\rangle \langle x_j,E_k x_j\rangle .
$$
Draw a block for each $i$ independently with probabilities
$\langle x_i,E_k x_i\rangle$. It never chooses itself. The right
side is the probability that both $i$ and $j$ choose the third block.
These three events are disjoint. Their sum is at most one, a contradiction.
The verifier checks the finite disjointness statement by all eight
assignments (equivalently, replace each chosen block by the other
available block and count mutual choices).
