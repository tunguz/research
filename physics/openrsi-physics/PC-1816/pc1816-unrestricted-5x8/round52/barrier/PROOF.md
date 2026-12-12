# A limit of averaging over four Alice answers

At maximal entanglement, take the rank-one steered projectors
$P_1,\ldots,P_4$ of a word on four Alice inputs. Drawing the
answers independently with their Born weights gives
$\mathbb E P_i=D=I/3$ for every input. Thus for every real
multilinear functional $f$ on four Hermitian matrices,
$\mathbb E f(P_1,\ldots,P_4)=f(D,D,D,D)$.

One possible proof of the $4\times4$ exclusion would choose a
universal score $f$ normalized to $f(D,D,D,D)=1$. For each Bob
measurement $Y$ one would bound its contribution with another
multilinear functional $g_Y$ satisfying

* $g_Y\ge0$ on all words of unit rays,
* $g_Y\ge f$ whenever every effect of $Y$ annihilates at least
  one of the four rays.

If four Bob measurements blocked all words, their four majorants
would sum to at least $f$ on each word. A uniform bound
$g_Y(D,D,D,D)<1/4$ would give a contradiction after averaging.

**Barrier.** Even restricting $Y$ to orthonormal bases, every such
universal $f$ requires a cost at least **$2/5$** for some basis.
This holds for signed $f$. For a symmetric, unitarily invariant
$f$, the cost is at least $2/5$ for every basis.

The result concerns a proof method. It gives no game and no
lower bound on the fraction of words a real measurement blocks.
A [second certificate](HESSE.md) gives a related obstruction
even with a score adapted jointly to all four Hesse bases.
Neither certificate rules out exploiting independence of
the inputs, higher moments or additional geometric information.

## A finite certificate for the coordinate basis

Use the following real vectors, writing $P(v)=vv^*/(v^*v)$.

| Label | Vector | Label | Vector |
|---|---|---|---|
| 0 | $(1,0,0)$ | 6 | $(1,0,-1)$ |
| 1 | $(0,1,0)$ | 7 | $(0,1,1)$ |
| 2 | $(0,0,1)$ | 8 | $(0,1,-1)$ |
| 3 | $(1,1,0)$ | 9 | $(1,1,1)$ |
| 4 | $(1,-1,0)$ | 10 | $(1,1,-1)$ |
| 5 | $(1,0,1)$ | 11 | $(1,-1,1)$ |

Sample the rows with probability proportional to their weights.
The first four rows are marked. Independently permute the four
positions and the three coordinates uniformly, then apply the
same random diagonal unitary to all four vectors, its three entries
independent uniform fifth roots of unity. The coordinate permutation
is also the same for all four vectors.

| Labels | Weight | Marked |
|---|---:|---|
| 0 0 1 1 | 2 | yes |
| 0 1 3 3 | 4 | yes |
| 0 1 3 5 | 32 | yes |
| 3 3 5 7 | 16 | yes |
| 0 0 0 0 | 3 | |
| 0 0 0 1 | 6 | |
| 0 0 1 2 | 10 | |
| 0 0 7 10 | 18 | |
| 0 1 5 6 | 8 | |
| 3 3 11 11 | 18 | |
| 3 4 9 9 | 18 | |

Every marked word is blocked by the coordinate basis. Its three
coordinates each vanish on at least one ray, a property preserved
by these randomizations. Two exact identities hold for this
auxiliary distribution.

1. $\mathbb E[P_1\otimes P_2\otimes P_3\otimes P_4]=D^{\otimes4}$.
   The random phases kill every tensor entry unless each coordinate
   occurs equally often in its row and column labels. Indeed the
   multiplicity differences lie between $-4$ and $4$. The
   [verifier](verify.py) computes the remaining 639 entries as
   rational numbers and checks the diagonal values $1/81$ and
   off-diagonal zeros.
2. For every symmetric unitarily invariant real multilinear $f$,
   $\mathbb E[\mathbf1_{\rm marked} f]=\tfrac25 f(D,D,D,D)$.
   Such an $f$ is determined by the homogeneous polynomial
   $f(X,X,X,X)$, by taking the coefficient of $t_1t_2t_3t_4$ after
   substituting $X=\sum_i t_i X_i$. On the eigenvalues it is a
   symmetric quartic in three variables. The elementary symmetric
   polynomials, or the first three power sums, generate those
   polynomials. A spanning list is
   $(\operatorname{tr}X)^4$,
   $(\operatorname{tr}X)^2\operatorname{tr}(X^2)$,
   $\operatorname{tr}X\operatorname{tr}(X^3)$ and
   $(\operatorname{tr}(X^2))^2$.
   On unit projectors the corresponding symmetric forms are the
   averages over all position permutations of
   $1$, $\operatorname{tr}(P_1P_2)$,
   $\operatorname{Re}\operatorname{tr}(P_1P_2P_3)$ and
   $\operatorname{tr}(P_1P_2)\operatorname{tr}(P_3P_4)$.
   The verifier sums their marked contributions with denominator
   135, obtaining $(2/5,2/15,2/45,2/45)$.

By the first identity, the auxiliary distribution evaluates any
multilinear $g_Y$ at $(D,D,D,D)$, since tensor coordinates contain
all products of matrix entries. For the coordinate basis this value
is at least the marked contribution of $f$. The second identity
gives $2/5$ in the invariant case. Rotating the distribution
establishes the same bound for any basis in that case.

For a general universal $f$, rotate the distribution and coordinate
basis together by a common unitary $U$. The marked contribution is
a continuous function of $U$. Its average over the unitary group
equals the marked contribution of the unitarily averaged $f$.
Averaging over position permutations as well leaves the contribution
unchanged. This symmetrized score remains normalized, so the average
is $2/5$. Some rotation therefore has marked contribution at least
$2/5$, and every majorant for that basis costs at least this much.

The auxiliary words need not be independent draws from actual
measurements. Only the first tensor identity is needed to test
the pointwise inequalities of this proposed averaging method.

## Replay

Run `python3 -B verify.py` here for this certificate and
`python3 -B hesse.py` for the joint one. Both use only the standard
library.
