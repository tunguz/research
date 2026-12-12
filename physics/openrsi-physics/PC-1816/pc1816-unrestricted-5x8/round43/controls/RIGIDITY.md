# Six Cabello inputs determine Alice and the marginal

**Round 43 theorem.** Consider any shared two-qutrit state and finite POVMs.
Alice has five settings of three outcomes each. Suppose six of Bob's
settings have three outcomes each and satisfy the labelled support conditions
below. If Bob has at most eight settings altogether, a perfect classical
strategy exists for the quantum support predicate. This allows *any* two
additional Bob POVMs, arbitrary finite numbers of outcomes on those inputs,
and arbitrary effect ranks on every input. No effect, matrix entry or shared
state is fixed in advance.

The support conditions specify 48 zeros and 12 strictly positive entries
among the 270 entries on the six inputs. All 210 other entries there are
free. The six inputs are two complete coordinate-pair groups in the
Cabello control, involving pairs \((c,i)\) and \((c,j)\) with the same
center \(c\). There are three choices of center. The new step is a
rigidity argument that recovers the actual Alice measurements from this
partial support. The final lower bound then uses the prior fixed-Alice
theorem in [the variable-state kit](../../../pc1816-variable-state/PROOF.md).

## Conditions

Alice's first setting has outcomes labelled by the three coordinates.
Her other four settings are labelled by independent signs \((s,r)\)
at \((i,j)\) relative to coordinate \(c\), each with outcomes
\(t=0,1,2\). These are just labels. The four settings in the control
correspond, in order, to flipping no coordinate, then coordinate 2, 1, or 0.
A sign is negative if exactly one coordinate in its pair is flipped.

For each leaf \(i\ne c\) and each \(t\) require a distinct Bob input.
Write \(k\) for the remaining coordinate. Name this input's outcomes
\(d,+,-\). Against Alice's first setting require

| Alice outcome | \(d\) | \(+\) | \(-\) |
|---|---|---|---|
| \(c\) | 0 | ? | ? |
| \(i\) | 0 | 1 | 1 |
| \(k\) | ? | 0 | 0 |

Here 1 denotes positive probability. In each signed setting require the
joint probability of Alice's outcome \(t\) with Bob's outcome *opposite*
the leaf's sign to vanish. These are the other four zeros per input.
The matcher permits arbitrary Bob input and outcome order, with Alice's
labels as just specified. Relabellings of Alice preserve the theorem.

## Proof

For every physical Bob effect \(E\) write \(B\) for the positive
unnormalized conditional matrix on Alice, characterized by
\(\operatorname{Tr}(A B)=\operatorname{Tr}[(A\otimes E)\rho]\).
On every Bob input these matrices sum to the same Alice marginal \(G\).
This representation works directly for mixed states. A zero pairing
between positive matrices means their ranges are orthogonal, by the
squared Frobenius norm of the product of their positive square roots.

**Small support.** Compress to the support of \(G\), which contains the
ranges of all conditional matrices. In dimension one select any nonzero
effect on each input. In dimension two write each nonzero compressed
matrix as a positive multiple of \(I+v\cdot\sigma\) with \(|v|\le1\).
Choose a direction \(n\) avoiding all finitely many planes perpendicular
to nonzero Alice Bloch vectors and choose its sign to make its dot
product with the marginal Bloch vector nonnegative. Completeness lets
Alice choose a positive dot product at every setting having a nonscalar
effect, and a nonzero scalar otherwise. Bob can always choose a
nonnegative dot product because his conditional matrices sum to \(G\).
Zero pairing would require antipodal unit Bloch vectors, which these
choices preclude. Hence only \(G>0\) in dimension three needs analysis.

**First Alice setting.** Call its three effects \(A_c,A_i,A_k\).
For a Bob input of the indicated pair let \(D,P,Q\) be the conditional
matrices at \(d,+,-\). The table gives

\[
 \operatorname{ran} D\subseteq\ker(I-A_k),\qquad
 \operatorname{ran}(P+Q)\subseteq\ker A_k.
\]

Since \(D+P+Q=G\) is invertible, these orthogonal subspaces span all
three dimensions. Thus \(A_k\) is a projection commuting with \(G\).
Using the other pair gives the same conclusion for \(A_i\).
The two leaf projections are nonzero by their required positive entries,
and orthogonal since their sum is bounded by the identity. The remaining
effect \(A_c\) is the complementary projection.

If \(A_c=0\), one leaf, say \(i\), has rank one. Both plane effects
\(P,Q\) for each input of that pair must then be supported on the
line of \(A_i\) and nonzero. For any signed setting all three of its
effects would annihilate this line, using the required zero at each
of the three corresponding inputs. That contradicts completeness.
Therefore all three projections have rank one. Use them as the coordinate
basis. The marginal is diagonal with entries \(g_\ell>0\).

**Signed settings.** Every signed effect with label \(t\) is perpendicular
to a plane effect on each of the two corresponding Bob inputs. For pair
\((c,i)\) this plane effect has range in
\(\operatorname{span}\{e_c,e_i\}\) and contains a vector with nonzero
\(i\) component by strict positivity in the table. The other pair gives
a vector with nonzero \(j\) component in its own plane. These two
vectors are independent, so the signed effect has rank at most one.
Three such effects summing to the identity must be the projectors of
an orthonormal basis, by unitarity of a square matrix whose columns
give its rank-one summands.

Each \(P,Q\) has rank one. Indeed, if it filled its entire plane, the
signed ray required to annihilate it would lie on the remaining coordinate
axis, inconsistent with the required annihilation of the other pair's
plane effect. Moreover these two rays have nonzero components at both
\(c,i\). Their \(i\) components are nonzero by assumption, and the
off-diagonal entries cancel in their diagonal, full-rank plane sum.
If one \(c\) component vanished both would vanish.

**Ratios.** In the \((c,i)\) plane write the two rays as \((1,h)\) and
\((1,h')\). They are orthogonal for the inverse metric
\(\operatorname{diag}(1/g_c,1/g_i)\), since transforming their weighted
outer products by the inverse square root of their sum gives two
rank-one terms summing to the plane identity. Thus
\(\overline h h'=-g_i/g_c\).

The two annihilation conditions force a signed Alice ray to have nonzero
central component, since otherwise both leaf components would vanish.
In coordinates \((c,i,j)\) its direction is consequently

\[
 v_{t,s,r}=(1,z_{t,s},w_{t,r}).
\]

The two possible \(z\)'s are \(-1/\overline h\) and
\(-1/\overline{h'}\) in some order. They depend only on \(t,s\)
because the same designated Bob ray applies at either value of \(r\).
Likewise \(w\) depends only on \(t,r\). In particular

\[
 \overline z_{t,+} z_{t,-}=-g_c/g_i,\qquad
 \overline w_{t,+} w_{t,-}=-g_c/g_j .
\]

For every \(t\ne u\), orthogonality in each of the four bases gives
\(1+\overline z_{t,s}z_{u,s}+\overline w_{t,r}w_{u,r}=0\).
Subtract the two equations differing only in \(s\). The strictly
negative real ratios \(q_t=z_{t,-}/z_{t,+}\) satisfy \(q_t q_u=1\)
for every pair of distinct outcomes, forcing all three ratios to be
\(-1\). Subtraction in \(r\) gives the same result for \(w\).

It follows that \(|z|^2=g_c/g_i\) and \(|w|^2=g_c/g_j\), independent of
the outcome. Normalizing the three columns in a signed basis now uses
the same factor. Their row norms must also be one, giving
\(|z|=|w|=1\) and \(G=I/3\).

**Identification.** The four bases are the coordinate sign changes
of the unflipped one. After diagonal phase changes, which preserve all
these sign relations, its first row and column are all ones before
normalization. The two other columns each have entries
\((1,\omega,\omega^2)\) up to swapping the last two coordinates,
because two unit complex numbers summing to \(-1\) are the primitive
cube roots. Orthogonality forces opposite orders. This identifies
Alice's five measurements with Cabello's up to unitary, phases and
relabelling. The fixed-Alice lower bound now rules out a perfect
nonclassical support predicate with at most eight Bob settings.

## Exact replay

From `round43` run

```sh
python3 -B controls/verify.py
python3 -B controls/rigidity.py
python3 -B ../../pc1816-variable-state/verify_short.py
```

The first script independently reconstructs the labelled support.
The second checks the finite steps of the argument, including the
pair-equation matrix for \(\log(-q_t)\), the signs, the phase orderings
and the matching of all six, seven and eight element subsets. It checks
the sparse hypotheses directly, removes each required entry in turn,
and tests reordered anchors with extra outcomes on the two free inputs.
The continuous implications are proved above. The third script certifies
the imported fixed-Alice lower bound by exact arithmetic.

The condition holds for 3 of the 84 six-input subsets, 9 of the 36
seven-input subsets and every one-input deletion. These counts describe
which labelled subsets contain the specified pattern. The theorem
applies to every completion of that pattern, including completions with
different POVMs and different support on the free entries.
