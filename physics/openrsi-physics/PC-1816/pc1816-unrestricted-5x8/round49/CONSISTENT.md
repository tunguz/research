# Integer obstructions from both conditional Gram matrices

Suppose the specified events have probability zero. The following
test works in arbitrary finite dimension and allows unused outcomes.
It is implemented in [consistent.py](consistent.py).

Purify the state and dilate the local POVMs to projective measurements.
One can append initialized local ancillas and extend each measurement
isometry to a unitary, using its own unitary for each input. On the
enlarged space write $A_i,B_j$ for individual projections, with input
labels included in the indices. Opposite parties commute.

Use the real part of the inner product throughout. Take the joint
Gram matrix of
$$
     \psi,\qquad A_i\psi,\qquad B_j\psi.
$$
The cross entry is $p_{ij}=\|A_i B_j\psi\|^2$. A forbidden pair thus
kills the **vector** $A_iB_j\psi$. These vectors can be omitted before
forming the next matrices.

For each $j$ use the conditional Gram matrix of $B_j\psi$ and all
$A_i B_j\psi$. For each $i$ also use the one of $A_i\psi$ and all
$A_i B_j\psi$. All matrices are positive semidefinite. Impose the
following homogeneous linear equations.

* The joint cross entries vanish on forbidden pairs.
* Within a conditional matrix, distinct answers to the same input
  are orthogonal. Its entry against the first vector equals the
  corresponding joint cross entry.
* Sum the matrices conditioned on the answers to a single Bob input,
  using zero vectors on forbidden positions. The result is the joint
  submatrix on $\psi$ and Alice's vectors. This follows by inserting
  $\sum_j B_j=I$ for that input. Impose the exchanged identities too.

In every matrix the answer vectors at an input sum to its first
vector. Eliminate the last available answer in each input by that
identity. If no answers remain in a conditional input, the conditioning
vector vanishes and the entire conditional matrix is zero. In summing
back into the joint submatrix it suffices to use its retained rows.
The eliminated answer in a conditional matrix can differ from the
one eliminated in the joint matrix.

[control.py](control.py) constructs all 43 reduced matrices of
Cabello's $5\times9$ realization and checks the 2,822 equations in
exact arithmetic. Under vectorization, the vectors are represented by
$I$, $A_i$, $B_j^{\mathsf T}$ and $A_iB_j^{\mathsf T}$, each divided by
$\sqrt3$. Inner products are real parts of Hilbert–Schmidt products.

## Certificate

Write the equations as $L(M)=0$ on the tuple $M$ of reduced matrices.
Each archive row of type `consistent` contains an integer multiplier
for every equation. Sum the weighted coefficient matrices, adding
each term to both symmetric positions (twice on the diagonal). This
produces $2L^*y$. The verifier checks **strict positive definiteness**
of every resulting block by [exact elimination](../round44/loss.py).
Its inner product with $M$ must be strictly positive since the joint
state has norm one. The equations give zero, a contradiction.

This test certifies impossibility of perfect play. It supplies no
numerical loss estimate. [discover.py](discover.py) searches for
multipliers by reducing the squared distance of $2L^*y-I$ from the
positive semidefinite cone. Spectral projections and quasi-Newton
iterations are used only in discovery. Rounding must pass the integer
test before a certificate is accepted. Neither the optimizer's status
nor a floating-point eigenvalue enters the proof.

