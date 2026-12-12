# A minimal weakening that passes the first moment test and fails a conditional test

Consider the five Alice and six Bob bases listed in the accompanying integer record. They have 66 zero pairings in the identity-state finite-field template. Restore 20 of those pairings, leaving 46 forbidden joint outcomes. Exhausting the 243 Alice assignments shows that the remaining 46 still preclude every deterministic strategy. Removing any single one of the 46 permits a deterministic strategy. [Zero entries and Gram matrix](gram.json)

The integer matrix in the record, divided by $10^6$, is a positive semidefinite Gram matrix of rank 20. Its first vector $u$ has squared norm one. For each of the eleven settings the matrix records the first two outcome vectors $v_0,v_1$; set $v_2=u-v_0-v_1$. In every setting these three vectors are pairwise orthogonal and all have positive squared norms. Of the 270 cross-party inner products, exactly the 46 specified ones vanish and all 224 others are strictly positive.

This is an exact feasible certificate for the first-level vector relaxation, with nonnegative pair moments. Its vectors satisfy the necessary constraints for a quantum strategy at that level. The conditional moment constraints below prove that no complex quantum measurements can realize this weakened game. In particular, an obstruction at this level for the full 66-zero template cannot cover this minimal weakening. The finite-field census allows projective qutrit measurements and its own field arithmetic. The present relaxation allows arbitrary moment-vector dimension. [Finite geometry](../control25/verify.py)

For discovery we solved the rational linear moment constraints with a positive semidefinite variable, identified three small-integer null vectors, and solved the resulting linear equations exactly after rounding free entries to millionths. The standalone replay checks the resulting integer matrix independently by exact Schur complements, including the rows corresponding to zero pivots. It regenerates the finite basis labels, checks all outcome products and exhausts the classical tests, including every one-zero deletion. Run `python3 -B verify.py` from this directory. [Verifier](verify.py)

## Conditional moments exclude the same 46-zero game

For any complex quantum strategy with arbitrary finite POVMs and shared state, the **sum of the 46 forbidden joint probabilities is at least $566173/10000000$**. The sum counts conditional probabilities at their respective input pairs, with no input-distribution factor. This result concerns this particular minimal weakening. [Integer dual](conditional.json) · [Exact replay](conditional.py)

Purify the state and dilate the finitely many local POVMs to projectors on a common larger local Hilbert space. Denote Alice's projectors by $A_{ia}$ and Bob's by $B_{jb}$, and let $\psi$ be the state vector. For each Bob outcome $(j,b)$ take the real part of the Gram matrix of the eleven vectors
$$
B_{jb}\psi,\qquad A_{i0}B_{jb}\psi,\quad A_{i1}B_{jb}\psi\quad (0\le i<5).
$$
Call this positive semidefinite matrix $M^A_{jb}$. Define $M^B_{ia}$ in the same way with the roles interchanged; it has size 13. In these matrices $e$ is the first coordinate vector. Let $s_{i0},s_{i1}$ be the two coordinate vectors for setting $i$ and put $s_{i2}=e-s_{i0}-s_{i1}$. For each conditional block $M$ all distinct outcomes of a setting satisfy $s_{ia}^T M s_{ia'}=0$. Moreover:

- For each $j$, $\sum_b M^A_{jb}$ is the same unconditional Alice Gram matrix, by commutativity between parties, orthogonality and completeness of Bob's outcome projectors. Its $(0,0)$ entry equals one. The corresponding statements hold on Bob's side.
- Each cross probability $p_{iajb}=s_{ia}^T M^A_{jb}e$ also equals $s_{jb}^T M^B_{ia}e$ and is nonnegative.
- Summing traces on Alice's side gives at most $6(1+5)=36$, since at each Alice setting the two included squared norms sum to at most the norm squared of $B_{jb}\psi$. Bob's side contributes at most $5(1+6)=35$.

Let $C$ be the sum of the 46 forbidden probabilities computed from the Alice-side blocks. To this objective the verifier adds the stored multiples of the within-setting orthogonalities, the equalities of sums of conditional blocks and the cross-party probability equalities. It adds a multiple $y_A$ or $y_B$ of each uncentered normalization entry and subtracts a nonnegative weighted sum $\sum\nu p$. Finally it adds $\epsilon\sum_M\operatorname{tr}M$ with $\epsilon=100/10^7$. The coefficient matrix of **each** of the 33 conditional blocks in the resulting sum is positive definite, checked by rational Schur complements after clearing the common denominator. Thus
$$
0\le C+y_A+y_B-\sum\nu p+\epsilon\sum_M\operatorname{tr}M,
\qquad C\ge -y_A-y_B-71\epsilon.
$$
Substituting the two rational normalization multipliers gives the stated positive bound. Consequently this game cannot be won perfectly in complex quantum theory, even though its first-level Gram matrix has precisely the desired support.

Run `python3 -B verify.py` and `python3 -B conditional.py` to replay the two results. Both use the Python standard library.
