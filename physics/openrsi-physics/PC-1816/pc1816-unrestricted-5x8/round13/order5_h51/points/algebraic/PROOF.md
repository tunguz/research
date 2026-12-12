# Exact clique numbers at the icosahedral and Peres seeds

For the six bases of the second order-five family, fix the maximally mixed Alice marginal. The incompatibility graph on all 729 labelled Alice words has the following maxima.

| Round-eleven seed | Scan indices | Maximum | Unresolved unordered distinct pairs in the representative |
|---|---|---:|---:|
| Icosahedral seed and its two cyclic row permutations | 2, 4, 6 | 44 | 20 |
| Peres with nonzero middle-row entries | 3, 7 | 41 | 250 |
| Peres with a zero in the middle row | 5 | 32 | 0 |

All 729 single words are feasible in each representative. The verifier puts every unclassified pair into the upper graph and omits it from the lower graph. Exhaustive greedy-coloring branch and bound gives the same maximum in both graphs for each row. Run `python3 -B verify.py` in this directory. It uses the standard library and the arithmetic helpers in the neighbouring round-thirteen geometry directory.

## Coordinates and symmetry

All rays use the round-eleven column ordering, preceded by the three coordinate rays. The icosahedral seed is a circulant matrix with first row proportional to $(2,1-\sqrt5,1+\sqrt5)$. Its other two row permutations agree with column permutations. The Peres seed is proportional to the matrix with rows $(\sqrt2,1,1)$, $(\sqrt2,-1,-1)$ and $(0,\sqrt2,-\sqrt2)$. Reversing the order of its coordinates, exchanging its last two columns and changing column signs gives the second cyclic row permutation. Reversing the coordinates sends the generator $D$ to a scalar multiple of $D^{-1}$, preserving its orbit of five bases.

All three representative graphs admit the cyclic basis shift and complex conjugation. A diagonal coordinate sign change exchanges columns 1 and 2 at both Peres representatives. At the Peres representative with a middle-row zero, the coordinate reversal also acts independently on the coordinate basis, after composing with conjugation if required. The verifier checks the signed-matrix identities as affine polynomial identities in the corresponding square root. It traverses 28,449, 14,427 and 8,113 orbits of unordered pairs including single words, in the order of the table.

## Conic tests

For two words, a steered rank-one term must hit a selected ray from each word. Distinct selected labels give the line perpendicular to their two rays. A common label allows its whole perpendicular plane. All 153 pair cross products are nonzero, as checked by the strict lower bound on each squared norm before normalization. Equal lines may occur repeatedly. Keeping the full list preserves eligibility in the Peres geometry.

A primal certificate gives up to nine allowed rank-one projectors whose cone contains the identity. A projector from a shared plane is specified by integer coefficients in its two remaining basis columns. The verifier uses outward-rounded integer intervals to solve the independent equations and prove strict positivity of the weights. A nine-column nonsingular matrix spans the Hermitian space. For a shorter support it separately proves exact consistency of the remaining equations by the rank test below.

A dual certificate gives a Hermitian linear functional of negative trace whose evaluations are nonnegative on all eligible lines and two-dimensional compressions. The two diagonal entries and determinant of each compression suffice. These checks establish incompatibility for arbitrary finite Bob POVMs.

At three exceptional icosahedral singletons the five orbit outcomes have the same column $j$. In that column the three real entries have the values $2,1-\sqrt5,1+\sqrt5$ in some order. The flat sign vector with its sole minus sign at the 2 is perpendicular to that column. Its five $D$-translates hit the five selected rays and the average of their normalized projectors is $I/3$, by summing the nontrivial fifth roots of unity. The same decomposition works for two words with the same constant orbit column and different coordinate outcomes.

## Exact rank test for boundary supports

Use unnormalized vectors in the integer ring $\mathbb Z[\zeta_{40}]$. It contains the imaginary unit, the fifth roots, $\sqrt2=\zeta_{40}^5+\zeta_{40}^{-5}$ and $\sqrt5=1+2(\zeta_{40}^8+\zeta_{40}^{-8})$. The verifier doubles the nine real Hermitian coordinates of each outer product to clear the factors of two in real and imaginary parts. Individual positive scalings preserve the cone and column span.

For a support of size $k<9$, the interval solve already establishes column rank $k$. The code checks that the target is in the modular column span at every primitive 40th root in the finite field of the proved Proth prime $P$ in `f3_rank.py`. Consequently every $(k+1)$-minor of the augmented integer-algebraic matrix vanishes in every one of the sixteen residue embeddings. The cyclotomic polynomial splits into distinct roots modulo $P$. Each such minor therefore belongs to $P\mathbb Z[\zeta_{40}]$.

Each conjugate of an original ray coordinate has magnitude at most 4. For cross-product rays this bound becomes 32. The original short plane samples also have coordinate magnitude below 32. Each doubled projector entry is thus at most 2,048 in absolute value and each column norm at most 6,144 at every embedding. Hadamard’s bound gives absolute value at most $6144^9<P$ for each minor and each conjugate. A nonzero multiple of $P$ has algebraic norm of absolute value at least $P^{16}$, a contradiction. This proves exact consistency. Custom high-height samples are restricted to full-rank interval proofs.

`build.py` and `refine.py` are discovery programs using NumPy and SciPy. Their proposed witnesses are checked in `verify.py`. The few unresolved pairs contribute only to the upper graph.
