# Exact pair cone and maximum clique at the order-five Fourier point

For six Alice settings there are 729 words, in lexicographic outcome order. Join two distinct words when a common Bob measurement cannot exclude them at the specified marginal. The clique number at the Fourier point of the second order-five family, with marginal $I/3$, is **15**. The round-eleven report lists a heuristic Fourier value of 14, while its stored deep-scan JSON gives `clq_at_I = 8`. Neither value supplied an upper bound. A clique is a lower bound on the number of Bob settings required to cover all words.

## Pair cone

A rank-one steered effect excludes a word if its direction is perpendicular to a ray in that word. To exclude two words, the effect can be supported on the perpendicular plane of a shared ray or on the common perpendicular line of two distinct rays, one from each word. These possibilities are exhaustive. Positive steered effects sum to the fixed marginal. Conversely, a positive decomposition of a full-rank marginal $G$ into such effects gives a Bob POVM by conjugating the terms by $G^{-1/2}$ in a purification. Hence positive cone membership is equivalent to joint excludability. Applying this to a word paired with itself verifies viability.

The Fourier geometry consists of three axes and the 15 rays $(1,t,t^2)$ with $t^{15}=1$. Basis $k$ after the computational basis uses phase exponents $3k+5a$ modulo 15 for $a=0,1,2$. Rotation of all exponents is the diagonal unitary with entries $1,t,t^2$. Complex conjugation negates them. Complex conjugation followed by reversal of coordinates fixes the phase exponents and exchanges the first and third axes. These 60 actions preserve $I/3$. They give 5,220 unordered word-pair orbits including diagonals. The 153 pair-perpendicular line generators also occur when a common-plane generator could already supply the same direction. Such redundant generators leave the cone unchanged.

## Positive and negative certificates

The verifier encloses the Cartesian components of the unnormalized rays with 100-bit fixed-point intervals. It constructs a fifth root from $c=(\sqrt5-1)/4$ and $s=\sqrt{1-c^2}$, and a cubic root $(-1+i\sqrt3)/2$. Their powers give the fifteenth root and all reference rays. Product, division and square-root bounds round outwards using integer arithmetic.

For a common plane through $r^\perp$, take $p=\overline{r\times e}$ for the indicated coordinate axis $e$, and $q=\overline{r\times p}/\|r\|$. These are orthogonal vectors of the same norm. Each plane sample is a projector along $d p+(a+i b)q$ for explicit integers. A positive certificate specifies at most nine line or plane samples. Interval Gaussian elimination on independent rows of their normalized Hermitian-coordinate columns verifies that the coefficients reconstructing the target on those rows are strictly positive. For nine samples, the independent rows already span all nine real equations. For smaller supports we additionally prove the target belongs to the exact column span.

For a sparse support of size $k<9$, replace every normalized column by its unnormalized algebraic integer column over $\mathbb Z[\zeta_{60}]$. Multiply the plane vector by $\|r\|$ before taking its projector, and store twice the real Hermitian coordinates. These operations scale each column by a nonzero positive scalar. Most small-support certificates use the basic samples with $|d|,|a|,|b|\le2$. Under every cyclotomic embedding the entries of the Fourier rays have magnitude at most one. The same rank calculation can use the integer real seed $H_0$ with entries of magnitude at most two. The unnormalized line vectors then have entries bounded by 8, $p$ by 2 and $\overline{r\times p}$ by 8. The plane vector has entries bounded by $2\cdot3\cdot2+\sqrt8\cdot8<35$. The Euclidean norm of a doubled projector column in nine coordinates is below $3\cdot2\cdot35^2<10^4$. For any further integer sample, its doubled projector column has norm at most $6(6|d|+8|a|+8|b|)^2$. The verifier multiplies the appropriate bounds for the selected columns by the target’s one-norm and checks that this Hadamard bound is strictly below the prime for each sparse support.

The prime $P=15\cdot2^{229}+1$ exceeds this bound. The verifier proves primality by Proth's test with base seven, proves that its supplied finite-field element has order 60, and runs Gaussian elimination in all 16 images $\zeta_{60}\mapsto u^j$ with $\gcd(j,60)=1$. In each image the target lies in the modular column span. Hence every augmented minor of size $k+1$ vanishes in every image. The cyclotomic polynomial splits into those 16 distinct factors modulo $P$, so the minor belongs to $P\mathbb Z[\zeta_{60}]$. Dividing it by $P$ gives an algebraic integer with absolute value less than one in every embedding. Its integer norm forces it to be zero. This proves all the missing real equations using the independent $k$ rows already selected.

A negative certificate gives a rational Hermitian form $H$ with negative pairing against the target. The verifier checks each eligible line expectation and both diagonal terms and determinant of its restriction to each entire shared plane. Their nonnegativity separates the full cone, including rank-two effects in the planes.

The replay verifies every pair-orbit certificate before adding its edges. It then searches for a maximum clique on the full graph. Every color class used in pruning is independent in the current candidate subgraph, so a clique can add at most one vertex per class. With 28,455 incompatible unordered pairs, an explicit 15-clique and exhaustion of 41,513 search nodes give matching bounds. All 729 single-word checks pass.

## Replay

Run from this directory with Python 3.9 or later.

```sh
python3 -B verify_f3.py
```

Replay uses the standard library and the supplied compressed certificate. The optional witness generator uses NumPy, SciPy and CVXPY. Floating-point routines only propose supports and separating forms. Exact verification recomputes their ray incidences, positivity, span and clique bounds.

## Rational real seed at a nonmaximal state

For the real seed $H_0=\tfrac13\begin{pmatrix}1&2&2\\2&1&-2\\2&-2&1\end{pmatrix}$, take $G=\mathrm{diag}(30794192,38511493,30694315)/10^8$. This is a specified, cycle-averaged replacement for the nonmaximal state in the round-eleven scan. At this $G$ the exact maximum clique is **34**. The five cyclic shifts and complex conjugation preserve both the family and $G$. Their 28,449 orbits classify 52,822 incompatible and 213,263 compatible pairs including diagonals. The full incompatibility graph has maximum clique 34. The 729 diagonal positive decompositions certify viability at the stated marginal. Replay with `python3 -B verify_f3.py --point H0`.

For the Fourier case, the same value applies to the exact CKM label `F3_d90`. All its entry magnitudes equal $1/\sqrt3$. Multiplying by diagonal row and column phases makes the first row and column constant. The remaining entries of a dephased order-three complex Hadamard form the two Fourier rows in one of the two possible orders; interchanging its last two columns exchanges those orders. The diagonal row rephasing commutes with the phase generator, column rephasing and column permutations preserve the bases, and $I/3$ is invariant.

A builder for either certificate can be run with `PC1816_POINT=F3 python3 -B build_f3.py` or `PC1816_POINT=H0 python3 -B build_f3.py` in a Python environment containing NumPy, SciPy and CVXPY/Clarabel. The certificates are the replay inputs.

## Full marginal reconstructed by rerunning the archived solver

The rerun of the round-eleven solver produced a near-diagonal Hermitian matrix at $H_0$. The [input record](../points/inputs.json) stores its binary64 entries in hexadecimal. The verifier treats these coefficients as exact dyadic rationals and divides by their exact trace to obtain a qutrit marginal. It checks positive definiteness by strict diagonal dominance. The earlier scan stored summary statistics and did not retain the original matrix.

At this reconstructed marginal the exact clique number is also **34**. The state breaks the phase symmetry, so the proof checks individual pairs directly. The 561 separations prove the 34-clique. A graph supplied with the certificate guides an exhaustive search for a larger clique. Every time a coloring prunes a branch, the verifier requests compatibility proofs for every pair within each color class used. Every time the search removes a candidate from the branch containing a vertex, it requests compatibility of that candidate with the vertex. An upper bound then follows by induction on the branches after checking all resulting requests; any other pair can be an edge. The search uses 1,854 nodes and 55,116 distinct compatibility witnesses. A further 729 compatible self-pairs prove viability. All 55,845 primal certificates have nine independent projector columns. Run `python3 -B verify_h0_fresh.py`.

Pass `--self-test` to the Fourier/diagonal verifier to exercise the ineligible-line, wrong dual sign, spurious small-support span, and larger-clique controls.

## Two secondary diagonal comparisons

At real grid point 547, the reconstructed diagonal comparison has exact clique number **49**. At real grid point 659 it is **34**. These refer to the diagonal states in the [input register](../points/inputs.json). The lower cliques and initial rigorous upper graphs come from the [grid verifier](../grid/certify_point.py). Two additional positive pair orbits close the upper bound at point 547, and eight close it at 659. All 729 self-pairs are viable at both states. [Supplementary verifier](secondary/secondary_proof.py)

For example, at point 659 the two pairs (25,554) and (25,614) both admit the same six-line positive decomposition. A line lying in the common ray's perpendicular plane is eligible even when its other defining Alice ray is absent from both words. Full-dimensional residual correction does not apply to this six-dimensional column span. The verifier first checks exact eligibility and strict positivity on independent equations for each sparse support. To prove the remaining equations, let $M$ be the common denominator of the rational CKM seed and use $M$ times every Alice ray. All resulting coordinates belong to $\mathbb Z[\zeta_{20}]$. Each line vector has coordinate magnitudes at most $2M^2$ under every embedding. A basic common-plane sample $du+(a+ib)v$ has coordinates bounded by $6M$. Hence $216M^4$ bounds the norm of every doubled projector column in a short support. For the integer target $g$ and $k$ columns, all minors involving the target are bounded by $\|g\|_1(216M^4)^k$. Gaussian elimination checks the target span in all eight primitive twentieth-root images modulo successive distinct Proth primes. When their product exceeds the bound, every minor vanishes by the algebraic-integer norm argument above. A 9-column positive certificate only needs interval Gaussian elimination. The cyclic phase symmetry transfers each verified pair to its entire orbit because the target is diagonal.

The stand-alone command `python3 -B secondary/secondary_proof.py` checks all ten supplementary pair certificates. Applying these to the original rigorous upper graphs and computing their clique numbers reproduces the stated upper bounds.
