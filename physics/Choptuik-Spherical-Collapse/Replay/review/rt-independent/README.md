# Stage 1 — independent RT existence proof

**17 December 2026 · PASS_COMPUTER_ASSISTED_RT**

[Certificate](certificate.json) · [Mathematical proof](contraction.md) ·
[Isolated rebuild](rebuild.py) · [Checker](verify.py) · [Stage 2–4 input comparison](bridge.json)

## Result

Let \((\mu_B,\omega_B)\) denote the entire refined dyadic reference
in RefAplusB. In the RT parity class fix \(\Re(\omega_4)_{1,0}=0\).
There exists a solution of the full RT equations. With
\(e=\omega-\omega_B\) and \(c_j=2-\mathbf1_{j=0}\) the new proof gives
\[
 \boxed{\displaystyle
 |\mu-\mu_B|+\sum_{i=1}^4\sum_{m,n\ge0}
 c_m c_n(65/64)^m(5/4)^n
 (|\Re e_{i,mn}|+|\Im e_{i,mn}|)<2^{-284}.}
\]
This is one joint estimate on the parameter and all four fields.
The selected equations have a unique solution within the closed
joint ball of radius \(2^{-277}\) in this gauge. The omitted equations
hold at that solution. There is no uniqueness claim beyond this ball.

This establishes the spacetime in the main result of
[Reiterer and Trubowitz, *Choptuik's critical spacetime exists*, §1](https://arxiv.org/abs/1203.3766v1).
The [geometric argument](geometry/README.md) gives an analytic solution
on \(u<0,\ u<v<-u/81\), with regular reflected center and continuation
through \(v=0\). It satisfies
\(\operatorname{Ric}_g=2\,d\phi\otimes d\phi,\ \Box_g\phi=0\).
The pullback by \((u,v)\mapsto e^{-2\pi\mu}(u,v)\) multiplies the
metric by \(e^{-2T}\) and reverses the sign of the scalar. Curvature
is nonzero and grows without bound along an echo sequence.

The following approximate values identify the solution. The
[geometry record](geometry/certificate.json) contains outward rational
endpoints, using the larger \(2^{-277}\) allowance throughout.

| Parameter | Approximate value |
|---|---:|
| \(\mu\), called nu in the records | 0.16830707896344996951 |
| Geometric echo \(T\), called \(K\) in RT | 1.72272620111391067499 |
| Scalar echo \(2T\) | 3.44545240222782134997 |
| Null-coordinate factor \(\rho=e^{-2\pi\mu}\) | 0.34732144768564937527 |

## What was reconstructed

The mathematical specification comes from the [RT equations](https://arxiv.org/pdf/1203.3766v1)
and the repository's written mathematical notes. The only numerical
input files are the two [local copies of RT dyadic data](../../output/verification/inputs/rt/README.md).
They are explicit polynomials whose accuracy is proved here. The
search that produced the polynomials is outside this proof. The
diagnostic comparison with RT's decimal centers uses their stated
values only as targets. The rebuild checks hashes of the coarse,
compressed refined and unpacked refined data. The source archive was
not downloaded again.

The implementation uses no original RT or project executables, inverse
columns, proposed matrices, residuals, numerical ledgers or saved
analytic bounds from earlier calculations. In particular, the supplied
inverse summaries play no role. The proof has five parts.

1. [Residual](residual/README.md). Reconstruct the selected residual
   on its entire support by parity folding in both variables, exact
   transforms modulo 22 proved primes, and unique signed integer lift.
   Bound the weighted residual by \(15312135\,2^{-320}\).
2. [Finite inverse](inverse/README.md). Build both rectangular matrices
   from the coarse polynomial. Propose fresh inverse vectors. Check
   every low column, including its tail, by integer recurrence defects
   and integer multiplication. There are 34,887 primary columns and
   2,925 constraint columns.
3. [High modes](exterior/README.md). Cover 6,679,113 primary and
   2,873,475 constraint coordinates in the rest of the finite rectangle
   with 8,569 boxes. Bound the infinite complement and all omitted
   division shifts analytically. The final implementation includes
   the extra equation at radial input 122, where a zero continuation
   still has a nonzero shifted residual. There are regression tests
   at the truncation boundary.
4. [Inverse and contraction](contraction.md). Pair each column's norm
   with its own defect. At radius \(2^{-277}\) the image-to-radius
   ratio is below .008029 and the Lipschitz bound below .001347.
   The fixed-point error is below .006691 of that radius.
   The sharp operator at the solution has defect below .794868 after
   shrinking both weights by the factor \(1-2^{-36}\). This loss
   is used only to place the differentiated constraints in the domain
   of an injective operator.
5. [Geometry](geometry/README.md). The 81 symbolic checks include
   the homogeneous constraint identities, the Ricci tensor and wave
   operator, and null and Bondi transformations. Analytic reconstruction
   and rational enclosures give frame positivity, curvature, the clock
   and both periods. The conditional hypotheses printed by the geometry
   module are discharged in part 4.

[bridge.py](bridge.py) performs an optional one-way check against the
independent trial, spectral, retention and escape records. It checks
the refined table, radius, record hashes and containment of the relevant
parameter intervals. This comparison is outside the existence proof.
It leaves the downstream proofs, historical cold rebuild and issued
four-stage receipt unchanged.

## Reproduction

Run from the repository root. Use a 64-bit little-endian host with
C++20, signed and unsigned 128-bit integers, 64-bit long, clang++,
GMP including C++ bindings, Python, NumPy, SciPy and SymPy.
Set GMP_PREFIX if the compiler needs a nonstandard GMP prefix.
Allow about 35 GiB of free temporary space and substantial memory for
the dense primary matrix and LAPACK workspace. TMPDIR can select a
volume for temporary data.

~~~sh
.venv/bin/python -B review/rt-independent/rebuild.py --workers 20
.venv/bin/python -B -S review/rt-independent/verify.py
.venv/bin/python -B -S review/rt-independent/bridge.py
.venv/bin/python -B -m pytest -q -p no:cacheprovider review/rt-independent
~~~

The **first** command is the full proof run. It creates an empty tree,
copies the two inputs and 13 new component sources, clears PYTHONPATH,
compiles the kernels and regenerates all component evidence. It adds
the rational checker only after this computation. The run then compares
the regenerated reports, leaf bounds, compact column arrays and joint
certificate against the files here. Use --tree with a new directory
to retain the staged files. The temporary dense matrices are discarded
by the isolated driver. The exact witness vectors can depend on BLAS
and platform. A different valid proposal can cause the strict reproduction
test to fail. Inspect the freshly generated certificate in that case.

The second command quickly checks the saved evidence, column summaries,
component interfaces and rational implications. Regenerating the large
products requires the first command. The third requires the other review
directories. Tests require pytest and python-flint for the optional
high-mode ball arithmetic comparison. No proof kernel calls FLINT or
Arb for interval estimates.

## Checks performed

On macOS arm64 with Apple Clang 21.0.0, CPython 3.12.16, NumPy 2.5.5,
SciPy 1.18.1 and SymPy 1.14.0 the isolated run completed in 206.65 s.
Every report and column array matched. All 55 tests passed.
They include synthetic exact polynomial products, rejection of bad
gauge and symmetry data, direct linear solves, damaged proof records
and failures of the contraction and injectivity conditions.

In a separate Clang run with `-fsanitize=undefined -fsanitize-trap=undefined`,
the residual and high-mode kernels regenerated their reports. Both
rectangular operators were rebuilt and all integer products rechecked
using the rounded proposals from the first calculation. The sanitized
results matched, with no traps. The range arguments in the individual
proofs explain why the integer types suffice.

An additional [full-size control](controls.py) uses direct rational
elimination on 978 selected lines with 151,585 output nodes, checks
all 93,297 rows of the scalar column by a separate differenced
equation and recomputes five extremal inverse products with no matrix
rounding. The latter split each signed matrix entry into a quotient
and remainder in base \(2^{27}\). Proposal integer mass below
\(2^{31}\) keeps each limb dot product below \(2^{58}\) in magnitude.
Python integers recombine them before taking absolute values. The
full-size checks all passed. To repeat them with fresh matrices run

~~~sh
.venv/bin/python -B review/rt-independent/controls.py
~~~

This is a computer-assisted proof with hand arguments. It assumes
correct implementations of the documented integer, rational and
symbolic operations, compiler and ABI behavior, memory, threads, file
handling and hardware. Floating-point computations propose candidates
whose defects are bounded separately. The analytical lemmas and the
correspondence between mathematics and code remain subject to human
review. No proof assistant or external peer review is claimed.
