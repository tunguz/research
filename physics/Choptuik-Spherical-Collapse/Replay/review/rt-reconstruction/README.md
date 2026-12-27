# Stage 1 inverse columns and exterior rectangles

**17 December 2026 · PASS_RECONSTRUCTED_STAGE1_OPERATORS**

[Combined certificate](certificate.json) · [Fresh rebuild](rebuild.py) ·
[Saved-evidence checker](verify.py) · [Separate comparisons](audit.py)

The two preconditioned linearizations at the coarse RT polynomial have
bounded two-sided inverses. The proof includes every real low column,
every allowed output mode, the finite exterior grid and its infinite
complement. The estimates use the RT equations, gauge, parity conventions
and weights in [the paper](../../paper/four_stage_review/echo.tex).

| Quantity | Primary system | Constraint system |
|---|---:|---:|
| Low columns independently constructed and tested | 34,887 | 2,925 |
| Rows per column, including the high output | 93,297 | 17,355 |
| Entries checked with an exact rational solve | 3,254,852,439 | 50,763,375 |
| Maximum low defect, upper bound | 0.457785852 | 0.513364393 |
| Real high columns covered inside the finite grid | 6,679,113 | 2,873,475 |
| Rectangles in the fresh proof | 6,454 | 2,446 |
| Earlier rectangles individually rechecked | 6,086 | 2,483 |
| Maximum high defect including both tails, upper bound | 0.924047583 | 0.794831717 |
| **Ordinary inverse norm, upper bound** | **318.796586** | **13.053416** |
| Previously reported norm bound | 348.936 | 13.055 |

The defects use the auxiliary component factors specified in the finite
proof. The inverse norm uses the original weighted sum, with no auxiliary
factors. All numbers in the table are rounded outwards.

## Evidence and independence

1. [Finite construction and two product proofs](finite/README.md).
   Read [RefA.dat](../../output/verification/inputs/rt/RefA.dat), form the
   quadratic derivatives and division terms, fold the weighted signed modes,
   then solve the triangular transport equations with Gaussian integers.
   The low primary block includes the scalar replacement. A numerical
   factorization proposes inverse vectors. Only their integer coordinates
   enter the two defect calculations. One traverses candidate columns,
   the other traverses output rows in reverse order. Both independently
   compute the mass and all three charges. The 37,812 records agree
   exactly. [Finite receipt](finite/certificate.json)
2. [Exact second construction](oracle/README.md). Build the primary
   forcing from the two signed equations before reflection reduction.
   Multiply ordinary Chebyshev polynomials, divide by the radial variable
   by polynomial division and solve the undifferenced equations over the
   rationals. Every one of the 3,305,615,814 real matrix entries was
   included. The worst discrepancies use less than 5.39% and 3.78% of
   the respective per-column error allowances.
   [Primary ledger](oracle/primary.jsonl.xz) · [Sharp ledger](oracle/sharp.jsonl.xz)
3. [High input proof](exterior/README.md). A separate integer solver
   uses residuals at rectangle midpoints, controls their variation over
   the whole rectangle and propagates a Euclidean error radius per
   coefficient. It subdivides its own cover. The homogeneous continuation
   below the last retained mode, omitted division shifts, and all
   frequencies beyond the finite grid have explicit allowances.
   [New cover](exterior/boxes.txt) · [Exterior receipt](exterior/certificate.json)
4. [Combining the estimates](join/README.md). Recount the two grids,
   check exact parity coverage, derive the tail masses a second way and
   take the supremum over the low and high input columns. The defect
   below one in an equivalent norm gives a right inverse. Injectivity
   follows because the candidate acts by a square finite block and the
   identity on its complement. A second application of the column estimate
   keeps the individual field costs and improves the ordinary norm bound.
   [Exact inequalities](join/certificate.json)

The core computation uses no former Stage 1 program, inverse summary,
rectangle list, or stored inverse vector. A second run staged the new
computational sources and only the two RT input files in a separate
directory. It reproduced all 12 core artifacts byte for byte, including
the hashes of the large operator and candidate files. The coarse table
alone supplies the inverse calculation. The refined table supplies
the polynomial gaps for the subsequent contraction estimate.

### What the comparisons establish

The older finite summaries do not contain their actual candidate vectors.
The mathematical claim that vectors meeting their bounds exist can still
be tested. For **each** low column our unscaled defect and paired inverse
estimate improve on the respective earlier limits. The candidate norms
themselves are often slightly larger. Multiplying the fresh low block by
the single factor \(1-2^{-20}\) gives simultaneous strict slack in every
published total defect, raw norm and normalized norm bound. This follows
from convexity of the residual norm and homogeneity of the candidate norm.
The [comparison receipt](finite/comparison.json) records the minimum
margins. The new proof uses its unscaled vectors throughout. No claim
is made about the exact entries of the unavailable earlier vectors.

The [exterior comparison](exterior/comparison.json) separately prices
all 8,569 old rectangles. Only their locations and parity sectors enter
the new line solver. Every individual price fits the corresponding
published limit even with the additional omitted-shift allowance.
[Independent point tests](exterior/controls.json) cover 194 real and
imaginary columns including both axes and the far region. The proof of
the entire region comes from the rectangle inequalities and analytic tails.

### Consequence for the joint correction

The [transport estimate](join/README.md) gives
\(\|J^{-1}\|=1/\mu_A\) on the stated interval of weights. Using the
new inverse bounds and the independently computed gaps, the Lipschitz
constant on the original joint ball of radius \(2^{-277}\) is below
0.000656. With the separate total polynomial residual bound the solution
correction is strictly below \(2^{-285}\). With the four component
residual bounds the stronger conclusion is

\[
 |\mu-\mu_B|+\|\omega-\omega_B\|_{65/64,5/4}<2^{-286}.
\]

These are conditional implications. The [residual comparison](join/residual_comparison.json)
checks the hypotheses against the separately issued residual certificate.
The residual polynomial was not regenerated here. Neither residual input is
needed for the two inverse norm theorems. The geometric identities and the
later stages remain separate proof obligations.

## Reproduction

The reference run used a little-endian arm64 macOS host, Python 3.12.16,
NumPy 2.5.5, SciPy 1.18.1 with Accelerate and Apple Clang 21. C++20 with
signed 128-bit arithmetic and UBSan is required for the native checks.
Allow 40 GiB of free scratch space and preferably 64 GiB or more of RAM.
The two job counts can be reduced on a smaller host. The reference
separate run used 18 native threads and 20 concurrent rational workers
and took about eight minutes.

From the repository root, supply a new workspace path.

~~~sh
p=.venv/bin/python
b=review/rt-reconstruction
w=tmp/rt-stage1-new
"$p" -B "$b/rebuild.py" --work "$w" --jobs 18 --oracle-jobs 20
"$p" -B -S "$b/verify.py" --results "$w/results"
~~~

The core run ends with `PASS_FRESH_STAGE1_OPERATORS`. To omit the
refined table and all residual-dependent conclusions, pass
`--operators-only` to the rebuild. A clean staging directory can
contain just the files below, preserving the repository-relative paths.
The comparison and saved-evidence tools run outside that staging directory.

~~~text
output/verification/inputs/rt/RefA.dat
output/verification/inputs/rt/RefAplusB.dat.xz   (for the gaps)
review/rt-reconstruction/rebuild.py
review/rt-reconstruction/finite/{construct.py,proposal.py,lines.cpp,certify.cpp,rows.cpp}
review/rt-reconstruction/oracle/{direct.py,full.py,controls.py,products.py}
review/rt-reconstruction/exterior/{build.py,enclose.cpp}
review/rt-reconstruction/join/{check.py,controls.py,gaps.py,high.py,transport.py}
~~~

The following optional commands first check the recorded evidence, then
match a complete fresh run and repeat comparisons to the earlier targets.

~~~sh
"$p" -B -S "$b/verify.py" --match
"$p" -B -S "$b/verify.py" --results "$w/results" --match
"$p" -B "$b/audit.py" --results "$w/results" --workers 6
~~~

A different LAPACK implementation can change the integer candidates.
A byte mismatch then warrants inspection and does not by itself imply
an enclosure failure. The exact postconditions on the actual vectors
are decisive. The saved-evidence checker recomputes the joins and
validates column and radius ledgers. Only the full rebuild reconstructs
the matrices and products. Large temporary vectors are represented in
the small receipts by their SHA-256 digests and the programs to regenerate
them.

## Trust and limitations

The finite proof assumes correct integer arithmetic, C++ compilation and
runtime behavior, the Python rational and integer operations, file
integrity, and the stated interpretation of the equations and table.
The two complete calculations share mathematics and input data. The
repetition occurred on one machine. The proof uses no accuracy bound
on LAPACK or floating-point inversion. This audit neither formally
verifies the toolchain nor changes the conditional status of the whole
four-stage theorem.
