# Computational supplement for the two-state reversal exclusion

The checks below cover the finite polynomial, pressure and determinant calculations at three. The all-orders argument, including the passage from a series identity to these finite tests, is in the paper. All data needed by the programs are here. The programs make no network requests.

The [validation record](VALIDATION.md) lists which calculations were rerun while preparing the draft.

## Running the checks

Use a 64-bit Linux or macOS system with a C++17 compiler (GCC or Clang), Python 3.12 and the standard Python lzma module. The pinned packages are the versions used for verification. The two longer modes also require Singular on the command line. Version 4.4.1 was used. Keep Python assertions enabled.

From this directory, create an environment and run the default checks.

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python -B verify.py fast
```

Choose a mode according to the checks to be repeated.

| Command | Checks |
|---|---|
| `python -B verify.py fast` | Regenerate pressure through 12 and walks through 16. Use the supplied data above those orders. Verify the degree-30 pressure residue, all seven cofactor identities, the secondary ideals, the exceptional table, both shared charts, the local computations and the rational identity. |
| `python -B verify.py certificates` | Add all five Singular charts of the zero locus and the 35 direct matrix comparisons. Continue to use the supplied higher rows. |
| `python -B verify.py full --jobs 2` | Add independent open-box enumeration through order 28 and regeneration of all integer walk polynomials through order 34. Compare both to the supplied data, then repeat the certificate checks. |

The default mode is `fast`. Each mode stops at the first failed check. A successful run prints its mode and a confirmation. Set `CXX` to change the compiler, or give `--singular /path/to/Singular` to select a Singular executable. The driver compiles in a temporary directory and runs each stage in sequence. The `--jobs` option controls only the open-box transfer.

**Memory.** The largest order-28 box has a calculated array size of 27.816 GiB including offsets. Use `python -B boxes/check.py --order 28 --memory-only` to check the size without running the transfer. All threads share the arrays. Walk generation runs separately and takes roughly 32 GB. Allow additional space for the runtime and operating system. The other modes avoid both large generations. The largest Singular calculation, the chart at `r=1`, may run silently for several minutes.

## Pressure and walk data

[The box calculation](boxes/README.md) documents the independent enumeration, integer range bound and smaller standalone runs. The only source of exact pressure coefficients is [the table through order 28](boxes/pressure.tsv). In `scripts/pressure.py`, index `j` of `PRESSURE` corresponds to order `2j`, and `target()` returns the integers `z_n = n f_n / 12` at orders 4 through 28.

`scripts/pressure30.cpp` computes the extra residue by edge deletion on the cyclic quotient cubes and two open rectangular boxes. It checks a small case, then checks that the coefficients of `X H'/H` at orders 2, 4, 6, 8 and 10 are 2, 26, 374, 6282 and 111402. The driver compares the final residue with the one used in the homogeneous equations. No value for either `z_32` or `z_34` is stored or substituted. The secondary vanishing case uses zero right sides by valuation. The shared chart uses walk rows through 34 and computes the three numerical sextics through 28.

The text archive `certificates/walks.txt.xz` stores the integral rooted traces `T_n` at even orders 2 through 34. Each header has the order and term count. Each term has eight exponents in order `a b r d e g h i`, followed by its signed integer coefficient. The first row is empty. The reader checks homogeneity and the digest on the uncompressed bytes. The full run recomputes the polynomials by `scripts/onsager_reversal.py` and compares them coefficientwise.

## Seven weight-32 identities

`scripts/onsager_reversal_q_three.py` divides the order-18 row over the integers, checks the five cubes, and substitutes for `i`. The six unit cases are indexed by `-8, 2, 4, 5, 7, 8`. Their generator order is

```text
4 12 18 8 24 10 30 14 16 20 22 26 28
```

The pole case `0` omits 4 and the final variable `Z`. Each system has one target of weight 32, either `Z^16` or `(e^2 - h^2 + d r^2 + e r^2 + r^4)^8`. The direct multiplication in `scripts/products.cpp` checks the target independently of the generator writer and sums every product over the integers before reducing modulo three. The exponent of `r` is determined by the weight and the other exponents. A negative control changes one cofactor coefficient in a temporary copy and requires exactly 20 discrepancies. The optional direct comparisons reconstruct the generator evaluations and targets at five matrix triples per case by walks modulo nine.

All serialized systems and cofactors are ASCII with LF line endings. The first line gives a variable count followed by the weights, in order `h g e b a d r Z` for the unit cases. A generator has a header `weight count`, then one line `packed_exponents coefficient` per term. A negative weight denotes a target. Exponents occupy six bits each, starting with the first variable in the least significant bits. Coefficients are 1 or 2.

In `certificates/cof_<q>.txt.xz` the second line gives the target exponent and weight. The subsequent cofactor headers give the zero-based generator index, cofactor weight and term count. The two trailing records have weight 0 and −2 and must both be empty. They occupy unused slots for orders 32 and 34. The verifier consumes no generators at these orders. [SHA256SUMS](certificates/SHA256SUMS) lists digests for the uncompressed text archives and the exact temporary generator and target streams, including all three secondary systems.

## Integer certificate for the last residual identity

Run `python -B -m scripts.rational_product` from this directory to check this identity by integer multiplication alone. This check is included in every mode. The usual driver also solves the original rational system.

The first line of the decompressed archive `certificates/rational.txt.xz` contains the positive common denominator. Each of the 1,495 subsequent lines gives the walk length, five exponents in the order A, B, U, V, Y of the residual identity, and a signed integer coefficient with denominators cleared. Multiply that monomial by the indicated generator and sum the products. The result equals the common denominator times the sixth power of the fourth walk polynomial. Regenerating the generators uses walks only through 16.

## Other finite calculations

All paths below are in `scripts/`. The Python module names omit the common prefix `onsager_reversal_` unless given with a file extension.

| Calculation | Implementation and checks |
|---|---|
| Zero locus | `geometric_three` substitutes the four charts at `r=0` and checks the unit ideals. At `r=1` it computes the 131-element basis, checks the eleven displayed generators against the intersection of the line and point ideals, and checks all eleven 27th powers by three successive cube reductions. |
| Exceptional points | `three_norm` lifts the determinant and performs the logarithmic derivative and exponential recursions through 72. `exceptional.cpp` independently computes the table using matrix representatives and the torus over the field of 81 elements. |
| Tensor and shared eigenvalue | `tensor` checks the scalar identities symbolically and samples eight direct determinants. `shared` evaluates the integral trace polynomials on the shared triple's invariants, verifies the reduced bases at `1/u=0`, and checks the filtered coefficients in both unit charts, including all six integer values at weight twelve before reduction at the second chart. |
| Repeated eigenvalue | `jordan_three` extracts the secondary terms of excess zero. For the two unit residues the rows are 4, 12, 8, 10, 14, 16, 20 and 22. The zero case uses 12, 8, 24, 10, 30, 14, 16, 20, 22, 26, 28 and 32. `onsager_reversal_macaulay.cpp` checks the five targets by graded reduction. The column counts and ranks are 449/330, 574/420 and 99/71 for residues 1, 2 and 0. |
| Boundary identities | `mixed.py`, `three_split`, `straight.py`, `three_boundary` and `repeated_residual` check the branch identities, finite initial forms, ghost equations, four pole coefficients and residual unit ideals. |
| Third pole | `moments.py` checks the moment identities at 3, 9, 27 and 81 as finite examples. The paper supplies the argument for arbitrary powers. `three_residual` verifies the change of variables and the rational identity. It selects a square subsystem of size 1567 modulo 1009, solves over the rationals, clears a 4476-bit denominator and checks every one of the 1820 coordinates over the integers. |


For the independent exceptional-point check, each axis runs through the nonzero elements of the field of 81 elements. The code groups phase triples by permutations and inversion of each coordinate. It interpolates the literal degree-12 determinant and multiplies its series over all triples. In the monomial factorization, a nonconstant phase of order `m` at degree `d` has `m d >= 80`, since every phase exponent has absolute value at most `d`. Its product therefore makes no contribution through 72. The remaining product is the multiplicative constant term raised to `80^3`. As `80^3 = -1` modulo 81, Frobenius gives the desired series by taking its reciprocal through 72.
