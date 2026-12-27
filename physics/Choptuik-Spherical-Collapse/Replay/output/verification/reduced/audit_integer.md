# Independent integer reconstruction of every active nodal product

[Certificate](audit_integer.json) · [Product proof](audit_integer_math.md) ·
[Producer](audit_integer.py) · [Native source](audit_integer.cpp) ·
[Continuum check](audit_integer_certificate.py) · [Four-stage audit](audit_whole.md)

**16 December 2026.** All **673,155** individual upper bounds were
reconstructed from raw integers. Both signs passed the direct extension
to every phase. All **96,165** ordinary budget comparisons were strict,
as were the 24 separated scalar entries and 32,768 refined launch
allowances. The two signs have the same very small zero-amplitude
slacks, \(2^{-146}\) and \(13661536060610139679\,2^{-199}\).

| Largest certified fraction of allowance, rounded upward | Positive | Negative |
|---|---:|---:|
| Cut | 0.914643552 | 0.914643552 |
| Prefix | 0.697714286 | 0.697730579 |
| Clock or suffix | 0.697733822 | 0.697694047 |
| Separated scalar rate and jumps | 0.996093750 | 0.996093750 |
| Refined \(L\) slope | 0.999975873279833 | 0.999975872119348 |
| Refined \(M\) slope | 0.999593132567036 | 0.999593133300102 |

The [historical comparison](audit_integer_comparison.json) found exact
agreement on the 61,704 positive linear \(K\) inputs. Every other
individual positive bound was smaller than the previous alternative
witness, **370,224 strict improvements**. The six nonlinear columns
were also strictly smaller at all 6,856 maxima in each earlier run.
This certifies the earlier upper bounds by dominance. The new arithmetic
can give different intermediate polynomials and different error budgets.

At one part per billion, 3,716 positive ordinary entries decreased
relative to the primary run and 66 relative to the alternative run.
On the negative branch 1,718 ordinary entries decreased relative to
the published prices. None increased. The stored negative results
support comparisons at the continuous-charge level only.

## Scope

The object of the computation is the seven residual prices consumed by
the reduced four-stage proof on its two active families. The inputs are
integer proposals, their atlas and the allowances paid in the transport.
No product results from the original implementations are needed to compute
the prices or to check the allowances. The optional historical comparison
is a separate step.

| Branch | Active charts | Node occurrences | Individual upper bounds |
|---|---:|---:|---:|
| Positive cut | 129 | 1,161 | 8,127 |
| Positive prefixes | 720 | 6,480 | 45,360 |
| Positive clocks | 6,007 | 54,063 | 378,441 |
| Negative cut | 129 | 1,161 | 8,127 |
| Negative prefix | 120 | 1,080 | 7,560 |
| Negative suffixes | 3,580 | 32,220 | 225,540 |
| **Total** | **10,685** | **96,165** | **673,155** |

There are 95,020 distinct active file paths. The 896 repeated positive
occurrences come from shared prefix boundaries and split clock slabs.
The two signs agree at zero amplitude, sharing 129 cut packets and 120
prefix packets. The producer calculates every occurrence. The checker
requires identical packet digest, time scale, speed and prices on each
repetition. Superseded clock budgets and unused historical prefix tails
have the same status as in the [positive atlas](audit_transfer_caps.md).

## What changed

The [two previous computations](audit_positive.md) used FLINT polynomial
products. The new C++ implementation uses **GNU MP integers**. Its
polynomial multiplication, differentiation, signed packing, error
propagation and residual evaluation are implemented locally. The working
grid is \(2^{-152}\). Each product uses an exact integer convolution
on its retained terms, with a bound on every omitted term and rounding
error. See [the arithmetic proof](audit_integer_math.md) for the mass
invariant, coefficient separation, error recurrence and integer limits.

Each output line is a chart key and nine triples. A triple contains the
SHA-256 of a decompressed proposal, a denominator \(2^{153}b\) where
\(\beta=a/b\) in lowest terms, and seven nonnegative integer numerators
in the order \(K,W,N,G,D,L,M\). The final two prices are speed-scaled.
The positive and negative checkers authenticate proposal identities
against the original transport commitments. They check time and phase
assignments and use the nine full vectors before taking a maximum.
In particular the first three scalar rows of each cut use each
individual node separately.

The [positive extension](audit_transfer.md) and
[negative extension](audit_integer_negative.md) use Python integer
and rational arithmetic. Both rebuild the alias charges and face
jumps from the integer packets. The actual refined launches and
separated scalar charges are additional comparisons. Their consumer
allowances are fixed by the [positive](audit_transfer_data/scaled.bin.gz)
and [negative](audit_integer_data/negative.bin.gz) snapshots.
The original driver used FLINT when the numerical right-hand sides
were exported. The checkers decode the exact binary64 values,
verify their commitments and prove the left-hand sides independently.
They require no accuracy theorem about the choice of those allowances.

## Independent checks

* The [power-basis oracle](audit_integer_oracle.py) forms integrated
  residual polynomials exactly, differentiates the completed products
  where necessary and converts to shifted Chebyshev coefficients.
  It checks the seven masses on 12 signed examples with rational clocks.
* The [sparse tests](../../../tests/test_reduced_audit_integer_sparse.py)
  multiply Chebyshev modes directly. They include 35 boundary cases
  reaching time degree 16 and radial mode 192. The parser tests reject
  malformed and oversized inputs.
* A [second calculation in Python](audit_integer_challenge.py) uses
  Python integers without GNU MP. It takes node four of the final
  chart of each of 51 positive and 16 negative families, using the
  right child when the last chart is split. The terminal samples are
  fixed by the atlas before inspecting any native result. The grid is
  \(2^{-174}\). The independent product grouping uses
  \(S=((2yk)g)n^2\), \(H=lS\), \(c(ld)\) and
  \((cl^2)(n(S-3d))\). It expands the differentiated constraints as
  \(k^2(yv_y+2v)+2(kyk_y)v-k\,\mathrm{source}\). Its radial derivatives
  and [signed multiplication](audit_transfer_early.md) differ from the
  native algorithms. All [469 comparisons](audit_integer_challenge.json)
  passed with equality for \(K\) and strict improvements on the other
  402 prices.
* The [optional comparison](audit_integer_join.md) checks each new
  positive price against the previous individual witness and both sets
  of chart maxima. It also recomputes the entire linear column and the
  metric axis contribution directly from the raw packets. The reflected
  transfer performs these linear checks while reading its inputs.
  The earlier negative records retain rounded continuous charges.
  The optional comparison checks these separately, including agreement
  on every proposal history and both jump columns.

The run used Apple Clang 21.0.0 and standalone GMP 6.3.0. The loaded
library list for the generated module contained no FLINT. A second
build with address and undefined-behavior sanitizers returned the
same 147 integers on the 12 oracle inputs and nine physical packets.
Generation took about 11 minutes with 32 workers on the audit host.

## Reproduction

Run at the repository root with the raw gzip proposal trees in
`tmp/stage4-late`, `tmp/stage4-clock` and `tmp/stage4-negative`,
the raw budget files including `tmp/stage4-wide-cut/res.json`,
and the project's pinned profiles and transport files. The native
producer needs a C++20 compiler, GNU MP headers including `gmpxx.h`,
the GNU MP library, and `otool` on macOS or `ldd` on Linux. Where
needed, set `GMP_PREFIX` to the installation directory containing
`include` and `lib`. The Python proof runs with site packages disabled.

~~~sh
p=output/verification/reduced
py=.venv/bin/python
run=tmp/new-integer-products
out=tmp/new-integer-check
"$py" -B -S "$p/audit_integer.py" "$run" --workers 32 --compiler clang++
"$py" -B -S "$p/audit_integer_certificate.py" "$run" "$out" --workers 20
cmp "$out/certificate.json" "$p/audit_integer.json"
~~~

Use new directories. The worker count can be reduced. The first command
builds the native library and writes both nodal streams, source and
binary digests and a generation report. The second checks the bindings,
reopens the proposals and supplies all downstream prices. A run of the
second command on supplied streams alone leaves the product inequalities
as premises. The published certificate omits platform-specific compiler
output and binary hashes so its numerical results can be compared
across builds.

For the optional comparison, add `--compare tmp/transfer-audit/inputs`
to the second command. That directory needs the three fresh positive
streams listed in the [earlier replay](audit_transfer.md#reproduction).
The negative comparison uses the pinned negative cut report and core
ledger. To include the positive counts at reporting precision, also
add `--rounded tmp/transfer-audit/verified`, pointing to the earlier
`primary.ndjson` and `alternative.ndjson` files. The result is
`comparison.json`, archived
[here](audit_integer_comparison.json).

~~~sh
"$py" -B -S "$p/audit_integer_challenge.py" generate "$run/challenge.json" --workers 6
"$py" -B -S "$p/audit_integer_challenge.py" compare "$run/challenge.json" "$run"
NODAL_LIBRARY="$run/products.so" "$py" -B -m pytest -q -p no:cacheprovider \
  tests/test_reduced_audit_integer*.py tests/test_reduced_audit_transfer*.py
~~~

## Trust boundary

The full computation assumes correct integer arithmetic, compiler and
runtime execution, the stated polynomial-to-continuum identities and
the use of SHA-256 for data identity. GMP is also used internally by
many computer algebra systems. The Python-only checks are selective.
Neither a digest match nor a selected test substitutes for the full
enclosure run. The proof here concerns the polynomial sources, phase
bounds and restart prices. The comparison kernel, evolution and
physical-section estimates, global continuation and mass arguments
are separate obligations of the [complete proof](audit_whole.md).
