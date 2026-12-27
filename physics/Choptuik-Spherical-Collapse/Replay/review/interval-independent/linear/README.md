# Arithmetic audit for the independent Stage 2 and Stage 3 programs

Run from the repository root with the numerical review environment.

```sh
.venv/bin/python -B review/interval-independent/linear/audit.py
```

The run with Python 3.12.16, NumPy 2.5.5 and python-flint 0.9.0 completed
**136,296 checks, including 33 expected refusals**. Counts are predicate
evaluations. A predicate may compare a whole array. The script prints a JSON
breakdown and raises on the first discrepancy. The seeded inputs are synthetic.
It imports the active arithmetic routines directly and reads no proof results,
candidate slabs or saved interval reports.

The reference side uses Python integers and fractions. A returned real ball
is read as an exact dyadic midpoint and an exact dyadic radius using
`man_exp()`. When testing an enclosure of a range the test requires containment
of **both endpoints**. Agreement of midpoints or nonempty intersection would
be too weak to detect historical sign errors. Ball construction and extraction
still depend on the python-flint interface. This is a differential audit of
selected arithmetic primitives. It does not verify FLINT itself, rerun the
full proof, or establish every caller's analytic hypotheses.

## Signed products and unsigned comparison

For a midpoint \(m\), radius \(r\ge0\), the image under \(s\) must contain
the closed interval between \(s(m-r)\) and \(s(m+r)\). In
[defects.Series](../../trial-independent/defects.py) the integer multiplier
uses \(|s|\) for the error. The same holds for every derivative error of
[spatial.Poly](../../spectral-independent/spatial.py).
[chart.Band](../../trial-independent/chart.py) applies the scalar to Arb
polynomial coefficients. The tests include negative scales down to −11,
zero, both signs of the center and intervals crossing zero. They check both
operand orders where supported. Products of two signed series are also tested
with time and spatial degrees beyond the retained cutoffs.

[transport.Pair](../../trial-independent/transport.py) instead carries two
**nonnegative upper bounds** for the proposal and its discrepancy. Its
left scalar multiplier requires a nonnegative scale. No general signed
interval interpretation is valid for this operation. The uses in the slab
formulas apply nonnegative factors. For products the discrepancy numerator
is \(v_1 e_2+e_1(v_2+e_2)\). For inversion at proposal floor \(a>e\)
the required error is \(e/[a(a-e)]\). The slab's reciprocal test precedes
the derivative call using that inverse. Integer ceilings require positive
denominators and object arrays of Python integers. Tests check these formulas,
the exponential via a rational Taylor remainder, and the cell maxima for
meshes 32, 1024 and 8192. The characteristic check tests indexing given
the displacement bounds used by the proof.

Likewise [propagate.step](../../retention-independent/propagate.py) requires
nonnegative entries. After the last componentwise rounded Taylor term
\(w_p\), the program requires \(Aw_p/(p+1)\le w_p/2\) in physical units.
Positivity and the increasing denominators then bound the entire remaining
tail by \(w_p\). Independent tests use unrounded powers through order 32
and the scalar infinity-norm geometric tail for 32 dense five-row inputs.
Negative entries and a matrix failing the tail inequality are rejected.

## Exact comparisons

* **Signed convolution.** Both backends are tested against schoolbook sums.
  For cap \(C=\|a\|_1\|b\|_1\), the decimal backend uses the next strictly
  larger power \(h\) of ten. The block radix is \(10h\), so each shifted
  product coefficient lies in \([h-C,h+C]\subset(0,10h)\). The decimal
  context traps loss of digits. The bivariate reference uses
  \(2T_jT_k=T_{j+k}+T_{|j-k|}\), with ordinary coefficients for the
  positive Laurent frequencies. It charges the full coefficient discrepancy
  including discarded terms and a nonzero input error.
* **Grid and temporal integers.** All 279,825 entries of the 1024-cell
  [boxes.table](../../trial-independent/boxes.py) are compared with powers
  of \(a+i\sqrt{n^2-a^2}\) divided by \(n^j\), where \(a=2i_{\rm node}-n\).
  The exact signed dot products include vectors just below the guard.
  Since every table entry is bounded by \(2^{23}\), the row mass guard
  bounds every partial sum by \(2^{62}\). The tests also check 8,248
  binary64 words across all permitted exponent fields, quintic cardinal
  identities, exact signed floors, periodic differences and squared
  Frobenius bounds. Rejected cases include nonfinite samples, inadmissible
  magnitudes, fractional fixed units in exact mode and unsafe stencil sizes.
* **Polynomials and moments.** The test expands shifted Chebyshev series
  as monomials about \(x=1\). Averaging divides degree \(j\) by
  \(h+1+j\). Derivatives, primitives, products, reciprocals and exponentials
  are checked at rational points. Separate truncation tests check full
  coefficient residuals, including the Nyquist product for degree 1024.
  Every one of the 65,536 projection entries from `spatial.moments` is
  checked against an independent formula. Factoring the Legendre generating
  function at \(x=\cos\theta\) gives weights
  \(4^{-j}\binom{2h}h\binom{2j-2h}{j-h}\) for frequencies \(2h-j\).
  For a product with \(T_k\), sum these weights against
  \(I_{|k+2h-j|}\), where \(I_s=0\) for odd \(s\) and
  \(I_s=1/(1-s^2)\) otherwise. This is the exact half-integral on
  \([-1,1]\). After scaling by \(2^{120}\sqrt{2j+1}\), sign-aware integer
  squaring checks the strict two-unit tolerance without a numerical square root.
* **Constants and axial moments.** The tests use the independent identities
  \(\pi/4=\arctan(1/2)+\arctan(1/3)\) and
  \(\log 2=2[\operatorname{atanh}(1/5)+\operatorname{atanh}(1/7)]\)
  with rational remainders. They test the fixed-point complex exponential
  and all 1,350 [axis.moment_table](../../retention-independent/axis.py)
  entries. Expand \(T_j(z)=\sum c_k z^k\), subtract its value 1 at
  \(z=1\), then integrate the polynomial quotient directly. The answer
  is \(\log 2-\sum_k c_k\sum_{l=1}^k(-1)^{l-1}/l\).
* **Other interfaces.** The script checks directed decimal and nanounit
  conversions, the signed 18-byte midpoint and unsigned 8-byte radius of
  [evolution](../../spectral-independent/evolution.py), and encoding overflow.
  It compares scalar polynomial evolution at both ends against a rationally
  enclosed exponential of the exact integral. Other checks include the degree
  80 Hardy remainder, strip moment maxima, signed power-series division,
  known Schur counts and ambiguous steps, partial primitives, signed radial
  means, physical means at identity radial scaling and suffix bounds.
  For the radial recurrences an interior normalized mean is between the
  previous value and the endpoint mixture with a cell value. This applies
  to signed values by bounding the two extremal mixtures separately.

## Boundary case found in the temporal helpers

The reviewed [temporal.py](../../spectral-independent/temporal.py) uses
`int(np.abs(x).max())`. With an unconstrained signed 64-bit array the absolute
value of the minimum integer wraps to itself. The following isolated example
produced a peak near \(2^{-42}\) although the true peak is \(2^{21}\).
The difference also wrapped. This intentionally out-of-domain example is
separate from the passing tests.

```sh
PYTHONPATH=review/spectral-independent .venv/bin/python -B - <<'PY'
import numpy as np
import temporal
x = np.array([[-2**63], [1]], dtype=np.int64)
print(temporal.peak(x), temporal.difference(x, 1))
PY
```

**Reachability.** Both knot arrays in `generate` and `run` go through
`fixed`. The binary exponent field must be below 1031, giving
\(|v|<256\) and fixed magnitudes strictly below \(2^{50}\). Differences of
orders 2 and 6 have magnitude below \(2^{56}\) at every intermediate
step. The guard for each quintic dot product tests the maximum entry
times the exact sum of the absolute integer stencil weights before the dot
product. Its strict bound excludes the minimum integer, and division by
3840 only shrinks the range. Thus the helper example does not occur on
these paths. For future direct use with unrestricted int64 arrays, reject
the minimum integer before taking a NumPy absolute value, or enforce the
same input contract explicitly. This audit leaves the reviewed source unchanged.
