# Supplementary arithmetic checks

Run from the repository root with the review environment.

```sh
.venv/bin/python -B review/interval-independent/supplements/audit.py
```

The script passed **19,858 predicates** on the reviewed sources. It loads the
six arithmetic modules under `paper/{global_cauchy,stage4_mass,stage4_dispersion,stage4_transfer}`
and `review/chain-audit/{joins,cylinder,contour}.py`. It skips their main
programs and uses no certificate reports. These are primitive checks on
synthetic inputs. They leave the full residuals, comparison paths, caller
hypotheses and analytic arguments to their respective reviews.

* The reference uses Python integers and fractions, including the shared
  [integer exponential oracle](../oracle.py) at 512 or 3072 bits and an
  extra reduction by four. Exponentiating both endpoints checks logarithms
  by monotonicity. Raising upper powers to the denominator checks rational
  exponents including negative values. Square roots are checked by squaring.
* The period checks independently bracket pi using the arctangent addition
  formula with arguments 1/2 and 1/3. At all 3,072 cosine entries the test
  evaluates a degree-100 Taylor polynomial at a 192-bit dyadic. Angle error
  costs at most two dyadic units by the Lipschitz bound. The degree-101
  polynomial is identical and the degree-102 remainder costs less than one
  unit. The full enclosure fits the claimed 84 decimal grid units. A signed
  maximal-frequency example checks real and imaginary coefficients, mass
  and cancellation up to five factors against a two-index convolution.
  The inputs respect the factor of 16 reserved for exact derivative and
  Fourier divisions in `check_periodic.parameters`.
* The test evaluates every degree-eight Bernstein cardinal on all 192 cells
  of the two meshes against the defining Lagrange product at nine distinct
  points. This suffices for polynomial identity. For the five-node shape
  interpolation all 28 omitted powers are reduced modulo
  \(t^5-5h^2t^3+4h^4t\) with \(h=2^{-27}\). Further checks cover ceilings,
  second differentials and normal binary64 conversions including signed ties.

**Nonnegative formatting contract.** In the sources reviewed,
`check_mass.printed`, `check_cuts.outward` and `contour.decimal` combine
floor division and a positive remainder. For example, each formats
\(-1/4\) as \(-1.75\) at its respective precision. Using these helpers
as signed upper bounds would be unsound. Current uses cover nonnegative
prices, times, errors, positive radii, determinant floors and the positive
exponent. In particular the mass script recombines rounded positive costs,
and the dispersion script prints a radius lower bound checked strictly
positive. The tests verify these unsigned domains and separately exercise
both signs for the signed floor, ceiling and scientific-notation routines.
No production source was modified.
