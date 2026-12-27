# Independent enclosure of the Stage 2 signed trial residual

**17 December 2026 · PASS_GIVEN_RT** · [Certificate](certificate.json) · [Fresh verifier](verify.py) · [Second calculation](crosscheck/certificate.json)

For the specified rising Reiterer–Trubowitz (RT) echo, the calculation gives
\[
 \boxed{\ \|(A-m)D\|_H < 6.104\times10^{-16}<6.206\times10^{-16}\ } .
\]
The difference between the required upper bound and the computed upper
bound exceeds \(1.0287\times10^{-17}\). This is an enclosure over the whole
radial interval, including the anchor. The certificate uses the more
conservative of the two \(V\) gains in [the chart calculation](chart.md).

## Exact claim and scope

The target is the trial premise of the [growing-line argument](https://github.com/tunguz/Choptuik/blob/4c82e370b0a9ddbd33b2043fd07682d4af448a08/paper/four_stage_audit/local.tex#L229)
at the physical half-return. Let \(A\) be the signed derivative at fixed
physical log radius, pulled to the optical coordinate by
\(\mathcal J W=J^2 W(Y)\), \(J=-Y_x\). Reflection in the scalar after
one half-return gives the minus sign in \(A\). The trial is
\(D=\mathcal J(2n_1+Y n_1')\) with the degree-192 dyadic polynomial
specified in [the mode data](../../plan/centre_cone/results/bondi_stage4_refined_mode.json).
Take the exact decimal rational \(m=100.15346556405219474910905\) and
\(\|f\|_H^2=|f(0)|^2+\int_0^1 |f_x|^2 dx\), with \(x=0\) on the cone.
The mode file's approximate multiplier is unused.

Assume the Stage 1 regular RT solution, the joint weighted
\(2^{-277}\) correction about the given table, the gauge and parities,
and the RT geometric identities, including optical label scaling and
the signed echo. The [phase proof](phase.md) specifies the weights.
The [transport proof](transport.md) derives the first variation for
smooth trial data and explains the clock change. Under these hypotheses
the estimate is a rigorous computer-assisted upper bound, subject to the
arithmetic assumptions below. No true eigenvector, contour bound, local
retention graph or global outcome is required. The result alone supplies
neither an eigenvalue enclosure nor a spectral count.

## What was independently implemented

The review uses the mathematical definitions and identities of the
published argument. It shares the prescribed physical trial and reads
the 645 raw polynomial candidates as untrusted witnesses. It does not
reproduce the *search* for those candidates. Their accuracy follows from
the new residual, launch, seam and propagation checks. A fresh build copies
only the five new calculation modules, the compressed RT dyadics, the mode
definition and these candidates into an empty tree. It executes no original
project checker and uses no prior residual, phase, field, Jacobian, tangent
trajectory, terminal error row or previous agent's numerical outputs.

| Calculation | Independent evidence |
|---|---|
| Phase and duration | [Integer and rational enclosure](phase.md) from the original RT coefficients, with uniqueness of the selected turn and a positive clock. |
| Evolution defects | [Decimal integer convolution](defects.md) with explicit truncation charges. Closed time and space slabs, the base, the tangent, differentiated constraints and every jump are checked. |
| Transport | [Positive radial integral bounds](transport.md) on 1,024 cells over each of 129 slabs. All 264,192 value inequalities are strict. The radial derivative estimates are propagated separately. This step avoids the signed Jacobian matrices and native floating-point transport kernels. |
| Launch and section | [Optical calculation](chart.md) at 384 bits with analytic interpolation tails, independent derivative enclosures and the physical event correction. |
| Final comparison | [Exact rational sum](verify.py) of the nominal residual and all four costs, with data identity, time, units and initial allowances checked at the joins. |

In particular the input wave at launch is checked against the **actual
first polynomial face**. It would be unsound to use an error bound for a
different RT approximant without adding its discrepancy from this face.
The endpoint is inside slab 128. The transport output bounds that entire
slab, so there is no interpolation assumption on a saved terminal error.

### Error accounting

The nominal upper bound is \(6.092284682267245\,10^{-16}\).
In the following table \(V=\delta L,\ U=\delta M\). The errors are in
physical amplitude units. All three numeric columns are independently
rounded upward from the certificate. The products used the full precision
bounds.

| Component | Sup error | Gain into \(H\) | Added cost |
|---|---:|---:|---:|
| \(V\) | \(3.907\,10^{-22}\) | 703.565 | \(2.749\,10^{-19}\) |
| \(U\) | \(2.788\,10^{-21}\) | 15.599 | \(4.348\,10^{-20}\) |
| \(V_\eta\) | \(6.564\,10^{-21}\) | 14.146 | \(9.286\,10^{-20}\) |
| \(U_\eta\) | \(9.981\,10^{-20}\) | 6.741 | \(6.728\,10^{-19}\) |

The total added cost is below \(1.084\,10^{-18}\). The exact fraction
in the certificate is below \(6.103124007716813\,10^{-16}\).
The independent 512-cell run with 448-bit chart precision and FLINT
polynomial products gives \(<6.113\,10^{-16}\). Both full polynomial
calculations produced identical [defect tables](defects.json).
The second run's [chart](crosscheck/chart.json) and
[transport](crosscheck/transport.json) are separate. Its phase and
defect tables are identical to the main run's and are stored only once.

### Adjacent normalization checks

The [separate calculation](normalization.py) gives
\[
 \|D\|_H<1+2.837\,10^{-20},\qquad |\ell D-1|<7.978\,10^{-30}.
\]
See [normalization.json](normalization.json). The additional
[81 integers](anchor.json) are the defining data of the anchor, extracted
as a literal from [the tagged definition](https://github.com/tunguz/Choptuik/blob/4c82e370b0a9ddbd33b2043fd07682d4af448a08/plan/centre_cone/bondi_stage4_tangent.py#L46)
without importing it. This tuple is unnecessary for the residual itself.
For integers \(d_j\) and \(s=\sqrt{\sum_j d_j^2}\), the implementing
functional is
\[
 \ell f=(d_0/s) f(0)+\int_0^1 f'(x)
      \sum_{j=0}^{79}(d_{j+1}/s)\sqrt{2j+1}\,P_j(2x-1)\,dx .
\]
Build each Legendre polynomial in the Chebyshev basis by the rational
three-term recurrence, using \(2tT_i(t)=T_{i+1}(t)+T_{|i-1|}(t)\).
The ball-polynomial integral then includes the full derivative error.
The two estimates suffice for the respective \(10^{-18}\) allowances.

## Reproduction

Run from the repository root or from the root of the standalone bundle.
The recorded system used CPython 3.12.16, NumPy 2.5.5, python-flint 0.9.0
and macOS arm64. The commands below assume a virtual environment at
.venv with these dependencies and pytest. Each output directory must be new.

~~~bash
p=review/trial-independent
py=.venv/bin/python
"$py" -B "$p/verify.py" --out tmp/trial-fresh --workers 10
"$py" -B "$p/normalization.py"
"$py" -B -m pytest -q -p no:cacheprovider "$p"
~~~

If only the Git inputs and this review directory are present, supply
the [private release](https://github.com/tunguz/Choptuik/releases/tag/four-stage-verification-2026-12-16)
asset directly. Only the 645 explicitly named candidates are extracted.
The archive hash is checked. This command needs no populated project
scratch directories. The focused tests that access individual raw
packets require those files at tmp/stage4-shape/lin.

~~~bash
.venv/bin/python -B review/trial-independent/verify.py \
  --archive /path/to/upstream.zip --out tmp/trial-archive --workers 10
~~~

For the alternate calculation add the following flags to either build
with a different output path.

~~~bash
.venv/bin/python -B review/trial-independent/verify.py \
  --out tmp/trial-alternate --workers 6 --backend flint --bits 448 --grid 512
~~~

Recompute before comparing any saved JSON. The final summation function
alone accepts numbers as inputs. The evidence for their validity is the
full run. Equality of the certificate files is expected on the recorded
configuration. On a different platform check the actual strict inequalities
and trace any changed values. The primary result includes source hashes,
ordered candidate list digest, component digests and the exact rational
upper bound. It is unsigned.

## Tests and remaining trust

The 31 focused tests include exact polynomial jets on four slabs, radial
moment and characteristic-foot tests, a fresh first-slab inclusion,
higher-precision optical checks, anchor normalization, altered signs,
broken seams, missing data, insufficient launch budgets and loss of strict
slack. Reversing any of the four response signs makes the anchor error
alone exceed one. The test count is a diagnostic. Uniformity comes from
the proof over all continuous cells, slabs and the analytical remainders.

The default phase and polynomial defect processes run with site packages
disabled. Transport uses NumPy integer operations, with checked signed
64-bit dot products and arbitrary-precision Python integers for the error
recurrences. The optical chart and normalization still rely on Arb through
python-flint for rigorous ball arithmetic. The optional second polynomial
backend shares the residual equations with the decimal backend. Formal verification of the runtime and the underlying mathematical
lemmas remains outside this calculation. The original release and its conditional
four-stage verdict are unchanged.
