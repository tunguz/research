# Early exterior certificate for the positive family

The [new exterior proof](exterior_proof.md) moves the launch to four
returns before departure. It uses the stronger marginal radius floor and
the new family edge bounds to improve the final mass estimate. The
ten-return comparison below documents the original report.

The [checker](exterior.py) implements the
[harmonic exterior proof](../../../plan/centre_cone/mass_harmonic_exterior.md).
It accepts a **marginal radius** of just \(c_A R_n=.00043R_n\) on the
selected incoming generator. This permits the [coarse terminal check](terminal.py).
The [saved run](exterior.json) gives
\[
 .000215R_n\le M_f\le .014\cdot16384\,e^{10T}R_n,\qquad
 R_n=R_0 e^{-nT}.
\]
The upper constant exceeds six billion. The estimate is designed for
the exponent alone.

## Scope and replay

Run from the repository root. The second command also reconstructs the
RT clock and checks the taper using the pinned local RT reference file
\(\texttt{tmp/track2-cert/RefAplusB.dat}\). It produced the saved run.

~~~sh
.venv/bin/python output/verification/reduced/exterior.py
.venv/bin/python output/verification/reduced/exterior.py --rebuild-rt --write
.venv/bin/python -m pytest -q tests/test_reduced_exterior.py
~~~

Both paths authenticate the inputs listed in the JSON. They replay
the exact [Bernstein contact polynomials](../../../plan/centre_cone/bondi_stage4_exterior_bernstein.md)
and the [continuous periodic trial bounds](../../../plan/centre_cone/bondi_stage4_periodic_residual.md)
including all six residuals, signs and edge matching. The same directed
binary64 kernel and compiler assumptions apply. New inequalities use Arb
at 192 bits and integer arithmetic. Printed enclosures are for inspection.
The optional \(\texttt{--radius-floor .0045}\) requires a correspondingly
stronger trapping premise. The checker never infers trapping from the
exterior estimates.

The conclusion is conditional on the RT enclosure, signed core bounds,
[entry argument](../../../plan/centre_cone/mass_exponent_reduction.md#3-a-single-positive-return-estimate-for-entry),
and transfer of the selected strict crossing to the physical family.
In particular the swept gain in the shape-weight log, background bounds
in the \(C^2\) certificate and direction bounds in the precise log are
inputs. Their underlying numerical transports are not rerun here.
The default check also assumes the authenticated clock reconstruction
and [fixed taper estimates](../audit/energy/echoes.md#fixed-taper-and-the-entire-prehistory).
The [continuum comparisons, regular continuation and fixed-member limit](exterior_transfer.md)
are mathematical arguments. They have no formal proof checker.

## Comparison to the harmonic

Set \(i=n-10,\ C=16384,\ R=C R_i,\ V=\sqrt{R_0/R}\).
For the finite signed comparisons after entry the largest launch label
needed is \(.0003322/100^{10}\). The checked gain 38 applied to four
times that label gives the two-field error bound
\(5.04944\cdot10^{-22}\). The conversion to a common physical radius
and clock in §1 of the harmonic proof gives errors below \(10^{-15}\).
Before entry use the qualitative small-data estimate there, choosing
entry sufficiently early. The checker widens the RT clock polynomials
by the Taylor and rounding errors and this physical tolerance, and checks
every intersected Bernstein strip. This avoids any negative branch input.

The initial taper gives \(|Q_x|<2\), so the difference quotient \(J\)
in §2 starts below 2 and remains below 12 by the checked damping.
Thus \(s_*=0\). The inner estimate through \(x=.05\) is below 33.
For the rest of \(0\le x\le8\) use the barrier \(40+16000x^2\).
Each of 1024 closed intervals tests the lower left-end value of
\[
 32000x\big(\max(e^{.49x},e^{.75x}/1.23)-1\big)
\]
against the upper right-end value of the increasing source in (2)
with the radial majorants of the harmonic proof. The second lapse
bound follows by integrating \(g/g(0)\le e^{x/4}\) in the radial
average, using \(1.51/1.25<1.23\). The resulting \(Q\) error at 8 is
at most \(3.07212\cdot10^{-5}\).

For \(n\ge96\), \(V\ge10^{30}\). The strip travel time plus the
excess travel time beyond 8 is bounded by
\[
 \frac{1}{.49}\log\frac{e^{.49\cdot8}-1}{e^{.49\cdot10^{-12}}-1}
 +\frac{1.23e^{-6}}{.75(1-1.23e^{-6})}<66<\log V .
\]
Since \(iT-\log(CV)=\log V\), the comparison reaches all launch labels
\(1\le v\le V\). This index bound is for the exterior only. Entry into
the signed estimates may require larger \(n\). Summing the exact integer
coefficients at 8 gives the harmonic in §3 and an absolute coefficient
sum \(679109426687/2^{64}\) off it. The outward transport and phase
shift give the launch error below \(.000040\), with \(Y_1(0)<.00012\).

## A longer interval for the coarse radius floor

Use the [near comparison](../../../plan/centre_cone/bondi_stage4_exterior_decay.md#radial-estimates)
with the coefficients of §4 of the harmonic proof. For the
[far comparison](../../../plan/centre_cone/four_stage_cylinder.md#optional-replacement-for-the-far-collar)
the checker includes both radial ranges, the two source regimes and the
clock comparison. On \(v>V\) one has \(1+s>V/4\). Put
\(a=.9999,\ K=.0346,\ B=.0043,\ N=.12265,\ X=(1+1.5s)^{.6}\).
The far bound on \(\varpi\) is
\[
 (1+K)2.62(1+s)^{-a}+(B+KN)X^{-3}.
\]
For \(I=\|\sqrt X\,\varpi\|_2\) count the inverse cube term once
globally. For the unweighted far norm absorb it into the first term
by increasing its coefficient by \(B+KN\). For \(j=1,0\) respectively,
multiply the resulting coefficient by
\[
 \sqrt{\frac{1.5^{.6j}}{2a-1-.6j}}
 (10^{30}/4)^{-(2a-1-.6j)/2}.
\]
This explicitly bounds both remainders, uniformly in the terminal time.

Use \(L=e^{22T}\), extending the early interval in §4 by two periods.
In both integrals there replace \(20T\) by \(22T\), giving
\(\int_{v\le L}|\varpi|\,ds<.0713\). The two near contributions
to the later unweighted norm now use \(L^{-1/2}\) and \(L^{-1.3}\).
The [virial bound](../../../plan/centre_cone/bondi_stage4_cylinder_virial.md#a-wedge-ending-at-a-cylinder)
with \(\alpha=c_A e^{-10T}/C\) bounds the later pairing by .00102.
Reevaluating the [projection coefficients](../../../plan/centre_cone/bondi_stage4_advanced_projection.md#quantitative-conclusion)
at \(K=.0346,\ M=.13025\) gives \(D_*<.00172\) after completing the
square. As in §5 of the harmonic proof, on every finite escaping interval
\[
 Y_1\le(\sqrt{.00172}+.0713)^2+.00102<.0138<.014 .
\]
This excludes first contact. The
[fixed-member limit](../../../plan/centre_cone/mass_early_exterior.md#5-pair-the-two-parts-of-the-incoming-flux-differently)
then gives the mass upper bound. The lower bound is half the same
generator's marginal radius floor.
