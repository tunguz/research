# Independent terminal comparison

[Python assembly](null_kernel.py) and a [new native solver](null_kernel.cpp)
reconstruct the fixed-radius launch, regular core and double-null evolution
on all 863 closed leaves of [the terminal partition](terminal.json).
They read only \(j,d\) from the partition rows. All signs, crossing times
and radii are computed afresh. The inputs are the [last signed
faces](last_faces.json.gz), their per-tile error envelopes and the group
clocks. The result assumes these transport estimates and the
[continuation argument](signed_transfer.md#fixed-radius-regular-core-and-annulus).

Two full passes use the same equations and different interval arithmetic.
Both [upward](null_kernel.json) and [nearest](null_kernel_nearest.json)
prove the following conservative bounds.

| Quantity | Both runs |
|---|---:|
| Groups, leaves | 47, 863 |
| Time steps | 377198 |
| Strict local slope inclusions, including outer points | 966991214 |
| Additional attempts | 3194584 |
| Minimum restart ratio \(R_b/R_n\) | \(>.0110817\) |
| Core derivative bound \(\alpha\) | \(<.110\) |
| Core tube slack at both ends | \(>.00042\) |
| Minimum \(S\) on the annular tubes | \(>.002069\) |
| Maximum \(|q|\) | \(<7.153\) |
| Minimum \(\mathcal H\) | \(>.04608\) |
| Largest upper endpoint of \(J\) at stopping | \(<-3.82\,10^{-6}\) |
| Latest stop in the core clock | \(647/12000\) |

The previous negative endpoint in [terminal](terminal.md) is not a
constraint on these runs. Each leaf needs a strict crossing by \(Z=.057\).
The two files store the finite binary64 endpoints in round-trip form.
The summary uses exact fractions of those endpoints. Reading the ledgers
checks inequalities and coverage only. Reproducing the intermediate
inclusions requires running the solver.

## What the new calculation encloses

1. On each patch the interpolation nodes are \(w=i/8\). A leaf occupies
   \([k/D,(k+1)/D]\) on the patch. Invert the rational Vandermonde matrix at
   \(u_i=Di/4-2k-1\) and divide the nodal integer data by \(2^{104}\).
   This gives the exact power coefficients in \(u=2Dw-2k-1\). The grid
   alignment checks put both ends in the same closed patch and tile.
   For every phase coefficient solve \(((1+x)K)'=L\) in the Chebyshev
   variable \(x=2y-1\), checking the differentiated identity exactly.
   Thus \(K=A_0L\) and \(E=K(1)\). The two affine clock endpoints use
   the full group coordinate. A downward conversion checked against Arb
   gives \(R_b/R_n\ge E_- e^{-\tau_+}>.01\).
2. Evaluate the first two phase coefficients on each label cell with
   a midpoint and its first derivative, bounding the Taylor remainder
   with the second derivative coefficient norm. Charge every higher
   coefficient by its absolute norm, and \(i\) times that norm in the
   phase derivative. The derivative is already in the scaled variable
   \(-1\le u\le1\). On a uniform grid the endpoint moment \(A_1 f\)
   at the right of cell \(i\) has weights \((2j+1)/(2(i+1)^2)\)
   on cells \(0\le j\le i\). For piecewise constant bounds, each
   moment lies between its endpoint values because the variable part
   on a cell is a constant times \(y^{-2}\). The same argument with
   \(y^{-1}\) applies to \(A_0\).
3. With \(X=yK/E,\ V=M/L,\ W=EV/L,\ n=EA_1(KV)/K^2\), the phase
   derivative at fixed \(X\) is
   \[
   (W-n)E_u/E-WK_u/K+E A_1(K_uV+KV_u)/K^2 .
   \]
   For the second segment in \((\log L,M)\), put \(U=\int_0^y V\),
   \(A=X^2(W-n)-XW+U,\ B=U+XW\). The
   [integrated identity](../../../plan/centre_cone/bondi_stage4_phase_null.md)
   combines the signed coefficient \(A(y)-B(s)\) before taking absolute
   values. Sum the nonnegative kernel over all earlier blocks including
   the diagonal. The remaining prefix and suffix estimates include the
   whole current cell. The code proves the first label cell lies below
   every external bin before dividing by \((yK)^2\).
   Pull back the midpoint, phase and segment estimates separately.
   Each map is increasing since \(X_y=L/E>0\). Previous lower and later
   upper bounds therefore tighten the label images. Include all closed
   intersections and intersect the resulting estimate with the direct
   enclosure for \(n\).
4. Use \(a=.1,\ H=a-z\). The corner lapse is evaluated backwards as
   \[
   q_c=\log4-\log\left(\frac1a\int_0^a
           \exp\left[-\int_v^a 2s n(s)^2\,ds\right]\,dv\right).
   \]
   The initial scalar wave on the regular core is \(W(ay)\).
   [The signed core equations](signed_transfer.md#fixed-radius-regular-core-and-annulus)
   yield a strict tube on \(0\le z\le Z\) and \(0\le b_y\le\alpha<1\).
   Use the characteristic origin bounds
   \((1-y)H/a\le1-y_0\le(1-y)(H/a)^{1-\alpha}\) on 64 time intervals
   and 512 spatial cells. Include both adjacent cells at exact feet.
   The path integral of \(Hy\) lies between \(yz(H+z/2)\) and
   \(z(Hy+z/2)\). Add this times the signed force enclosure to the
   origin hull. In the trace \(p=\int b A_1 U_{\rm core}\), reverse
   integration and bound the weight by \((1-y)[\beta,1]\), with
   \(\beta=1/(1+(g_+-1)/3)\) from convexity. Apply the factor on
   each cell, integrating \(1-y\) exactly. This proof uses only this
   trace enclosure.
5. In the annulus use \(S=r^2,J=rr_v,V=r\psi_v,q=\log\Omega^2\).
   The initial values are \((v^2,v,vn,q_c+\int_a^v2s n^2\,ds)\).
   The radial weight is integrated exactly on each closed bin. Start
   \((\mathcal H,\mathcal Z,B)=(H,Hp,-2Hp^2)\) and integrate in order
   \[
   (\mathcal H,\mathcal Z,B)_v=
   (e^q/4,\mathcal H V/S,(e^q/2-2\mathcal H J/S-4V\mathcal Z)/S).
   \]
   The time slopes are
   \((-2\mathcal H,-e^q/4,-J\mathcal Z/S,B)\).
   In a bin take the hull of zero and the full radial increment
   before using that component in the next integral. The separate
   outer point has zero radial width. The proposed time tube is the
   initial box plus the hull of zero and the proposed step. Recompute
   the slopes there and require strict inclusion in the proposal,
   positive \(S,\mathcal H\) and \(|q|<8\). Only accepted bins advance
   the radial integrals. This proves the product tube invariant by
   induction from the core. The same Picard and constraint arguments
   as in [the continuum proof](signed_transfer.md#fixed-radius-regular-core-and-annulus)
   apply.

At \(v=1\), \(J(0,1)=1\) and \(J_z=-e^q/4<0\). The checked negative
endpoint proves a unique preceding zero. Outgoing Raychaudhuri then
gives \(r_v\ge0\) from the core to that point, hence
\(r_A\ge(a-Z)R_b>.00043R_n\). No mass derivative or horizon fitting
routine enters either calculation.

## Arithmetic and controls

The [upward ranges](../audit/annulus/boxes.hpp) store ordinary lower
and upper endpoints. The [second backend](null_kernel_nearest.hpp)
computes all four product corners under round-to-nearest and expands
each elementary result by one adjacent number. Both check the rounding
mode and subnormal behavior, reject invalid operations, division by zero
and overflow, and restore the floating-point environment. These are
machine checks conditional on IEEE binary64 and the compiler honoring
the selected flags.

The Chebyshev midpoint dot products have explicit absolute pads.
Take \(u=2^{-52}\) for either rounding mode. For \(|T_j^{\rm calc}|\le2\)
each recurrence has local defect at most \(12u\), including a subnormal
allowance. The response \(U_k\) is bounded by \(k+1\), so through
degree 192 the total error is at most \(6u(193)^2\), closing the
induction. Exact rational comparisons check all coefficient conversions
within \(4u\) relative error, including zeros. The absolute products
sum to at most \(2(1+4u)\|c\|_1\). The product and dot rounding factor
is at most \(194u/(1-194u)\) apart from subnormal terms. Thus
\(2^{-46}(193)^2\|c\|_1+2^{-900}\) covers all these errors. The cell
centers and half-widths in \(x\) are dyadics represented exactly.

To compute exponentials reduce by 1024, use Taylor through degree five
with \(e^{1/128}(1/128)^6/720<2^{-51}\), then square ten times. For
the logarithm use \(2\operatorname{atanh}((x-1)/(x+1))\) through power
103. The tail is below \(2(.61)^{105}/(105(1-.61^2))<2^{-70}\).
The bound \(.61\) is checked for each call.

Each full replay also exercises 36504 native arithmetic controls and
116964 vacuum updates. The [tests](../../../tests/test_reduced_null_kernel.py)
include malformed data and a nonzero exact annular solution with
prescribed inner trace. Put \(\lambda=18/7,c=\pm4/9,d=2c^2,w=\lambda v\),
\(w_0=\lambda a,\ u=w_0-\sqrt{4H^2+dw_0^2}\).
Then
\[
 S=((w-u)^2-dw^2)/4,\quad J=\lambda((1-d)w-u)/4,\quad
 V=-\lambda c u/(4\sqrt S),\quad q=\log(\lambda u').
\]
Substitution gives \(\mathcal H=(w-u)u'/4,\ \mathcal Z=cwu'/(4\sqrt S)\),
\(B=-2Hp^2,\ p=cw_0/[H(w_0-u)]\). Initially \(n=0,\ q_c=\log4\).
Enclose \(p\) by monotonicity. The instrumented sweep checks all
four components against Arb at every left endpoint and the outer point
through 32 time steps for both signs. This exercises the annular
equations only. Its inner trace is prescribed.

~~~sh
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
.venv/bin/python -B output/verification/reduced/null_kernel.py --workers 12 --write
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_null_kernel.py
~~~
