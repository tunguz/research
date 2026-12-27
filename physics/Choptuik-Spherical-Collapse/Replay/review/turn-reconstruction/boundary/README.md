# Independent Stage 4 one-turn boundary certificate

**PASS_BOUNDARY_GIVEN_RT** · [Recorded bounds](certificate.json) ·
[Driver](verify.py) · [Tests](test_boundary.py)

This computation bounds the physical chart on a full echo, matches
the four proposed periodic fields on the early edge, verifies the
joint metric strips there, and checks the initial taper. It takes
the real RT solution, its gauge, parities, weighted joint correction of
\(2^{-277}\), and the optical and physical identities as hypotheses.
The inherited Stage 4 boundary programs and their outputs are never
read. The [single-turn reconstruction](../../trial-reconstruction/README.md)
supplies the rising phase, scalar clock, terminal ray event, mode
coefficients and two pulled fields at the initial phase. These particular
inputs require no trial evolution estimates.

For the nonlinear strip conclusion only, assume the matched early-edge
differences in \(Q,q,k\) are at most
\((1.7\,10^{-7},8.5\,10^{-8},1.1\,10^{-6})\), respectively,
at equal physical time. The later edge history and interior periodic
equations have separate proofs. The duration conclusion uses the
exterior and continuation argument of [the paper](../../../paper/four_stage_review/global.tex).
The numerical comparison here does not prove those analytic premises.

## Reproduction

Use a little-endian system with Python 3.12 and clang++ supporting
signed 128-bit integers and signed overflow traps. The Python runs
use the standard library only. Multiple jobs require POSIX fork.
First rebuild the trial in a new directory, then run

~~~sh
set -e
d=review/turn-reconstruction/boundary
w=$(mktemp -d)
p=.venv/bin/python
"$p" -E -B -S review/trial-reconstruction/verify.py --out "$w/trial" --jobs 8
"$p" -E -B -S "$d/verify.py" --trial "$w/trial" --out "$w/check" --jobs 8
cmp "$d/certificate.json" "$w/check/certificate.json"
"$p" -E -B -S "$d/test_boundary.py" -v
~~~

The raw data are the [refined RT dyadics](../../../output/verification/inputs/rt/README.md),
the trial inputs, and the [periodic polynomial](../../../plan/centre_cone/results/bondi_stage4_periodic_residual.json.gz).
A second run with 1,792 phase and 896 spatial cells, selected with
**--nt 1792 --nr 896**, passed the same thresholds with identical edge
and taper records. The two physical meshes are separate continuous
covers. Only the default output uses the pinned mesh hash.
The tests include 96 directed C++ arithmetic controls against exact
fractions, 450-mode rotation checks, differentiated polynomials,
altered gates and contact at a shared metric endpoint.

### Physical bounds

All entries in the mesh upper vector and its Jacobian floor are
integers in units \(2^{-34}\). The separate scalar, face and taper
bounds use \(2^{-176}\), except for counts, integer majorants, explicit
indices, and dimensionless metadata. Supremum bounds below round up.

| Quantity | Certified | Used in the window |
|---|---:|---:|
| \(J\) lower | .35246 | \(1/3\) |
| \(\lvert n\rvert\) | 3.815 | 3.84 |
| \(\lvert f\rvert\) | 12.605 | 13 |
| \(\lvert f_y\rvert\) | 425.541 | 445 |
| \(\lvert f_{yy}\rvert\) | 16115 | 18000 |
| \(\lvert f_{yyy}\rvert\) | 1086729 | 1210000 |
| \(G\) | 1.536 | 1.65 |
| \(b_y\) | 1.491 | 1.6 |
| \(S=b_y/y\) | 4.846 | 5.19 |
| \(\lvert 2y(1-y)f_y\rvert\) | 127.187 | 134 |
| \(\lvert f_s\rvert\) | 151.496 | 168 |

### 1. Derivative synthesis and cell interpolation

The [Python synthesis](coefficients.py) reopens the dyadics through
the independent trial ray parser. In this section \(z\in[0,1]\) runs
from the axis to the cone. Put
\[
 L=\log2,\quad l=L/\nu,\quad \xi=1-2^z,\quad t=2-2^{1-z},
 \qquad q_i=\omega_i(\sigma+l(z-1),\xi),\quad i=2,4 .
\]
Here \(t=1-x\) for the optical coordinate \(x\), and \(\sigma\) is
absolute optical phase. The retained rows use \(m\le116,j\le199\)
including both nonzero-index multiplicities. For each Fourier row the
normalized \(z\) derivative of order \(k\) uses the operator
\[
 D_m=\tfrac12 im l+L(\xi-1)\partial_\xi,\qquad D_m^k/k!.
\]
In the Chebyshev coefficient one-norm \(\partial_\xi\) costs at most
\(j^2\) through degree \(j\), by evaluating the positive derivative
coefficients at 1. Multiplication by \(\xi\) costs one. The operator
preserves degree. Each omitted entry therefore costs its absolute
component sum times \((3m+2j^2)^k/k!\). With
\(\epsilon=2^{-277}\), the unknown field correction costs \(\epsilon\)
at order zero and at higher orders at most
\[
 \epsilon\,2^{k-1}\big(195^k+50^k(2k)!/k!\big).
\]
Indeed the weights dominate \(e^{m/65+j/5}\) and \(x^j\le j! e^x\).
The unknown scale variation is already included in \(l\).

The derivative row calculation uses grid \(2^{-148}\).
Sum cosine and sine coefficient magnitudes together. For row error
\(e\) and computed mass \(a\) in grid units, step \(k+1\) costs at most
\[
 400+\left\lceil(2\cdot199^2+3m)e/(k+1)\right\rceil+
 \left\lceil(2\cdot199^2+m)a/2^{148}\right\rceil .
\]
The first term allows one rounding unit per coordinate, the next
propagates the previous error and the last charges one grid unit in
each multiplier \(L,l\). The degree-zero derivative row starts with
400 units. Only the signed integer row centers enter matrix evaluation.

The [kernel](mesh.cpp) evaluates both fields at every corner of the
2,048 by 1,024 grid over \([0,2\pi]\times[0,1]\). Parity covers the
other half of the echo. The radial basis and both complex rotations
are certified coordinatewise within \(1/P\), \(P=2^{60}\), using
the independent [integer ray operations](../../trial-reconstruction/rays/README.md).
The two rotations apply the radial phase shift and the absolute time.
The reduction to \(C=2^{44}\) of at most 118 times 200 signed
coordinates costs \(23600/C\). The total unrounded row mass is
checked below 9000. In the sum of moduli the radial basis error
costs at most \(9001/P\). Each rotation differs from its exact
unit by at most \(2/P\). The radial dot and first rotation floor
each real and imaginary component to \(1/C\), and the final real
sum floors once to \(1/C\), then to \(1/D\), \(D=2^{34}\).
The total discrepancy is less than
\[
 (23600+500)/C+100000/P+2/D<10^{-8}.
\]
The same allowance suffices on the shorter scalar clock trace.
No floating-point operations or Fourier library enter this kernel.

For the retained exact field, the bilinear chord error follows by
applying the one-variable chord estimate in each direction. Linear
interpolation in the other coordinate has norm one. Write \(M_{k,j}\)
for the summed order-\(k\) row masses times \((m/2)^j\), and \(e_k\)
for the full coefficient and omission fee in physical units. To the
node hull and the \(10^{-8}+e_k\) charge add
\[
 \frac{(44/(7N_t))^2}{8}(M_{k,2}+58^2 e_k)
 +\frac{(k+1)(k+2)}{8N_z^2}(M_{k+2,0}+e_{k+2}).
\]
The second derivative of the retained exact row needs only the
retained part of the order-\(k+2\) charge. All other modes are
covered directly by \(e_k\). Use the angular term alone for
the exact positive-endpoint clock trace. The binary data stream
is generated from these formulas inside each build and hashed.
Integer additions and products in the kernel are guarded by signed
overflow traps, with narrowing into signed words checked explicitly.

### 2. Physical chart

Let \(E=\exp(-l\int_z^1q_2)\), \(y=tE\), \(J=y_z/t_z\).
Integrate the signed closed-cell ranges and include the hull with
zero for a partial cell. The kernel computes the Taylor coefficients
of \(E\) through order four by \(E_z=lq_2E\), and of
\(y_z=t_z E+ly q_2\) by multiplication. Formal division by the
series for \(y_z\) gives
\(n=-lq_4/(\sqrt2 y_z)\). Differentiating the current series and
dividing again by \(y_z\) gives the next physical derivative, losing
one order each time. The resulting
\(f^{(k)}=(2+k)n^{(k)}+y n^{(k+1)}\) uses ordinary \(y\)-derivatives.

At the axis, \(G(0)=\nu E(0)/(\nu-\omega_2(\sigma,1))\).
Propagate \(G=G(0)\exp(\int_0^z 2y y_z n^2)\).
For the axis-regular derivative put \(R=y/z\), the mean of \(y_z\),
also intersected with the direct ratio away from zero. Then
\[
 S=\frac{2}{3R^3}\frac{3}{z^3}
    \int_0^z u^2 R(u)^2 y_u n^2G\,du,\qquad
 b_y=yS,\qquad b=G-yb_y .
\]
The mean at a new endpoint is the old mean multiplied by
\((j/(j+1))^p\) plus the cell range with complementary weight.
Here \(p=1,3\). Since the weight varies monotonically, the hull
of consecutive endpoints covers all partial cells. The first cell
uses its integrand range. Intersect \(b\) with \([G(0),1]\) by
monotonicity. The time estimate uses the physical equation
\[
 f_s=(b-y)f_y+(2b_y-1)f+2yn^3G-3b_yn.
\]
On the mesh, exponentiation at each endpoint reduces the argument
by 32 to \([-1/2,1/2]\), evaluates the degree-15 sum with one
additional grid unit for the remainder
\(2/(2^{16}16!)<2^{-34}\), then squares five times.

### 3. True edge and physical periodic proposal

The [trace verifier](edges.py) sums the full radial index of the
original table exactly, including \(T_j'(-1)=(-1)^{j-1}j^2\).
Let \(b,c\) now denote field 2 at \(+1,-1\), and \(v\) field 4
at \(-1\), at optical time \(\phi+t\). Subscripts \(\xi\)
differentiate the raw field before evaluation. With
\[
 H=\nu+c,\quad g=\nu-b,\quad V=v_t-2\nu v_\xi,\quad
 R=c_t-2\nu(\nu+c_\xi)
\]
the characteristic identities give
\[
 q=-v/(\sqrt2 H),\qquad Q=q-(V-vR/H)/(\sqrt2 H^2),
 \qquad k=(-b-c_t/H)/g,\quad a=1 .
\]
Indeed, on the generator \(r\partial_r=D_+/H\) with
\(D_+=\partial_t+\nu(1+\xi)\partial_\xi\) in the unreflected
coordinate. Differentiate the reflected-field ratio for \(q\);
the derivatives of the numerator field and denominator are \(V,R\).
Then use \(Q=q+r\partial_r q\) and the logarithmic optical Jacobian
identity at \(x=0\) for \(k\). These conventions are derived in
[the edge proof](../../negative-independent/early.md).

The clock \(s(t)=\int_0^t g\) uses the Fourier antiderivative.
A pair \((a_m,b_m)\) contributes
\(\operatorname{Re}((a_m+ib_m)e^{im(\phi+t)/2})\).
For \(m>0\) its primitive pair is \((2b_m/m,-2a_m/m)\).
Include the mean times elapsed time and charge \(7\epsilon\) for
the field correction over one half-cycle. Scale uncertainty enters
through \(\nu\) directly. The proposed face is obtained by summing
all 61 radial Chebyshev rows at 1 and evaluating the remaining
degree-34 trigonometric series at \(\pi s(t)/T\). The two scalar
fields reverse after \(T\). The metric and lapse are periodic.

For real evaluation use [directed integer boxes](fixed.py) with
\(A=2^{176}\). Truncate the RT time rows after mode 160, adding
all omitted absolute masses and one grid unit per retained coordinate.
For \(|t|\le6\) the centered sine and cosine use 110 Taylor steps.
The integral remainder \(6^{111}/111!\) is below one unit. Each
term loses at most \(e^6<729\) units by iterating the rounding
recurrence. Thus the base complex error is below \(2^{18}\) units.
Each successive product with the approximate base costs at most
\(4\cdot2^{18}+2\) more units since each component of the preceding
power has modulus below two. Through 449 powers \(2^{32}\) units
suffice. Add the maximum frequency index times the input angle radius.
The dot product uses this common radius times the absolute mass.
Independent scalar exponentials reduce by powers of two to
\([-1/2,1/2]\), use a degree-52 polynomial with tail
\(2/(2^{53}53!)<1/A\), and square back. Square roots use integer
square roots. Every interval product uses all four corners.

On the complex strip \(|\Im t|\le1/40\), sum the magnitudes of
the **full** exact traces weighted by \(e^{m/80}\). For the unknown
correction the costs on values, radial and time derivatives are
respectively \(1,180,100000\) times \(\epsilon\), by the geometric
second moment at \(4/5\) and
\(z/(2(1-z)^2)<100000\) for \(z=e^{1/80}64/65\).
Subtract nonconstant masses and the corrections from the signed
means to prove positive lower bounds for \(|H|,|g|\).
The clock imaginary displacement is at most \((|\nu|+\|b\|)/40\)
by integrating vertically. Charge the face series at the resulting
imaginary angle. The sums of the two strip bounds for each difference
are at most \(4,2,2,3\) in order \(Q,q,k,a\).

The difference on this forward clock is \(4\pi\)-periodic.
By contour shift its omitted modes above \(h=4600\) cost
\(R=2B e^{-(h+1)/80}/(1-e^{-1/80})\) for strip bound \(B\).
At an absolute maximum of the real truncated series the derivative
vanishes. Bernstein's inequality bounds the second derivative by
\((h/2)^2\) times its norm. Parity and \(N=32768\) optical intervals
per half-cycle put an endpoint within \(\pi/N\). Thus a grid bound
\(G\) gives a continuous bound
\[
  (G+R)/(1-(h\pi/(2N))^2/2)+R .
\]
In the order above these are below
\(4.40\cdot10^{-16},2.01\cdot10^{-16},1.963\cdot10^{-14},
1.433\cdot10^{-14}\), each below \(2\cdot10^{-14}\).

The clock endpoints are strictly ordered. On each resulting physical
interval add the second absolute temporal moment of the proposal
times the **maximum squared clock gap divided by eight** to its
endpoint hull. Include \(2\cdot10^{-14}\) and the matched errors
before testing **every touching closed strip**. The resulting
metric range lies in \((.269602,.503298)\) with \(|q|<.327645\).
The four higher strips are disjoint. These are the nonempty tests.

| Metric strip | Intersections | Lower \(\lvert q\rvert\) | Upper \(\lvert Q\rvert\) |
|---|---:|---:|---:|
| \([0,.470]\) | 24670 | 0 | .187321 |
| \([.470,.490]\) | 3062 | .154021 | .164971 |
| \([.490,.500]\) | 2552 | .196357 | .144535 |
| \([.500,.510]\) | 2493 | .227266 | .124404 |

### 4. Axis, clock extension and gauge

Write \(h=\log2/\nu\), \(I=-\log J_{\rm axis}\) and
\(B_i(t)=\omega_i(\phi+t-h,0)\). At the axis
\[
 I'=b-B_2,\qquad
 n(t,0)=-e^{I(t)-I(0)} B_4(t)/(2\sqrt2\nu J_{\rm axis}(0)).
\]
These follow from the same log-Jacobian and ray identities, with
zero metric derivative on the axis. The starting Jacobian comes
from the single-phase reconstruction. Use the two Fourier
antiderivatives for \(I(t)-I(0)\), charging \(14\epsilon\).
On 512 initial optical intervals, discard an interval only when its
enclosed physical time misses \([.08,T-.08]\). Bound midpoint
displacements by the absolute sums for \(g,I'\) and \(B'_4\),
including the corrections. Bisect inconclusive cells. Every retained
cell has \(n>1.40438\), so \(4n^2>7.88\).
Parity covers subsequent turns.

The [taper calculation](taper.py) imports the new trial models
and recomputes \(J,n,w,w_y,w_{yy}\) on the rising ray. It checks
the cone values against the independent endpoint formulas.
The actual label event satisfies \(.513137<\tau_*<.513141\).
On adding .3 optical time the starting-label increase is at least
\(\rho(1-e^{-.3\nu})/3>.00570\) by the physical Jacobian floor.
The increase of \(-\log(1-\mathrm{label})\) is at least as large.
Since \(g<.37\), through ray time .516 the physical time stays
below 1.845 and \(E=e^{\tau-s}>1/8\).

Use axis jets \(a(0)=b(0)f'(0)\), \(a'(0)=b(0)f''(0)-2f'(0)\)
for \(a=f_s\) and \(v=f+yf'\). Here \(b(0)\) is the reciprocal
normalizing mean of the single-phase chart. The two coefficients
in \(Z=W_1-\alpha a-\beta v\) are exactly
\[
 \alpha=W_1(0)/a(0),\qquad
 \beta=(W_1'(0)-\alpha a'(0))/(2f'(0)).
\]
Both trial jets use the exact signed endpoint sums. The enclosures give
\(|\alpha|<.028,\ |\beta|<.014,\ |\beta-\alpha|<.015\).

### 5. Collar and taper

The disk \(|x|\le d=.0002\) satisfies
\(|\log(1+x)|\le d/(1-d)\), \(|\xi+1|\le2d/(1-d)\).
The angular and radial weights are sufficient there by the checks
in the program. The weighted masses of the two full fields including
the RT correction are below 6. The optical identities
\(H=q_2/[\nu(1+x)]\), \(S_0=\exp(-\int_0^x H)\),
\(Y=(1-x)S_0,\ J=S_0+YH\) give \(|J|<50\) on the disk.
Since \(J(0)>3.03786\), Cauchy summation gives
\(|J(z)-J(0)|\le50|z|/(d-|z|)\).
Thus \(J>3\) on the real collar \([-10^{-12},0]\), covering
the required physical extension to \(1+2c,\ c=10^{-50}\).
On each disk of radius \(10^{-6}\) about this real interval
\(|J|>2\), hence \(|n|<20\). Apply Cauchy on successive disks
shrunk by \(10^{-7}\) at each step of
\(\partial_Y=-J^{-1}\partial_x\). Each derivative costs
\(5\cdot10^6\), so \(f''=4n''+Yn'''\) has modulus below \(10^{34}\).

On the extension charge \(e^{192\sqrt{8c}}\) on each trial mode
and \(2j^2\) times this factor on its physical derivative, by the
hyperbolic cosine formula. This gives \(|W_1|<1.45,\ |W_1'|<89\).
For the background core use the chart caps above. On the collar
the Taylor estimate gives \(|f|<.184,\ |f'|<.66\), so
\(|n|\le7,\ G\le1.65\exp(4c(1+2c)49)<2\), and \(S\le196/3\).
Bound \(a\) by the physical equation and \(a'\) by differentiating it
with \(yn'=f-2n,\ b''=2n^2G-2S,\ G'=2yn^2G\).
The core price for \(|Z'|\) is below 1258. On the core, using the
separate estimate \(|a|<168\) also gives
\(|Z|<1.45+.028(168)+.014(13+445)<13\).
The resulting \(|Z|<10^4,|Z'|<10^{36}\) yield
\(\delta=4\cdot10^{-86},\ \delta_1=4\cdot10^{-54}\) for the two
perturbation bounds on \(|p|\le4\cdot10^{-90}\).

Put \(u=f(1),v=f'(1),r_*=1+2c,M=10^{34}\).
The cancellation \(|7u/2+v|<.01821\) is retained before
rounding. For \(F=r^{7/2}(f+pZ)\), the computed bound \(L\) on
\(|rF'|\) is
\[
 r_*^4\big(|7u/2+v|+7(2c|v|+2c^2M+\delta)/2
                  +2c|v|+r_*(2cM+\delta_1)\big)<.018209 .
\]
Set \(B=2cL+\delta<.04c\). Using the specified smooth step with
derivative bounded by 8 and \(\delta<Lc/(1+c)\), the taper estimates
of [the initial cone proof](../../../output/verification/reduced/window_taper.md)
give the divided difference at most \(2L/5+.184/(e^{10}-1)<.007292\)
and slope at most \(5(.184)/2+L+8r_*B/c+8(.184)e^{-10}<.77\).

Finally the core metric is at most
\(k_+=(1+k_*)e^{2(3.84+\delta/4)\delta}-1\) by the radial averages.
Write \(b_1=2u/3,\ a_1=q_*+b_1,\ e=\delta/2+2B/3+|b_1|e^{-6}\).
Integrating \((rq)'=Q\) bounds the error in
\(rq=a_1-b_1r^{-3/2}\) by \(e\), including the distant cutoff.
This gives \(|C_p|\le |a_1|+e<.035\). Integration of \(m_r\le q^2\)
in inverse radius then yields
\[
 M_B(0)\le \frac{k_+}{2(1+k_+)}
   +\left(\sqrt{a_1^2-4a_1b_1/5+b_1^2/4}+e\right)^2<.152158 .
\]
In particular \(3.02e^{3.02(.1522)}/.755<6.34\).
