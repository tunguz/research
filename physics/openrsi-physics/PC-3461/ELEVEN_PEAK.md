# Order 11 · Global maximum and upper transitions

The [wider finite proof](FINITE_WIDE.md) now gives both counting tables down to \(K_{11}\exp(-10^{-5}b^2)\).

Use the axes and notation of [the finite phase proof](ODD_EXTEND.md)
at \(n=11,\ l=14,\ \lambda=210,\ b=5/311,\ m=(1-b)/3\).
Set \(K_{11}=8m^3(1-m)^2(1-2m)\) and \(L_{11}=K_{11}\exp(-10^{-9}b^2)\).

**Theorem.** Over \(K\ge L_{11}\) the completed order-11 space is a
closed disk. Its only angular critical point is a nondegenerate
global maximum. One non-affine profile attains it, with even \(G\)
and negative first-axis sign. Its value satisfies
\[
     144.20<14^9\log(M_{11}/K_{11})<144.55 .
\]
Both [counting tables](PHASE_COUNTS.md) apply with \(K_{\rm lo}=L_{11}\).
Below the seed and down to this lower cutoff there is one open
arc of each sign. At the seed level there is one negative open
arc. Between the seed and the maximum there is one negative circle,
at the maximum one point, and above it nothing. No detached
component meets this region. The proof does not determine how many
components occur at smaller \(K\).

## 1. Confinement and a larger analytic chart

For any regular profile with a mode of order 11 at these levels,
[the global estimate](ELEVEN_BOUND.md) gives
\[
             \sigma<.0099,\qquad \sqrt{s^2+Z^2}<.0089 .
\]
No symmetry or location on a particular component is assumed.
We use the projected iteration and inverses in
[§4 of the finite proof](ODD_EXTEND.md#4-analytic-chart-on-a-larger-ball)
with a **complex parameter radius** \(R=.023\). The bounds on the
iteration variables are as follows, each entry in units of \(R\).

| Quantity | Bound |
|---|---:|
| \(\|F\|_2,\ \|F_\theta\|_2/l\) | \(1.17\) |
| \(\|F\|_\infty/\sqrt l\) | \(2.5\) |
| \(\|U\|_2,\ \|U\|_\infty/\sqrt l\) | \(3,\ 2.1\) |
| \(\|\sqrt d\,U_\theta\|_\infty\) | \(7\) |
| \(\|v_s\|_2,\ \|j_s\|_2\) | \(3.65,\ 4.25\) |
| \(\|g\|_\infty,\ \|g/\sqrt d\|_2\) | \(1.06,\ .75\) |
| \(|\delta|,\ |\kappa|\) | \(.059564963939,\ .046\) |

The potential bound is \(V_*R\) with \(V_*=7.75\). The same
absolute spectral gaps and tail after degree 400 give \(S<.554\).
The nearest gap is \(2l\), so the complementary inverse on
\(|\tau|\le l/10\) still uses the lower bound
\(.95-V_*RS>0\). We use \(1.9\) as before in the sum through
degree 201. On the last diagonal, exact integration of the
[normalized Jacobi polynomial](verify_basis_norms.py) gives the
sharper \(K'_{11}=\|e_{11}^2\|_2<1.426\). By
[complementary elimination](PHASE_CHART.md#2-the-simple-eigenvalue)
this improves the bound on the shift to
\[
       \tau_* R,\qquad
       \tau_*=1.426 V_*\left(1+\frac{V_*RS}{.95-V_*RS}\right).
\]
In particular \(\tau_*R<l/10\), and
\(\tau_*/(E_{11}-\tau_*R)\) lies below the displayed rounded
factor for \(\delta\). The spectral argument and index are unchanged.

For clarity, all strict inclusion inequalities in §4 are evaluated
anew by [the same chart function](odd_extend_bounds.py) at \(l=14\).
The coefficients \(\alpha,\beta,\lambda\) enter there at their actual
values. The inverse bounds \(.5/l,\ 1.3/l,\ .55\) still apply.
For the derivative the ratios at \(i=13,15\) are
\(\sqrt{182}/28,\sqrt{240}/30\), both below .55. The partial
fraction coefficient satisfies \(\alpha/[b(\lambda-2)(1-\Delta R)]<.41\),
where \(\Delta=.059564963939\). We still have \(2<e_0=b\lambda/\alpha<3\).
For \(\xi=b(\lambda-2+2\delta)/\alpha\), the disk for \(\xi\)
is centered in \((0,3)\) on the real axis with radius
\(2b\Delta R/\alpha\) smaller than both distances to 0 and 3.
This gives \(|\xi|\le e_0,\ |\xi-3|\le3,\ |3-2\xi|\le3\)
as used in the norm table.

The checked output bound is
\[
                  |\Gamma|<96R^2,\qquad
        \Gamma=\log(K/K_{11})/b^2=\kappa/b .
\]
In particular \(b\cdot96R<.046\). As in §4 the strict inclusion
yields a holomorphic fixed point on the complex ball and the
omitted equations follow by analytic continuation. On real inputs
it describes genuine profiles of index 11. Conversely,
[the real-variable estimates](ELEVEN_CAPTURE.md) put every profile
above the cutoff inside the specified norm bounds. They use only
\(\sigma\le.01071\) from confinement. Thus uniqueness applies to
all competitors. Every real chart point on the boundary of
\(\rho=\sqrt{s^2+Z^2}\le.0108\) lies below the cutoff, since
a point at or above it would have \(\rho<.0089\).

## 2. Angular curvature and the smaller disk needed for slope counts

Use the [exact jets](odd_extend_jets.py) with the normalization,
line interpolation and Hessian tail estimate of §6 of the finite
proof. In the majorant use the looser \(100R^2\) and \(R=.023\).
At radius .0108 the first truncation whose Hessian tail is below
one has degree 19. In particular the recursion uses ten integer
tilts \(0,\ldots,9\), interpolating in their squares. It checks
the axial coefficients independently. The bound for all Hessian
terms of degree at least three, including the analytic tail, is
less than .628 in operator norm. The quadratic cross term is zero.
In the coordinates \((s,Z)\) this gives
\[
 \begin{gathered}
    8.57I<-D^2\Gamma<33.1I,\qquad
    -D^2\Gamma>\operatorname{diag}(8,31),\\
    \Gamma_s(0)=0,\qquad 0<\Gamma_Z(0)<.0432 .
 \end{gathered}
\]
The diagonal bound follows by subtracting the drift separately
from the two diagonal entries of the negative quadratic Hessian.
Strict concavity and the boundary inequality give a unique
interior maximum. Reflection and the positive \(Z\) derivative
place it at \(s=0,\ Z>0\). Thus \(K_{11}<M_{11}\). It is the
local peak \(C_{11}\) of [the earlier certificate](ODD_PEAKS.md)
since that peak lies above \(K_{11}\). The angular counts and signs
follow by the radial and affine intersection argument of
[the finite proof](ODD_EXTEND.md#angular-levels).

For the ratio calculation we can now work on a smaller disk.
If \(\Gamma\ge-10^{-9}\), Taylor's inequality along a radius gives
\[
 4\rho^2\le\Gamma_Z(0)Z-11.5 Z^2+10^{-9}
        \le .0432^2/46+10^{-9}<4(.0032)^2 .
\]
This uses the true linear coefficient in the first inequality and
works for either sign of \(Z\). On \(\rho\le.0032\), use the
[ratio bounds](ODD_EXTEND.md#ratio-levels) with Cauchy radius
\(R-.0032\). They give
\(\|D^2\mathfrak r\|<13,\ \|\nabla\mathfrak r\|>1\).
The angular gradient has norm at most \(35\cdot.0064\) by the
distance to the maximum. Thus the oval normal turns at speed
at least \(8/(35\cdot.0064)>13\). The winding and transversality
argument gives exactly two nondegenerate extrema and the stated
slope counts.

## 3. Computation and replay

Apply the [axial enclosure](ODD_EXTEND.md#7-certified-odd-maxima-and-replay)
with \(\rho_l=.0108\) and \(R=.023\). The maximizer is inside
the search interval by the stronger radius bound above.
The degree-four estimate proves the displayed gain bounds. The
[maximum table](odd_maxima.csv) uses degree 19 for this order.
The rational bounds, including the analytic truncation and
optimization error, can be refined by increasing the degree.

~~~sh
python3 -B verify_medium_phase.py
python3 -B eleven_bound.py
python3 -B eleven_capture.py
python3 -B eleven_peak.py
python3 -B odd_maximum.py 11 --degree 19
~~~

See the [chart verifier](eleven_peak.py), [confinement replay](eleven_bound_replay.txt),
[capture replay](eleven_capture_replay.txt) and [chart and gain replay](eleven_peak_replay.txt).
This computer-assisted proof is outside Lean.
