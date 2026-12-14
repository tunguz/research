# Order 7 · Global maximum and upper transitions

The [wider finite proof](FINITE_WIDE.md) now gives both counting tables down to \(K_{7}\exp(-10^{-5}b^2)\).

Use the ordered axes and notation of [the finite-order proof](ODD_EXTEND.md).
Here \(n=7,\ l=10,\ \lambda=110,\ b=5/161,\ m=52/161,\ \alpha=218/161,\ \beta=114/161\).
With \(K_7=m^3\alpha^2\beta\), set \(L_7=K_7\exp(-10^{-9}b^2)\).

**Theorem.** The completed surface over \(K\ge L_7\) is a disk.
The only critical point is the nondegenerate global maximum,
attained at one negative, even-in-\(x\) non-affine profile, and
\[
                   129.15<10^9\log(M_7/K_7)<129.17 .
\]
Both [counting tables](PHASE_COUNTS.md) apply with lower cutoff
\(L_7\). In particular no detached component reaches this region.

## 1. Sharper estimates for the two inverses together

Take the complex projected iteration in [the phase chart](PHASE_CHART.md#one-iteration).
Write \(\mu_i=i(i+1)\). The composed operator
\[
                   T=(\lambda-2)R_l D_2^{-1}
\]
has multiplier \(t_i=108/((110-\mu_i)(\mu_i-2))\) at
\(i\ge2,\ i\ne10\), zero elsewhere. We have
\[
 \sum_i(2i+1)t_i^2<.82^2,\qquad \sup_i\sqrt{\mu_i}|t_i|<.64 .
\]
[The exact sum](seven_peak.py) goes through 60. Above that index
use \(|t_i|\le216/i^4\) and sum \(3\cdot216^2/i^7\) by integration.
Since \(|P_i|\le1\), this gives norm at most .82 from \(L^1\) to
\(L^2\) and from \(L^2\) to the sup norm, and .64 from \(L^2\) to
the \(L^2\) norm of the angle derivative, by Legendre orthogonality.
Here \(L^p\) uses \(dX/2\).

## 2. Analytic inclusion

Use \(R=.034\) in the complex parameter ball \(|s|^2+|Z|^2<R^2\).
The input row bounds in units of \(R\) are as follows.

| Quantity | Bound |
|---|---:|
| \(\|F\|_2,\ \|F_\theta\|_2/l\) | \(1.185\) |
| \(\|F\|_\infty/\sqrt l\) | \(3.03\) |
| \(\|U\|_2,\ \|U\|_\infty/\sqrt l\) | \(2.775,\ 3.15\) |
| \(\|\sqrt d\,U_\theta\|_\infty\) | \(8.82\) |
| \(\|v_s\|_2,\ \|j_s\|_2\) | \(3.8,\ 4.4\) |
| \(\|g\|_\infty,\ \|g/\sqrt d\|_2\) | \(1.085,\ .77\) |
| \(|\delta|,\ |\kappa|\) | \(.123841162713,\ .121\) |

All bounds below follow the [finite proof, §4](ODD_EXTEND.md#4-analytic-chart-on-a-larger-ball)
with the split exponential estimates and .674 inverse bound of
[order nine](NINE_PEAK.md#1-a-holomorphic-chart-with-radius-030).
Here are the changes at degree 10.

* Exact basis integration gives \(K_7'<1.364\). The complementary
  spectral sum has bound \(S<.667\) with the same tail beyond
  degree 400. Use \(V_*=7.88\) in the simple eigenvalue test and
  \(1.364\) in place of the last diagonal factor. The denominator
  \(.95-V_*RS\) is positive and the shift fits strictly within
  the \(l/10\) contour and the stated \(\delta\) row.
* Use \(e_F=(1-bF_m\sqrt l R/2)^{-1}\) on \(E_s(F)\) and
  \(e_*=(1-b(3F_m+2U_m+\kappa_m)\sqrt l R/3)^{-1}\)
  on the quadratic remainders. Here \(F_m,U_m,\kappa_m\) are the
  two scaled supremum rows and the last scalar row. Use
  \(a_*=h_*[(1-b)e_F F_2+\Delta]\) with
  \(h_*=(1-\Delta R)^{-1}\), \(\Delta\) the displayed \(\delta\) factor.
  Since \(\pi g_mR<.14\), the unnormalized exponential for \(t\)
  varies by less than one relative to its value at any point.
  Normalization and the estimates for \(t\) are valid as before.
* The adjacent Legendre derivative factors are \(\sqrt{90}/20\)
  and \(\sqrt{132}/22\), below .55. For the mean use
  \(|h_{10}|/\sqrt{21}<.0052\) by the [moment formula](verify_basis_moments.py).
  As in order nine the disk for \(\xi\) has center between 0 and 3
  and radius strictly smaller than both boundary distances.

Let \(B_1,B_2,J_2\) be the source bounds in §4, in units of
\(R^2\), with the \(L^2\) bounds on \(D,J\) divided by \(\sqrt l,l\)
respectively. Write
\[
 r_0=\frac{\alpha}{b(\lambda-2)},\quad r_*=r_0 h_*,
 \qquad F_\perp^+=(r_0/h)TD+R_lJ .
\]
Section 1 therefore supplies the following output constants for
\(F_\perp^+\), its scaled sup norm and scaled angular derivative,
all in units of \(R^2\),
\[
 f_2=.82 r_* B_1+J_2/2,\qquad
 f_m=.82 r_* B_2+1.3J_2,\qquad
 f_a=.64 r_* B_2/\sqrt l+.55J_2 .
\]
On degrees 0 and 1, \(\|\Pi_{01}N\|_2\le2\|N\|_1\), since the
joint evaluation norm of \(1,\sqrt3X\) is at most two. Thus
the correction to \(U^+\) on these degrees is bounded by
\[
 u_e R^2,\qquad u_e=\frac b\alpha\left[
   e_*\big((2/3) F_2^2+\alpha v_2^2\big)+h_*g_m F_2 l\right].
\]
Here \(F_2,v_2,g_m\) denote the input row factors.

**Separating the resonant coefficient.** In \(U_\perp^+=D_2^{-1}D\)
the degree-\(l\) coefficient has magnitude at most \(u_l R^2\) with
\[
     u_l=\min(\sqrt{2l+1}B_1,\sqrt l B_2)/(\lambda-2).
\]
Keep this error outside any orthogonal sum involving \(Z\eta\).
On the remaining degrees \(i\ge2,\ i\ne l\), the identity
\(T=D_2^{-1}+R_l\) implies that \(3F_\perp^+-jU_\perp^+\)
has \(L^2\) norm there at most \(A_j R^2\) for \(j=1,2\), where
\[
 A_j=\big(|3r_0-j|+3r_0\Delta R h_*\big)u_2
               +3r_* B_2/(2\sqrt l)+1.5J_2,\qquad u_2=.674 B_1 .
\]
Indeed the first term bounds \((3r_0/h-j)D_2^{-1}D\) on these
degrees. The other two bound \(3(r_0/h)R_lD+3R_lJ\).
Thus with \(e_0=b\lambda/\alpha\) and the mean coefficient bound
\(c_f\) of §4, the \(v_s,j_s\) outputs divided by \(R\) are bounded by
\[
 \sqrt{9+((3-e_0)c_f R)^2+(A_1 R)^2}+(u_e+u_l)R,\qquad
 \sqrt{9+((2e_0-3)c_f R)^2+(A_2 R)^2}+2(u_e+u_l)R+\kappa_m .
\]
The [shared verifier](odd_extend_bounds.py) checks these tests and
all remaining strict inclusions at \(l=10\). In particular
\(|\Gamma|=|\kappa/b|<113R^2\). The holomorphic fixed point and
recovery of all equations now follow as in the finite proof.

## 3. Exhaustion, angular levels and slope ratios

[Global confinement](SEVEN_BOUND.md) gives \(\sigma<.0182\)
and parameter radius \(\rho=\sqrt{s^2+Z^2}<.0164\) at every
candidate above the cutoff. [Real capture](SEVEN_CAPTURE.md)
places all such profiles in the preceding uniqueness ball.
Every point of the real parameter circle of radius .018 thus lies
strictly below the angular cutoff.

The [two-variable Taylor calculation](ODD_EXTEND.md#6-hessian-and-transition-counts)
uses the looser complex bound \(115 R^2\) with this radius .018.
Through degree 23 the [exact recurrence](odd_extend_jets.py) uses
twelve integer tilts, interpolating in their squares. Including the
Cauchy tail, the Hessian differs from its diagonal value at zero by
less than .841 in operator norm. The checks give
\[
 8.20I<-D^2\Gamma<33.36I,\quad -D^2\Gamma>\operatorname{diag}(8,31),
 \qquad \Gamma_s(0)=0,\quad 0<\Gamma_Z(0)<.094 .
\]
The unique interior maximum lies at \(s=0,\ Z>0\) by reflection
and strict concavity. In particular the earlier
[local peak](ODD_PEAKS.md) \(C_7>K_7\) equals \(M_7\).
The [angular argument](ODD_EXTEND.md#angular-levels) gives the disk,
the pair of open arcs below \(K_7\) down to \(L_7\), the negative
arc at \(K_7\), the negative circle between \(K_7\) and \(M_7\),
and the single negative point at the top.

If \(\Gamma\ge-10^{-9}\), the diagonal inequality gives
\[
 4\rho^2\le \Gamma_Z(0) Z-11.5 Z^2+10^{-9}
            \le .094^2/46+10^{-9}<4(.007)^2.
\]
On radius .007 the [ratio estimates](ODD_EXTEND.md#ratio-levels)
give \(\|D^2\mathfrak r\|<18,\ \|\nabla\mathfrak r\|>.95\).
The angular gradient has norm below \(.094+35\cdot.007\) by
comparison with the origin. Since
\(18(.094+35\cdot.007)<8\cdot.95\), the oval normal turns faster
than the ratio gradient, giving the two nondegenerate extrema
and all signed slope counts.

The [axial formula](ODD_EXTEND.md#7-certified-odd-maxima-and-replay)
uses \(\rho_l=.018,\ R=.034\) and 115 for both Cauchy errors.
The smaller radius bound puts the maximum in the interior of
the search interval. Degree six proves the stated gain bounds.

## Replay

~~~sh
python3 -B seven_bound.py
python3 -B seven_capture.py
python3 -B seven_peak.py
python3 -B odd_maximum.py 7 --degree 24
~~~

See the [chart and curvature checks](seven_peak.py) and
[recorded run](seven_peak_replay.txt). The analytic estimates and
the computer-assisted bounds are outside Lean.
