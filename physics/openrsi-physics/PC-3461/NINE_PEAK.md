# Order 9 · Global maximum and upper transitions

The [wider finite proof](FINITE_WIDE.md) now gives both counting tables down to \(K_{9}\exp(-10^{-5}b^2)\).

Work with ordered axes at \(\Lambda=-1\) in the normalization of
[the finite phase proof](ODD_EXTEND.md). Here
\[
 n=9,\quad l=12,\quad\lambda=156,\quad b=1/46,\quad m=15/46,
 \quad\alpha=31/23,\quad\beta=16/23,\quad
 K_9=m^3\alpha^2\beta,\qquad L_9=K_9\exp(-10^{-9}b^2).
\]

**Theorem.** Over \(K\ge L_9\) the completed order-nine space is a
closed disk with exactly one angular critical point, its nondegenerate
maximum. A single non-affine profile attains that maximum. It has
negative first-axis sign and even \(G\), and
\[
                  137.70<12^9\log(M_9/K_9)<137.74.
\]
Both [counting tables](PHASE_COUNTS.md) apply with lower limit \(L_9\).
In particular no detached component intersects this upper region.
The behavior of the fibers at \(K<L_9\) is a separate question.

## 1. A holomorphic chart with radius .030

Use the [projected iteration](PHASE_CHART.md#one-iteration) with
the variables of [the finite proof](ODD_EXTEND.md#4-analytic-chart-on-a-larger-ball).
The complex parameter ball is \(|s|^2+|Z|^2<R^2\) with \(R=.030\).
The input bounds are as follows in units of \(R\).

| Quantity | Bound |
|---|---:|
| \(\|F\|_2,\ \|F_\theta\|_2/l\) | \(1.17\) |
| \(\|F\|_\infty/\sqrt l\) | \(3\) |
| \(\|U\|_2,\ \|U\|_\infty/\sqrt l\) | \(2.78,\ 2.85\) |
| \(\|\sqrt d\,U_\theta\|_\infty\) | \(8.65\) |
| \(\|v_s\|_2,\ \|j_s\|_2\) | \(4.05,\ 4.8\) |
| \(\|g\|_\infty,\ \|g/\sqrt d\|_2\) | \(1.04,\ .745\) |
| \(|\delta|,\ |\kappa|\) | \(.080807518782,\ .074\) |

Here are all changes to the verification in §4 of the finite proof.

* For the spectral shift use \(V_*=7.57\), \(\|e_9^2\|_2<1.397\)
  by [exact Jacobi integration](verify_basis_norms.py), and \(S<.605\)
  by the same absolute sum through degree 400 and .044 tail. As in
  [order eleven](ELEVEN_PEAK.md#1-confinement-and-a-larger-analytic-chart),
  the last diagonal factor in the shift bound is now \(1.397\).
  The nearest gap is \(2l\), so the denominator is again
  \(.95-V_*RS>0\) on \(|\tau|\le l/10\). The update fits inside
  the rounded \(\delta\) row and the root has the correct index.
* Bound the two exponential series separately. If \(|by|\le z<1\),
  the successive term ratios after the first nonzero term in
  \(E_s(y)\) and \(R_s(y)\) are bounded by \(z/2\) and \(z/3\).
  Use \(e_F=(1-3b\sqrt l R/2)^{-1}\) on the first series for \(F\),
  and \(e_*=(1-b(9+2\cdot2.85+.074)\sqrt l R/3)^{-1}\) for the
  remainders. Thus the phase input coefficient is
  \(a_*=h_*[(1-b)e_F\cdot1.17+\Delta]\) with \(\Delta\) the
  \(\delta\) row, \(h_*=(1-\Delta R)^{-1}\).
* In the two estimates \(u_2,u_m\) on the complementary \(U\)
  replace .75 by .674. The squared norm bound telescopes to
  \[
    \sum_{i\ge2}\frac{2i+1}{(i(i+1)-2)^2}
       =\frac13\sum_{i\ge2}\left((i-1)^{-2}-(i+2)^{-2}\right)
       =49/108<.674^2 .
  \]
  In the constant projection use
  \(\left|\langle(4\sqrt d/\pi)\eta\rangle\right|
  =|h_{12}|/5<.00331\) from [the exact coefficients](verify_basis_moments.py).
  The derivative factors at the two adjacent Legendre modes are
  \(\sqrt{132}/24\) and \(\sqrt{182}/26\), both below .55.
  The disk for \(\xi=b(\lambda-2+2\delta)/\alpha\) still has real
  center strictly between 0 and 3 and radius less than the distance
  to either boundary.

The [chart function](odd_extend_bounds.py) checks all strict
inclusions with these substitutions at \(l=12\). In particular
\[
                |\Gamma|<111 R^2,\qquad
                \Gamma=\kappa/b=\log(K/K_9)/b^2 .
\]
Hence the same holomorphic fixed-point and analytic continuation
argument gives a unique solution of the projected problem in this
ball for each parameter, giving genuine completed profiles for
real parameters.

## 2. Capture of every competitor

[The global estimate](NINE_BOUND.md) gives
\(\sigma<.014\) and \(\sqrt{s^2+Z^2}<.0128\) at the levels in the
theorem. To prove that the entire profile lies in the uniqueness ball
it suffices to use \(\sigma\le s_0=.015\). We give the changes to
[order-eleven capture](ELEVEN_CAPTURE.md). The mean bound on \(e^2\)
now has coefficient \(2.675\), the flux constant is \(5.055\), and
the bounds in (2) of [the earlier mean analysis](ELEVEN_BOUND.md)
still hold.

The Green kernel and phase comparison give
\[
 |Q/(bA)-1|,\ |\delta|<.94\sigma,\qquad
 Q/(bA),h>.985,\qquad .97<t<1/.97 .
\]
With \(A_0=\sqrt{2.675+.94^2+2\cdot.94s_0}/.985\), the two-ended
factor \(A_0/.97^{3/2}<2.04\). Consequently
\[
 \|g\|_\infty<1.7\sigma,\quad
 \|g/\sqrt d\|_2<1.2\sigma,\quad
 \|F\|_2<1.61\sigma,\quad \|V\|_2<11.6\sigma<7.57R .
\]
The mode index identifies the genuine eigenvalue with the root of
§1. Using \(11.6\sigma\) in the shift estimate gives
\(|\tau|\le1.397\cdot11.6\sigma/(1-11.6s_0\cdot.605/.95)\), hence
\(\lambda|\delta|<20\sigma\).

For \(M=\max(\|f\|_\infty,\|v\|_\infty,\|j\|_\infty)\), each flux
remainder has mass on either half at most \(12b^2\sigma^2\) and
supremum at most \(10\exp M\). The rearrangement in
[the endpoint estimate](ELEVEN_CAPTURE.md#2-uniform-control-of-the-exponential-remainders)
gives a contribution at most
\[
 \frac{12b\sigma^2}{.985}
 \left(1+\log\frac{2}{b^2\sigma^2}+M\right)
             <(.072+.004M)\sigma .
\]
Here \(u(1+\log(2/u^2))\) is increasing through \(u=bs_0\) and
\(2/(bs_0)^2<e^{17}\). The linear parts have \(L^2_x\) norms bounded
by \(6.46b\sigma,\ 14.6b^2\sigma\). Including the means and using
\(|k|\le7.5b^2\sigma^2\) gives
\[
 \|f\|_\infty\le(19+.004M)\sigma,\quad
 \|u\|_\infty\le(1.2+.004M)\sigma,\quad M\le(60+.020M)\sigma .
\]
Thus \(M<.91,\ \|f\|_\infty<.29,\ 1+e>.71\). For \(|y|\le.91\)
Taylor's cubic lower bound and geometric upper bound give
\(.34 y^2\le R_u(y)\le.72 y^2\). The entropy comparison uses
\(3f^2+2v^2+(j-k)^2=30(f-2u/5)^2+1.2u^2\) as before. It yields
\[
 \|v_s\|_2<3.4\sigma,\quad \|j_s\|_2<4.8\sigma,\quad
 \|U\|_{2,x}<4.3\sigma,\quad \|U\|_2<4.4\sigma .
\]
Integrating the second flux and applying the first flux energy
estimate respectively gives
\(\|\sqrt d\,U_\theta\|_\infty<10\sigma,\ \|F_\theta\|_2<19\sigma\).

Put \(M_0=\max(\sigma,\|F\|_\infty,\|U\|_\infty)\).
Then \(\|v_s\|_\infty\le4M_0,\ \|j_s\|_\infty\le5.01M_0\).
The quadratic remainders in (8) of the finite proof obey
\(\|B/h\|_2\le29\sigma M_0,\ \|N/h\|_2\le15\sigma M_0\). Thus
\[
 \|D\|_2\le29\sigma M_0+14\sigma^2,\qquad
 \|J\|_2\le15\sigma M_0+66\sigma^2 .
\]
The complementary inverses and the norms of the retained projections
give
\[
 \|U\|_\infty\le8.8\sigma+.75\|D\|_2,\qquad
 \|F\|_\infty\le1.61\sqrt{29}\sigma+.48\|D\|_2+.38\|J\|_2 .
\]
Indeed \(1.3/\sqrt{12}<.38\) and
\(.41(.75+5/154+.38)<.48\). Therefore
\(M_0\le9\sigma+22\sigma M_0+32\sigma^2<15\sigma\), with the last
bound obtained by moving the term in \(M_0\) to the left first.
All input norms are now strictly inside the ball in §1. Consequently
every candidate above the cutoff is in the chart. On the real
parameter circle of radius .014 every point has \(K<L_9\) by
the global radius bound.

## 3. Curvature, slope counts and gain

Use the [degree-by-degree argument](ODD_EXTEND.md#6-hessian-and-transition-counts)
with majorant \(115R^2\). The [bivariate recurrence](odd_extend_jets.py)
through degree 19 bounds the variation of the Hessian from its value
at zero by .66 in operator norm on radius .014, including its full
analytic tail. The exact quadratic part is diagonal, and the
calculation gives
\[
  8.48I<-D^2\Gamma<33.15I,\quad
  -D^2\Gamma>\operatorname{diag}(8,31),\qquad
  \Gamma_s(0)=0,\quad 0<\Gamma_Z(0)<.061.
\]
There is one interior maximum by strict concavity and the boundary
inequality. It lies at \(s=0,\ Z>0\) by reflection and the positive
derivative. This identifies the earlier [local peak](ODD_PEAKS.md)
\(C_9>K_9\) with \(M_9\). The [affine intersection argument](ODD_EXTEND.md#angular-levels)
gives one open arc per sign below \(K_9\) down to \(L_9\), one negative
open arc at \(K_9\), one negative circle strictly between \(K_9\) and
\(M_9\), a single negative point at \(M_9\), and nothing above.

For \(\Gamma\ge-10^{-9}\), the diagonal inequality gives
\[
 4(s^2+Z^2)\le\Gamma_Z(0)Z-11.5 Z^2+10^{-9}
         \le .061^2/46+10^{-9}<4(.0049)^2 .
\]
On this smaller disk the [ratio calculation](ODD_EXTEND.md#ratio-levels)
gives Hessian norm below 15 and gradient norm above one. Since
\(35\cdot.0098\cdot15<8\) the normal of each oval turns faster than
the ratio gradient. This gives the two nondegenerate extrema and the
signed counts in the second table.

Finally use [the axial formula](ODD_EXTEND.md#7-certified-odd-maxima-and-replay)
with \(R=.030,\ \rho_l=.014\) and 115 in place of 100 for both
Cauchy errors. The smaller radius bound ensures the maximum lies
strictly inside the search interval. Degree five suffices for
the stated gain. Higher degrees converge to the exact endpoint.

## Replay

~~~sh
python3 -B nine_bound.py
python3 -B nine_peak.py
python3 -B odd_maximum.py 9 --degree 21
~~~

[The real and complex chart checks](nine_peak.py) use rational
arithmetic and python-flint. See the [confinement replay](nine_bound_replay.txt)
and [chart replay](nine_peak_replay.txt). These estimates are
computer-assisted and outside Lean.
