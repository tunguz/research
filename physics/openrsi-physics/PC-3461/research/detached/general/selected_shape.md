# The shape of the selected moment coordinate at high orders

In the negative cosmological constant problem write
\[
       F=\max(|c_L|,|c_R|),\qquad r=\log(k_R/k_L),
       \qquad a_n=(n+1)\pi\gamma/\omega .
\]
Here \(c_i=(h_f(U_i,K)-h_i)/(U_A(K)-U_i)\) is the
[axis coordinate](moment_obstruction.md#1-two-necessary-equations-with-an-adaptive-choice-of-axis).
It is smooth at a finite affine resonance and zero there.
On a non-affine profile both absolute values are strictly positive.
Write \(T=\log K\) and \(d=\pi\gamma/\omega\).

**Theorem.** Fix any closed interval of positive \(K\) strictly
inside \((0,32/729)\). For all sufficiently large orders, at
every level in this interval, on **each** ordered sign arc between
the two affine marks, the following hold.

* There is exactly one point with \(|c_L|=|c_R|\). The crossing
  is transverse, at \(r=o(1)\). For odd orders it is exactly at
  \(r=0\). This is the only interior local minimum of \(F\), and
  its value is comparable to \(e^{-a_n/2}\).
* Between each mark and this minimum there is one nondegenerate
  maximum, of size comparable to \(e^{a_n/2}\). Elsewhere between
  these three points and the two marks, \(F\) is strictly monotone.
  Both peak heights decrease strictly with \(K\). Each has
  logarithmic derivative with respect to \(T\) equal to
  \((n+1)d'(T)/2+O(1)\).
* In particular any prescribed **fixed** positive value of \(F\)
  occurs exactly four times per sign for all sufficiently large
  orders, uniformly on the band. More generally, if \(m_F\)
  is the minimum at the crossing and \(P_1,P_2\) are the peak
  heights, each side contributes one hit for \(0<f\le P_i\)
  on its outer segment, and one for \(m_F<f<P_i\) on its inner
  segment. Add one common hit for \(f=m_F\).

The [order-four interval check](equal_switch.md#a-distinct-switch-for-the-modified-moment-coordinate)
gives a finite example of a transverse switch and a strict minimum.
These are counts for the selected coordinate \(F\). They do not
count solutions at prescribed slope ratio. All asymptotic thresholds
here are existential. The argument also gives a way to use just
**minima** for testing detachment at a fixed finite order.

## 1. Only one switch

We use the estimates in [the modified moment proof, §3](moment_obstruction.md#3-the-adaptive-obstruction-at-high-orders)
and its notation for the central angles. A switch is impossible
in either extreme \(|r|=a_n+O(1)\), by the strict exponential
comparison of the two \(c_i\) there, including close to an
affine mark. In the remaining sequential regime
\(a_n-|r|\to\infty\), put \(z=E_R/E_L,\ b=\rho\sin 2t\) and
\(d_0=\sqrt{1-\rho^2}/k,\ k=\omega/\gamma\). We have
\[
 \log\frac{c_L^2}{c_R^2}
      =r+\log\frac{1+b}{1-b}+o(1),\qquad
             \frac{dr}{dt}=-\frac{2d_0}{1-b^2}+o(1).
\]
Indeed \(z=e^{-r}(1+o(1))\) from the terminal scale factors.
Thus every switch has \(|r|<1\) eventually by \(|\rho|<1/10\).
For \(|r|\le1\), both jet amplitudes after division by
\(e^{-a_n/2}\) are bounded above and away from zero.
The first expansion there holds with one \(t\) derivative by
[the central transfer and endpoint estimates](../../../ADS_ENDPOINTS.md#2-the-two-endpoints)
and the smooth affine factorization of each \(c_i\).
Consequently
\[
 \frac{d}{dr}\log\frac{c_L^2}{c_R^2}
       =1-\frac{2\rho\cos 2t}{d_0}+o(1)
       \ \ge\ 1-\frac2\pi+o(1)>0 .
\]
Here \(|\rho|/d_0=k/\sinh(\pi k)\le1/\pi\).
The [central ratio theorem](../../../FIXED_K_TAIL.md#existence-and-uniqueness-away-from-the-extremes)
gives precisely one regular profile per sign at each \(r\) in this
interval and places it on a path between the marks. The signs at
\(r=\pm1\) are opposite, proving unique transverse switching.

At \(r=0\) the two angle equations give
\(\psi(\theta)-\psi(-\theta)=(j_R-j_L)\pi+o(1)\).
The left side is strictly increasing with derivative bounded below
on the band. Since \(\psi(x+\pi)=\psi(x)+\pi\), it takes the
exact value on the right without the error at
\(\theta=(j_R-j_L)\pi/2\). The column rescaling defining
\(t(\theta)\) preserves both coordinate axes, so \(b=o(1)\)
there. This proves \(r=o(1)\) at the switch. For odd orders,
reflection preserves the sign and uniqueness at \(r=0\) makes
the profile symmetric, giving equality exactly there.

At the switch \(d\log |c_L|/dt<0\) by the strict estimate for the
selected amplitude in [the two-long-side case](moment_obstruction.md#both-passage-lengths-diverge).
Indeed the \(U_L\) derivative is one order smaller in \(E_L\)
than the signed mode derivative, so the logarithmic derivative
has the sign of that of its positive amplitude factor.
Since \(dr/dt<0\), \(|c_L|\) increases with \(r\) there, and
reflection gives the opposite derivative for \(|c_R|\).
This proves the strict minimum and its size.

## 2. All selected smooth stationary points are peaks

At any selected stationary point of \(|c_L|\) along the fixed
level, the [localization proof](moment_obstruction.md#only-the-right-slope-is-exponentially-larger)
puts the left axis near the upper homogeneous stable shot.
Use its equation (7), with \(w=h_f-h_L,\ \varepsilon=e^{-a_n}\):
\[
 V_n(w,T)=V_\infty(w,T)+\varepsilon b_n^*(w,T),\qquad
 V_\infty=\beta(T)w^2+O(w^3),\quad\beta>0.
\]
On a smaller neighborhood \(V_{n,ww}\to V_{\infty,ww}\)
uniformly. To justify the extra derivative, the
[uniform extreme charts](../../../TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme)
give locally bounded holomorphic extensions of the coefficient
of \(\varepsilon\) in the scalar residual on fixed smaller disks.
Cauchy bounds give uniform second derivatives in the axis data there.
The stable graph has nonzero \(V\) derivative of its residual,
uniformly on a smaller neighborhood. Twice differentiating the
implicit equation at fixed \(T\) therefore gives the asserted
convergence. In particular \(V_{n,ww}>0\) on that neighborhood.

Set \(B=V_n-wV_{n,w}\). We have \(B(0)>0,\ B'=-w V_{n,ww}\)
and \(B<0\) at either fixed sufficiently small nonzero edge for
large \(n\). Therefore \(B\) has precisely one simple zero on
each side of zero. Because \(c_L=w/V_n\), these zeros are
nondegenerate maxima of \(|c_L|\). Both are actual matched
profiles by the exact extreme chart. Both are strictly selected
by the exponential comparison of §1. This calculation is in
one neighborhood of the constant stable shot for each limiting
\(K\). Any putative two left-selected stationary points of the
same sign on a sequence of levels must tend to that very shot
after passage to a subsequence, so both would be in this single
chart. This also proves uniformity on the compact band.

At a peak
\[
 |w|\sim\sqrt{\varepsilon b_n^*(0,T)/\beta(T)},\qquad
 F\sim\frac{1}{2\sqrt{\varepsilon\,\beta(T)b_n^*(0,T)}} .
\]
Its angular derivative is the partial derivative in
[the stationary-point formula (6)](moment_obstruction.md#3-the-adaptive-obstruction-at-high-orders)
because the \(w\) derivative vanishes there. It is negative on
the band for large \(n\). Reflection gives precisely one more peak
with the right axis selected on each left sign, allowing exchange
of signs at even orders. The [high-order arc theorem](../../../FULL_PROJECTION.md#4-angular-transitions-and-the-finite-remainder)
now gives the monotonic pieces and counts stated above.

## 3. A minimum test at any given order

Even without assuming the arc theorem, take \(0<K<K_n\).
At this level the following two tests suffice to rule out any
component missing the two marks.

1. Every switch is on a path to a mark.
2. At points of strict selection, \(F\) has no local minimum on
   the fixed-level matching set. It is enough to verify the latter
   test where the first equation of [the adaptive pair](moment_obstruction.md#1-two-necessary-equations-with-an-adaptive-choice-of-axis)
   holds, including singular matches.

Indeed a component missing the marks is compact in the completed
fiber, and \(F>0\) has a minimum there. Such a minimum is local
on the matching set by the [finite graph property](../../../COMPACTNESS.md#5-global-paths-at-fixed-angular-constant).
If strict selection holds, fixed-level stationarity or vanishing
of the fixed-level matching differential implies the first
equation of the pair. A switch at the minimum would contradict
the first test. The two preceding sections verify both conditions
at high orders on compact bands without needing the arc theorem
for that exclusion. More generally, verifying them at all levels
below an established upper collar would prove signed connectivity
at the given order.

The [symbolic checks](adaptive_limits.py) cover the two derivative
identities for the switch and the peaks. This is a written argument
outside Lean. It leaves the effective
threshold and the general finite-order tests open.
