# No maxima of the modified comparison near the upper angular bound

**Theorem.** Fix any \(\lambda>0,\ c>0\). There is a single
\(K_0< K_*=32/729\) such that, for **every order**, no non-affine
interior local maximum of
\[
  J=\log K-\lambda\log K_{\rm aff}-c\log(h(1-h))
   =\log K-\lambda\log K_{\rm aff}+c\,L(r),\qquad
  L(r)=2\log(2\cosh(r/2)),\quad r=\log\frac h{1-h},
\]
occurs at \(K\ge K_0\). This includes \(J=3F_1/2\) for the
[modified comparison](hessian_tilt.md). The assertion is about
a maximum on the full surface, with \(K\) allowed to vary.
This is a written proof with an existential cutoff. The earlier
[explicit interval](hessian_symmetry.md#tilt-curvature-across-the-upper-angular-region)
continues to give a numerical bound in a smaller regime.

The key is that the slope term has increasing first derivative,
whereas the same-slope Kerr value is stationary to first order
in **both** small slopes at the upper bound. In the long two-sided
regime the slope ratio can move slowly. Its square speed still
dominates the Kerr error.

## 1. Uniform size of the Kerr correction

Normalize the sum of the inward slopes to one and denote the volume
length by \(\ell\). Set \(s=1/\ell,\ m=(2-s)/6,\ z=s(1-2h)/2\).
The regular analytic expression
\[
 K_{\rm aff}=8m(m^2-z^2)(1-2m)((1-m)^2-z^2)
\]
has value \(K_*\) and zero gradient at \(s=z=0\).
Thus on any uniform complex parameter disk with \(|s|,|z|\le C e\),
where \(e\to0\), one has
\[
       \log(K_{\rm aff}/K_*)=O(e^2)                         \tag{1}
\]
through two parameter derivatives on a smaller disk, by Taylor
expansion and Cauchy's estimates. Here the logarithm is local near
one. This estimate never divides by the smaller of the two slopes.

Suppose there were local maxima with \(K\to K_*\). Necessarily
\(n\to\infty\). Use the [upper strip alternatives](../../../EXTREMAL_SLOPES.md#5-all-orders-sufficiently-near-the-upper-bound).
Write
\[
 b=\frac{10}{3(n+3)(n+4)-8},\quad
 \tau=b^{-2}\log(K_*/K),\quad
 \delta^2=3M-1,\quad K=8M^3(1-M)^2(1-2M),\quad M>1/3.
\]
By the [maximum asymptotic](../../../HIGH_ORDERS.md),
\(b^{-2}\log(K_*/M_n)\to15/4\), where \(M_n\) is the maximum
angular constant. Thus any bounded limiting deficit is at least
\(15/4\), including the case of a single point at \(M_n\).
Here \(\delta\) is the small parameter called \(\gamma\) in the
upper strip proofs. Reflection lets us take \(r\ge0\).
All paths below are local paths on the exact surface through the
profile. A non-affine point has a non-affine neighborhood even if
a limit of the profiles is affine.

## 2. Bounded scaled deficit

For \(\tau\to15/4\) the points lie in the [smallest circle
chart](../../../EXTREMAL_SLOPES.md#the-smallest-circles).
There \((r,Z)\) are uniform analytic coordinates and
\(\log(K/K_n)=O(b^2)\) on the fixed complex neighborhood, with
\(K_n=K_{\rm hom}((1-b)/3)\). In this chart and the bounded
deficit charts below, the inward slopes on the interval \([-1,1]\)
are \(2b(1+a)j(\pm1)\) by \(Q=b(1+a)(1-y^2)j^2,\ j=dx/dy\).
The [phase estimates](../../../PHASE_COORDINATES.md) bound the
factors \(1+a,j(\pm1)\). Thus \(s\), half the sum of those slopes,
and \(z\), a quarter of their difference, are \(O(b)\).
By (1) the second derivative of \(J\) in \(r\) tends to \(c/2>0\).

For \(\tau\to\tau_0\in(15/4,\infty)\) use the [bounded deficit
charts](../../../BOUNDED_DEFICIT.md#4-uniform-continuation-of-the-limiting-circle).
The same bounds follow from the uniform estimates for
\(p=\log j\) and \(a\). The log ratio converges through two
derivatives in the local circle coordinate to the limiting ratio,
whose only critical points are the two affine vertices. At a
nonvertex the limiting derivative is nonzero by the
[Jacobi argument](../../../EXTREMAL_SLOPES.md#a-monotonicity-property-of-the-limiting-jacobi-equation).
Stationarity along that fixed-\(K\) circle forces \(L'(r)\to0\)
by (1), hence \(r\to0\). The second derivative in the same
coordinate tends to \(c/2\) times the square of the limiting ratio
derivative, strictly positive.

At a limiting affine vertex use \(\tau\) as the second free variable,
holding the signed amplitude coordinate centered at the affine
profile fixed. The [bounded deficit monotonicity proof](../../../EXTREMAL_SLOPES.md#proof-of-monotonicity-at-bounded-scaled-deficit)
gives uniform holomorphic control with this variable free.
At zero centered amplitude the ratio tends to
\(\log((1+\zeta)/(1-\zeta))>0\) at the positive vertex.
Its \(\tau\) derivative is strictly positive in the limit by
the same proof, using the tilted affine level formula.
Indeed the centered affine point and the nearby ratio maximum
have coordinates differing by \(o(1)\), and the ratio derivative
in the amplitude vanishes at the latter. Bounded mixed derivatives
therefore give the same limit for the partial \(\tau\) derivatives
at our points. Since \((\log K)_\tau=-b^2\), (1) now gives
\(J_\tau>0\) eventually, excluding stationarity.

## 3. The volume estimate on a long interval

It remains to take \(n\delta\to\infty\), equivalent to
\(\tau\to\infty\). In scaled time \(t=\delta\,s_{\rm proper}\),
put \(q=\delta\sqrt Q,\ R=2q'/q\). In the unit-sum normalization
\[
                    \delta^2\ell=\int q\,dt.                 \tag{2}
\]
We justify (1) with \(e=\delta^2\) on the local disks used below.
It suffices that (2) have a bounded holomorphic extension and a
uniformly positive lower bound at the real base point. The
reciprocal is then uniformly bounded on a smaller disk by Cauchy
estimates. Also \(h\) is bounded on these disks as detailed below.

On the two fixed end pieces use inward slope one separately.
Their \(q\) and its integral are bounded on the parameter disks
by the [end estimates](../../../NEAR_EXTREMAL_LIMIT.md#the-limit-and-its-regularity-in-the-axis-parameters).
The limiting \(q\)'s are positive off the axes on these fixed
pieces. In particular the \(q\)'s at the cuts stay away from zero.
In (2) weight the pieces by \(1-h,h\), respectively. At the real
base point the right weight is at least \(1/2\), proving the
required lower bound. When varying \(\delta=d\chi\) below the end
times are held fixed in \(d\,s_{\rm proper}\), so the scaled
integrals acquire only bounded powers of \(\chi\).

On each long segment oriented toward a terminal end, write \(T\)
for its duration and \(q_e\) for the value at its terminal cut
in the unit-sum normalization. In the one-sided case
\[
 q(t)=q_e\exp\left(t-T-\tfrac12\int_t^T(R-2)\right).
\]
On either wing of the two-sided case replace \(\exp(t-T)\) by
\(\cosh t/\cosh T\) and \(2\) by \(2\tanh t\) in the integral.
The [long interval estimates](../../../NEAR_EXTREMAL.md#the-two-boundary-problems)
bound the integral in the exponential uniformly on every
subsegment by the integrable weights. In the complex length
variation of the one-sided case the same estimate is proved in
[the varying-frequency argument](../../../EXTREMAL_SLOPES.md#proof-of-monotonicity-in-the-long-regime).
The integral of \(|q|\,|dt|\) is bounded by a constant times
\(|q_e|\) since both prefactors are \(O(\exp(\Re(t-T)))\)
on \(t=uT,\ 0\le u\le1,\ |T|\lesssim\Re T\).
This proves the upper bound in (2) once the slope weights are
bounded.

## 4. One or two long sides

In the [one-sided case](../../../EXTREMAL_SLOPES.md#1-one-long-side)
the left end tends to a point of the open oval and the right end
to the double end. Set \(\omega=\sqrt{25-35M}/2\) and
\(a_n=\pi(n+1)\delta/\omega\). At fixed \(K\), \(r-a_n\) has a
uniformly bounded holomorphic extension in the local arc
coordinate. Thus \(h=(1+\exp(-r))^{-1}\to1\) there, and (1)
applies by Section 3. The limiting derivative of the offset is
nonzero except at the affine vertex. Since \(L'(r)\to1\),
stationarity is impossible away from that vertex.

Near the vertex vary \(\delta=d\chi\) at fixed tangential
coordinate, where \(d\) is the real base value and \(\chi\) lies
in a fixed small disk about one. The [phase length construction](../../../EXTREMAL_SLOPES.md#proof-of-monotonicity-in-the-long-regime)
bounds the holomorphic offset \(r-a_n\) on that disk. In particular
\(\Re a_n\gtrsim nd\to\infty\), so the slope weights stay bounded
and (1) holds with \(e=d^2\). At \(\chi=1\),
\[
 r_\chi=\pi(n+1)d\,\partial_d(d/\omega)+O(1)\to+\infty,\qquad
 (\log K)_\chi=O(d^4).
\]
This gives \(J_\chi>0\) eventually.

In the two-sided case use the central angle \(\theta\) at fixed
\(K\). The [two-wing charts](../../../NEAR_EXTREMAL.md#local-coordinates)
extend on uniform smaller complex disks in \(\theta\). Indeed
the two phase residuals with their integer constants removed and
the scalar residual divided by \(\epsilon^2\) there are uniformly
holomorphic and bounded in the scaled variables, with uniformly
invertible solved differential. The lengths are
\(T_i=T_i^0+\delta v_i\) with bounded \(v_i\). By the [end slope
formula (10)](../../../EXTREMAL_SLOPES.md#3-first-derivatives-of-the-matching-data),
\(r-(T_R^0-T_L^0)\) is bounded holomorphically. Shrink the disk
to have \(|\Im r|<1\) by Cauchy bounds. This bounds both slope
weights, giving (1), and \(r_{\theta\theta}=O(1)\). The
[angle derivative (11)](../../../EXTREMAL_SLOPES.md#4-monotonicity-on-the-two-sided-charts)
gives \(r_\theta=-2\delta/\omega+o(\delta)\). Thus
\[
 J_\theta=0\ \Longrightarrow\ L'(r)=O(\delta^3)
 \ \Longrightarrow\ r=O(\delta^3).
\]
At such a point,
\[
 J_{\theta\theta}
   =c\,L''(r)r_\theta^2+c\,L'(r)r_{\theta\theta}+O(\delta^4)
   =\frac{2c}{\omega^2}\delta^2+o(\delta^2)>0 .
\]
This contradicts local maximality. The alternatives exhaust every
sequence approaching the upper bound, proving the theorem.

Together with the [fixed compact bands](hessian_tilt.md#3-a-compact-angular-band),
this shows that **any sequence of local maxima of unbounded orders
has \(K\to0\)** as the order tends to infinity. No numerical
threshold or conclusion for the remaining finite orders follows.
