# Detachment tests using the oscillation of the warp alone

Use the ordered regular profiles on \([0,1]\) with \(\Lambda=-1,c=1\).
Let \(n\) be the order, \(b=10/[3(n+3)(n+4)-8]\),
\(m=(1-b)/3,\ \omega=\max G-\min G\). No derivative or angular
bound is imposed on the first result.

* On every **compact** detached component some profile satisfies
  \(\omega>b^2/k\), with \(k\) given below. This applies in particular
  to every detached component through order eleven by [compactness at
  these orders](CONNECTIVITY.md#1-which-low-orders-are-settled-near-zero).
* Suppose all profiles at \(K\ge K_n e^{-w_n}\) belong to components
  whose closures meet Kerr. Then **every profile** on any detached
  component at this order satisfies
  \(\omega>\min(10^{-6}b,w_n/(23b))\).
  Use any proved global width in [the upper intervals](FINITE_PROGRESS.md).
  A width proved only on an attached disk is insufficient. For example,
  the [global width at order three](THREE_GLOBAL.md) of \(10^{-4}b^2\) gives
  \(\omega>10^{-6}b\) there.

| Order | 0 | 1 | 2 | 3–4 | 5–7 | 8–19 | ≥20 |
|---|---:|---:|---:|---:|---:|---:|---:|
| \(k\) | 17 | 13 | 10 | 9 | 8 | 7 | 6 |
| \(\tau\) used in the proof | .29 | .23 | .18 | .18 | .18 | .16 | .14 |

At order one the [variance test](ONE_ATTACHMENT.md) gives the stronger
bound \(\omega>.0088\) at every point of any detached component.
The tests still allow components that leave these neighborhoods.
The proof uses analysis outside Lean. The [rational check](verify_warp_amplitude.py)
runs with Python 3 and assertions enabled.

## 1. Derivatives from amplitude

Under either \(\omega\le b^2/k\) or \(\omega\le10^{-6}b\),
[warp crossing](WARP_CROSSING.md) gives \(|G-m|\le\omega\), hence
\(.2<G<1/3,\ \max G/\min G<1.04\). In particular
\(-.8<Q''=6G-2<0\). We prove
\[
         A=\|QG''\|_\infty\le6\omega,\qquad
         \|\sqrt Q G'\|_\infty\le(11/3)\omega.                 \tag{1}
\]

Choose an interior maximizer \(x_0\) of \(|QG''|\), nonzero by
non-affineness. Reverse the axes if needed to have
\(R=Q'(x_0)\ge0\). Put \(Q_0=Q(x_0)\).
For \(R>0\), the equation \((Q^3G'''/G)'=-10Q^2G''\) gives
\[
 R A/Q_0=Q_0|G'''(x_0)|
 \le10G(x_0)A Q_0^{-2}\int_0^{x_0} Q
 \le5G(x_0)A/R .
\]
The last integral is bounded by the area under the tangent from
its zero to \(x_0\). Thus \(r=R/\sqrt{Q_0}\le1.3\) in all cases.

Set \(x=x_0+\sqrt{Q_0}\,y,\ q=Q/Q_0,\ U=G''(x)/G''(x_0)\).
On \(|y|\le h=.63\),
\(0<1+ry-.4y^2\le q\le1+ry\).
The interval is available since the lower bound excludes an axis.
We have \(|qU|\le1,\ U(0)=1,\ U_y(0)=-r\) and
\((q^3 U_y/G)_y=-10q^2 U\).
Integrate once in either direction. For \(0\le s\le h\) the derivatives
of \(U(s),U(-s)\) with respect to \(s\) are at least \(-p,-d\)
respectively, where
\[
 p=\frac{1.04r+(10/3)s(1+rs/2)}{(1+rs-.4s^2)^3},\qquad
 d=\frac{[(10/3)s(1-rs/2)-.96r]_+}{(1-rs-.4s^2)^3}.
\]
Indeed the flux starts with the term \(-r/G(x_0)\), and the
integrand has magnitude at most \(10q\). In the second direction
the initial contribution is positive, giving the positive part above.

Integrating twice more against the symmetric tent gives
\[
  2\omega\ge |G(x_0+h\sqrt{Q_0})+G(x_0-h\sqrt{Q_0})-2G(x_0)|
 \ge A\left[h^2-\int_0^h (h-s)^2(p+d)/2\,ds\right]> A/3 .
\]
The verifier splits \([0,1.3]\) and \([0,h]\) into 48 equal parts
each, bounds each numerator above and denominator below on every
rectangle, and integrates the quadratic weight exactly.
For the first derivative start at any interior point instead, with
the direction chosen to have nonnegative initial slope of \(Q\).
On \(0\le y\le1/2\), \(q\ge.9\). Taylor's formula gives
\(\sqrt{Q_0}|G'(x_0)|\le2\omega+A/(4\cdot.9)\), proving (1).

## 2. Compact components

Assume \(\omega\le b^2/k\). Use the variables, equations (2) and
weighted norms of [the fixed-slope test](WARP_CROSSING.md#3-coercivity).
For each row let \(B\) be \(b\) at its first order,
\(t\ge\sqrt B\) rounded up, \(g=(1-B)/3-B^2/k,\ r_*=2-6B/k\).
Thus \(-Q''\ge b r_*\), and (1) gives
\[
 |F|\le f b\sqrt{bQ},\quad |C|\le c b^2 Q,\qquad
 f=11t/(3gk),\quad c=6/(gk).
\]
The gap of the actual mode from every other eigenvalue is
at least \(\sqrt b\,\Delta\). For the zero row use
\(\Delta=4.78-10t(13/7)/k\), for all others use
\(\Delta=3.46-10t/k\). Indeed the neighbor estimates of the
[warp comparison](WARP_CROSSING.md#1-an-exact-spectral-comparison)
give, after division by \(\sqrt b\), lower bounds
\(2(n+4)\sqrt b-10t(13/7)/k\) and
\(2(n+3)\sqrt b-10t/k\) respectively. For the upper neighbor
one can use the actual \(\sqrt b\) instead of \(t\) in the error.
Use \(2(n+3)\sqrt b>\sqrt{12}\) and
\(2\ge(10/k)(13/7-1)\). At zero only the upper neighbor occurs.
The gap and orthogonality therefore give \(Y\le y D,\ Z\le zD\)
where \(y=1/\Delta,\ z^2=ty+P y^2\), with \(P=10/3\)
except in the zero row where \(P=28[(1-B)/3+B^2/k]-6\).
Here \(P\) bounds \(28G-6\), as required by the test for \(Z\).

Use the combined norm
\[
 H_*=\|\sqrt{Q/b}\,(w'+2Q'w/Q)\|,\qquad
 H_*^2=E^2-2\int Q^2(Q''/b)w^2,\qquad
 S\le aH_*,\quad a=(2r_*)^{-1/2}.
\]
This identity follows by parts. Multiply the last equation's test
by \(\tau\). Its diagonal contributes at least \(\tau H_*^2\).
The terms \(Fw'+F'w\) together integrate against \(Q^2w\)
to \(-\int Q^2 F w(w'+2Q'w/Q)\). In the mixed terms the same
combination occurs with coefficients \(2Fv\) and \(3Cy\),
where here \(y\) in \(Cy\) is the Jacobi function.
Thus the main form minus the absolute error is bounded below by
\[
 D^2+\tau H_*^2+2r_* V^2-2aH_*V
 -f[BVD+\tau(BaH_*^2+aH_*D+2H_*V)]
 -c[BVzD+\tau(azDH_*+3yDH_*)].
\]
This is positive definite in \(D,H_*,V\). The rational check rounds
\(a,z,t\) upward and verifies the leading minors in each row.
Therefore the fixed-slope, fixed-\(K\) field is trivial. The
[support argument](INTERIOR_SUPPORT.md#6-an-unconditional-regular-variation-fixing-both-slopes)
forces such a field somewhere on every compact detached component.

## 3. From amplitude to the angular constant

Assume \(\omega\le10^{-6} b\). In addition to (1),
\(\|Q'G'\|_\infty\le10\omega\). To see this work on the side
\(Q'\ge0\), reversing if needed, and put \(a=Q'(0)\).
On \(0\le x\le a/4\) we have \(.9ax\le Q\le ax\).
For \(M=\sup_{[0,a/4]} |G''|\), integrating the mode gives
\(|G'''|\le(10/9)M/(.9^3 a)\).
Comparing to \(G''(a/4)\) in (1) gives
\(a^2 M\le 6\omega/[.225(1-10/(36\cdot.9^3))]<44\omega\).
Comparison to the secant on that interval gives
\(a|G'|\le4\omega+a^2 M/8\).
Further in, \(Q'\ge0\) implies \(Q\ge.225a^2\) and \(Q'\le a\),
so (1) suffices.

Write \(\alpha=2-2m,\ \beta=2-4m,\ L=P/G,\ J=K/(G^3 L^2)\).
Now \(G>.21\), so
\[
 L=2-2G+Q'G'/G+QG''/G-Q(G'/G)^2,\qquad |L-\alpha|\le80\omega.
\]
For \(f=\log(G/m),\ v=\log(L/\alpha),\ j=\log(J/\beta)\),
we have \(|f|\le5\omega,\ |v|\le61\omega,\ |j|\le281\omega\).
For the last bound use \(|\bar J/\beta-1|\le6\omega\) by
the fluxes, then compare with a point where \(J=\bar J\) using
\(3f+2v+j=\log(K/K_n)\).
Put \(D(u)=e^u-1-u\). The [mean identity](FIVE_JACOBI.md)
gives
\[
 \log(K/K_n)=3bc_b(\bar G/m-1)-\overline{3D(f)+2D(v)+D(j)},
 \qquad c_b=(4b+5)/((2+b)(1+2b)).
\]
Here \(3c_b/m\le22.5\) since \(7-15b-10b^2>0\).
The geometric remainder bound \(D(u)\le u^2/(2(1-|u|/3))\)
gives a total error below \(50000\omega^2\).
Thus \(|\log(K/K_n)|<23b\omega\), proving the second assertion.
