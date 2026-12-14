# Counts at prescribed slope throughout the larger high-order interval

Use ordered axes, \(\Lambda=-1, c=1\), \(l=n+3\),
\(b=10/(3l(l+1)-8)\), \(m=(1-b)/3\) and
\(K_n=8m^3(1-m)^2(1-2m)\).

**Theorem.** For all \(n\ge197\) the [signed counts at prescribed
slope ratio](PHASE_COUNTS.md#counts-when-the-slope-ratio-is-also-prescribed)
hold throughout
\[
                   K\ge K_n\exp(-10^{-5}b^2).
\]
This multiplies the certified logarithmic width for slope counts
by \(10^7\). It includes all the regular ovals in the
[angular overlap theorem](THRESHOLD_OVERLAP.md).

Only one directional curvature estimate is needed at each possible
extremum. This avoids requiring convexity of the large ovals.
Use the coordinates \((s,Z)\) of the [phase chart](PHASE_CHART.md)
and the two real functions
\[
 \Gamma=\log(K/K_n)/b^2,\qquad J=\log(k_R/k_L).
\]
The complex radius is \(R=.005\). By the overlap theorem every
candidate has radius less than \(r=.0022\) and every regular
completed level under consideration is a smooth simple closed curve.

## 1. A second derivative estimate away from the center

Let \(F\) be holomorphic and bounded by \(M R^2\) on the complex
ball of radius \(R\). At a real point \(y\) with \(\|y\|\le r\)
and for a real unit vector \(v\), put \(p=y\cdot v\),
\(a=y-pv\), \(d=\sqrt{R^2-\|a\|^2}\). In the line
\(a+zv\) consider the disk map
\[
        z(\xi)=d\,\frac{p/d+\xi}{1+(p/d)\xi},\qquad |\xi|<1 .
\]
It takes 0 to \(p\) and has linear and quadratic coefficients
\(D=(d^2-p^2)/d\) and \(-pD/d\).
The first two nonconstant coefficients of \(F(a+z(\xi)v)\) have
modulus at most \(MR^2\) by Cauchy's estimate. Eliminating the
first derivative gives
\[
 |D^2 F(y)[v,v]|\le
 \frac{2 M R^2(1+|p|/d)}{D^2}
 \le M\frac{2(1+x)}{(1-x^2)^2},\qquad x=r/R=.44 .
\]
Here \(d^2-p^2=R^2-\|y\|^2\) and \(|p|/d\le x\).

Apply this to \(F=\Gamma-Q_2\), using the
[quadratic approximation](THRESHOLD_OVERLAP.md#4-a-holomorphic-estimate-modulo-quadratic-polynomials)
with \(M=3\). The bound is below 13.3 and is at most 6 at zero.
The Hessian of \(Q_2\) is constant. Thus the real symmetric Hessian
of \(\Gamma\) varies by less than 19.3 from the origin. Since
\(|\Gamma|\le70R^2\), its central Hessian has norm at most 140.
Its central gradient has norm below .000062 by the
[linear coefficient bound](THRESHOLD_OVERLAP.md#5-radial-transversality-and-topology).
In particular \(\|\nabla\Gamma\|<.353\) on the real disk.

For \(J\) subtract the linear function \(-2(1-b)s/\sqrt3\).
The [slope estimate](PHASE_COUNTS.md#curvature-estimate-for-the-log-ratio)
bounds this remainder by \(4.1R^2\) and it vanishes to order two.
Hence
\[
 \|D^2J\|<18.2,\qquad
 \|\nabla J-\nabla J(0)\|\le18.2 r,\qquad
 \|\nabla J\|>1.1.
\]
If \(v\perp\nabla J\) then \(|v_s|<.04\), since
\(\|\nabla J(0)\|>1.15\) and this gradient is entirely in the
\(s\) direction.

## 2. Directional curvature and two extrema

Retain the degree-\(l\) term separately in the
[central quadratic estimate](PHASE_CHART.md#5-uniform-strict-concavity-on-the-captured-disk),
which [applies at both parities](PHASE_BELOW.md).
In direction \(v\) the linear coefficients of the three flux
variables in that mode are \(v_Z,-3v_Z,3v_Z\), since the
degree-\(l\) coefficient of the first variation of \(U\) is zero.
The entropy quadratic therefore contributes at least
\((3+2\cdot9+9)v_Z^2/2=15v_Z^2\), with other orthogonal terms
nonnegative. Using the same upper bound .055 on the second mean
coefficient gives
\[
 -D^2\Gamma(0)[v,v]\ge30v_Z^2-2(7.51)(.055).
\]
Consequently, whenever \(v\perp\nabla J(y)\),
\[
     -D^2\Gamma(y)[v,v]>
      30(1-.04^2)-2(7.51)(.055)-19.3>9.8.
\]

Orient a regular oval counterclockwise and let its exterior normal
be \(-\nabla\Gamma/\|\nabla\Gamma\|\). At any alignment or
anti-alignment with \(\nabla J\), the unit tangent \(v\) is
orthogonal to \(\nabla J\). At that point the angular speed of
the exterior normal in arclength is
\[
    -D^2\Gamma[v,v]/\|\nabla\Gamma\|
       >9.8/.353>18.2/1.1 .
\]
The last quantity bounds the absolute angular speed of \(\nabla J\).

The relative angle has degree one. Indeed the exterior normal has
degree one on the small ovals at the nondegenerate maximum, and
this degree persists along the smooth family of regular ovals
given by the overlap theorem. The slope gradient is nonvanishing on
the whole parameter disk, so has degree zero. Each crossing of
relative angle zero or \(\pi\) has strictly positive derivative,
so each value occurs exactly once, transversely. These are exactly
the two simple extrema of \(J\). Reflection negates \(J\), and
[the transverse signs at the affine marks](AFFINE_SIGN.md#5-exact-signed-counts-throughout-the-upper-strip)
give the original table, including the equality cases.

The [exact margin check](overlap_slope.py) runs with
`python3 -B overlap_slope.py`. See [its replay](overlap_slope_replay.txt).
[Lean](LEAN_PROJECTION.md#10-high-order-slope-counts) verifies the
disk estimates, curvature deductions and crossing count given the
chart comparisons and a degree-one lift. Constructing those inputs
and deriving the global geometric counts remain outside Lean.
No conclusion about much lower angular levels follows from this interval.
