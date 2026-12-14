# An incoming test using the radial energy

Use the [canonical variables](ADS_CANONICAL.md#1-coordinates-and-criterion)
of a regular nonconstant stable half-line, with
\[
 \begin{gathered}
 1/3<m<1/2,\quad z=d^2=3m-1,\quad \Omega^2=6-8m,\quad
 h=m(1-m)/(2-m),\\
 M=-U,\quad f=\sqrt{1-hM},\quad L=(1-1.5hM)/f,\quad
 H^2=\Omega^2-zR^2/4,\\
 B=Z+dRE/2,\qquad X=U+.75zE^2,\qquad Y=p+1.5dEB,\qquad
 D_1=\delta Y+L\delta X .
 \end{gathered}
\]
The variables \(X,p\) here are canonical. In particular \(X\) is
distinct from the jet ratio used at the axis.

**Computer-assisted theorem.** Choose one row. At the cut assume
\[
  .62\le d\le d_+,\qquad M\le M_*,\qquad R\le0.
                                                               \tag{1}
\]
There is no separate restriction on \(p\) or \(E\). More generally
the last two inequalities can be replaced by
\[
          R\le.9,\qquad M+1.1\max(R,0)p\le M_* .               \tag{2}
\]

| \(d_+\) | \(M_*\) | \(l\) | \(g\) | \(K\) | \(C\) | \(A_0\) | \(b_r\) | \(\alpha\) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| .66 | .27 | .14 | .83 | 1 | .98 | 1.61 | .98 | .47 |
| .68 | .20 | .13 | .80 | .93 | .89 | 1.50 | .85 | .46 |
| .68 | .22 | .14 | .78 | .97 | .93 | 1.53 | .91 | .46 |
| .71 | .14 | .12 | .75 | .90 | .78 | 1.39 | .78 | .46 |

The last row includes all admissible \(d\ge.62\), since \(d<1/\sqrt2\).
Then the shot satisfies
\[
           -l\le w=\frac{Y-Mf+.75zLE^2}{zM}\le g.                \tag{3}
\]
For a variation at fixed \(m\), sufficient conditions for
transversality to the stable manifold are
\[
 \begin{gathered}
  D_1\ne0,\qquad |\delta X|\le K|D_1|,\qquad
  |Y\delta R|\le(A_0-b_r\sqrt M-\alpha(1+R))|D_1|,\\
  M\big(H^2(\delta E)^2+(\delta B)^2\big)\le C^2D_1^2 .
 \end{gathered}                                                 \tag{4}
\]
These tests are conditional on reaching a cut. For positive \(R\)
outside (2), [the preceding tests](HIGHER_CONE.md) remain available
under their own assumptions. This calculation is outside Lean.

## 1. Bounding the future by the energy at the cut

Write \(D(U,E)\) for the canonical potential. Use the
[radial comparison](MID_RADIAL.md#4-a-global-bound-in-canonical-coordinates)
and the [weighted potential inequality](MID_RADIAL.md#5-a-linear-rate-estimate-and-the-exact-comparison-function).
For clarity, denote their new volume coordinate by \(S\).
Set
\[
  T=e^{-hM},\qquad S=(1-T)/h,\qquad \rho=R/T,\qquad
  \mathcal H=S+\rho p .
\]
With dots denoting differentiation in the time \(\theta\) of
that comparison, we have
\[
 \begin{gathered}
 \rho>-1,\quad \dot\rho=1-\rho^2-\mathcal E,\quad\mathcal E>0,\quad
 \dot S=-p,\qquad
 \dot p=\rho p-3Z^2/T=D/T-\rho p,\\
 D/T+2S>D(0,E)\ge0,\qquad 2Rp=D+3Z^2 .
 \end{gathered}
\]
On a stable shot \(M,p>0\). At the cut \(M\le M_*\) and
\(1/T\le1/(1-M_*/6)<1.05\), since \(h\le1/6\). Thus
\(\rho<1\) and \(\mathcal H\le M_*\) in either (1) or (2).
The differential equation for \(\rho\) prevents a crossing of 1.
Where \(\rho\ge0\),
\[
                 \dot{\mathcal H}=-p\mathcal E-3\rho Z^2/T\le0.
\]
Where \(\rho<0\), \(\mathcal H\le S\le M\le M_*\) directly.
Consequently throughout the future
\[
 \begin{aligned}
 |R|(1+hM)&\le1,\qquad \mathcal H\le M_*,\\
 D(0,E)+3Z^2&<2\mathcal H,\qquad
 M(1-.09M)+Rp\le M_* \quad(R\ge0).
 \end{aligned}                                                  \tag{5}
\]
The last inequality uses \(\rho\ge R\) for \(R\ge0\) and
\(S\ge M-hM^2/2\).

Also \(\dot p>-2S-\rho p\) gives
\[
                 \dot p-2\dot S>p-2S.
\]
Since \(p-2S\to0\), integration with the factor \(e^{-\theta}\)
gives \(p<2S\le2M\). In particular \(\mathcal H\le3M\).

For \(|E|\le1/2\), the interval check verifies
\[
                   D(0,E)\ge (7/4)\Omega^2 E^2 .                 \tag{6}
\]
Indeed the coefficient \(b_2\) in
[the potential expansion](ALL_CONE.md#1-stable-states) at \(M=0\)
is the continuous quotient \(D(0,E)/E^2\). The driver verifies its
strict lower bound on 90 consecutive bins of width \(1/1000\) from
\(.62\) to \(.71\) and 64 bins of width \(1/64\) in \(E\).
At \(|E|=1/2\), the right side of (6) exceeds \(2M_*\) because
\(\Omega^2>1.98\). Equation (5) excludes that boundary, and
\(E\to0\) forces \(|E|<1/2\) all the way back to the cut.

Let \(t^2=(\Omega^2 E^2+Z^2)/M\) be the angular radius squared,
unrelated to the initial volume ratio. Then
\[
       7Mt^2\le8M_*,\qquad t^2\le24/7<4,\qquad 0<p/M<2 .         \tag{7}
\]
These are restrictions on the orbit alone. No tangent component
is restricted by differentiating them.

## 2. Barrier and tangent tests

Use the [contact calculation](ALL_CONE.md#1-stable-states),
with \(-l<0\), \(g>1/\Omega^2\). Thus (3) holds eventually.
For contact with either boundary and for the cone calculation,
use \(t\in[0,2]\) and the same three refinements with the energy
identity as in [the preceding test](HIGHER_CONE.md). Impose the
radial bound in (5) and the two extra restrictions in (7) on
\(Mt^2\) and \(p/M\). When \(R>0\) also impose
\(M(1-.09M+R\,p/M)\le M_*\). All rejected boxes violate a necessary
condition for the state under test. The strict contact signs
propagate (3) back to the cut.

The [inward face tests](ALL_CONE.md#2-the-cone) for (4) use
[the radial derivative correction](ALL_MODE.md#1-a-transverse-cone-with-decreasing-radial-allowance)
\(-\alpha R'\). They apply to the full range of \(M\). As before,
the normalized coefficients extend continuously at \(M=0\) and
the calculation checks \(Y/M>.25\). While the cone ratios hold,
\(D_1'/D_1\) is bounded. Hence \(D_1\) cannot vanish at finite time,
and (4) persists forward.

Here the late test only requires
\[
             D_1'/D_1>-.41\qquad (M<.0025) .                   \tag{8}
\]
Primes are in canonical time, denoted by \(\tau\) below. The
replay compares the lower enclosure to the binary64 representation
of \(-.4\), which is strictly above \(-.41\).

To see why (8) suffices, linearize the
[canonical equations](ADS_CANONICAL.md#1-coordinates-and-criterion)
at the positive equilibrium \((R,p,U,E,Z)=(1,0,0,0,0)\). The
constraint eliminates \(p\) analytically, with \(\delta p=\delta U\)
at equilibrium. Thus \(\delta U'=\delta U\) there. The remaining
diagonal blocks have the radial eigenvalue \(-2\) and the angular
matrix
\[
                 \begin{pmatrix}0&1/d\\-\Omega^2/d&-1\end{pmatrix}.
\]
Its two nonreal eigenvalues have real part \(-1/2\). In local
coordinates on the smooth stable manifold the linearization is
therefore conjugate over the reals to a scalar \(-2\) and a
rotation generator minus \(\tfrac12 I\). In that basis the
symmetric part of the tangent equation along a convergent orbit
is eventually bounded above by \(-.45 I\), by continuity.
Every stable tangent then has size \(O(e^{-.45\tau})\), also
in the original coordinates since the chart derivative is bounded.
Its \(D_1\) satisfies the same upper bound. But \(M\to0\) and (8)
force \(|D_1|\ge c_0 e^{-.41\tau}\) eventually for some \(c_0>0\).
This contradiction proves transversality.

## 3. Two interval refinements and replay

The [driver](verify_energy_cone.py) checks both source digests
and generates the C++20 verifier in a temporary directory.
It inherits [the preceding interval arithmetic](BROADER_CONE.md#3-replay)
and the two semicircles for the state direction. Two changes are
needed in the common interval routines.

* For \(|x|\le3\), evaluate
  \(\phi_3(x)=\sum_{j\ge0} x^j/(j+3)!\) through degree 21.
  The tail is bounded by \(3^{22}/(25!(1-3/26))<2^{-40}\).
  Keep the same recurrences for \(\phi_2,\phi_1\).
* For the angular variation let
  \(Q=c+ax+by+ux^2+vxy+wy^2\) on the unit circle.
  If the original linear and eigenvalue bound is inconclusive,
  sample \(((1-s^2)/(1+s^2),2s/(1+s^2))\) and its negative at
  \(s=i/N\), \(-N\le i\le N\), \(N=16\).
  A minimizing direction is within angle \(1/N\) of a sample,
  since the derivative of \(2\arctan s\) is at most 2.
  At that minimum the angular derivative is zero. The angular
  second derivative is bounded in absolute value by
  \(\sqrt{a^2+b^2}+2\sqrt{(u-w)^2+v^2}\) from the first and
  second harmonics. Subtract this bound divided by \(2N^2\)
  from every sample before checking positivity. This certifies
  the entire circle, including minima between samples.

Run with Python 3 and Clang C++20. The optional row argument
selects one upper endpoint in hundredths. Use 68 for the row
with \(M_*=.20\) and 68b for \(M_*=.22\).

~~~sh
python3 -B verify_energy_cone.py
python3 -B verify_energy_cone.py --row 66
~~~

| \(d_+\) | \(M_*\) | Cone cells | Leaves |
|---:|---:|---:|---:|
| .66 | .27 | 4,637,580 | 2,318,806 |
| .68 | .20 | 4,983,070 | 2,491,551 |
| .68 | .22 | 8,190,578 | 4,095,305 |
| .71 | .14 | 8,819,082 | 4,409,557 |
