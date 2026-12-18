# Positive angular levels at a regular stable end

Use the unit inward data \((g,P,D)\), the orientation of
[the half-line criterion](curvature_extremes.md), and
\[
 K=2gPD=8m^3(1-m)^2(1-2m),\quad 1/3<m<1/2,\quad
 t=\frac{g^2 P}{2m^3(1-m)},\qquad
 \mathcal X=\partial_P+2(1-g)\partial_D .
\]
Write \(\Phi\) for actual minus stable log-volume velocity on a late cut.
The condition below includes *all* regular stable shots in its domain.
There is no restriction on the sign of the initial curvature or on which
component the shot lies in.

**Computer-assisted theorem.** On the region in §3, \(\mathcal X\Phi>0\).
The proof is outside Lean. The estimates in §§1–2 also give tests for
other shots and any tangent that increases \(K\). They only imply
positivity if the corresponding finite-cut test passes.

## 1. An incoming cone with increasing angular constant

Use [canonical coordinates](../../../ADS_CANONICAL.md#1-coordinates-and-criterion)
with \(z=3m-1=d^2,\ L_0=2-2m\). Freeze the reference \(m\) in the
change of coordinates **during differentiation**, even though the varied
shot has a different angular constant. The equations in these coordinates
hold with the same change of variables for a nearby angular constant.
In the potential \(\mathscr D=e^{-2\chi}(6G+L+J-4)/z^2\), only
\(J=K/(G^3L^2)\) has explicit angular dependence at fixed \(U,E\).
Its contribution to \(\delta\mathscr D\) is
\[
 \Lambda=\lambda e^{z(cU+fE)},\quad
 \lambda=\frac{\delta K}{m^3 L_0^2 z^2},\quad
 c=3\rho-2+2b,\quad f=3-2a,\quad \rho=1/2-a/3,
\]
where \(a=3m/(4-2m),\ b=a^2/6+1/8\). Thus
\(|c|<.71,\ 0<f\le2.4\). The corresponding explicit contributions to
\(\delta\mathscr D_U,\delta\mathscr D_E\) are \(zc\Lambda,zf\Lambda\).

Take the variables of [the incoming test](../../../ALL_CONE.md#2-the-cone)
\[
 M=-U,\quad h=\frac{m(1-m)}{2-m},\quad F=\sqrt{1-hM},
 \quad L_*=(1-1.5hM)/F,\quad B=Z+dRE/2,
\]
\[
 X=U+.75 zE^2,\quad Y=p+1.5dEB,\quad
 D_1=\delta Y+L_*\delta X,\quad T=Y\delta R,\quad
 \nu=\sqrt M\,\delta B,\quad
 \xi=\sqrt M\sqrt{\Omega^2-zR^2/4}\,\delta E.
\]
Here \(X\) is a canonical coordinate. The velocity \(p=U'\) uses canonical
time. For the eleven rows of [the incoming checker](halfline_interval.cpp),
use the state hypotheses and cone inequalities of the indicated
proofs at fixed angular constant, taking **\(D_1>0\)**. Specifically the inequalities are
\[
 |\delta X|\le K_*D_1,\quad |T|\le(A-\beta\sqrt M-\alpha(1+R))D_1,
 \qquad \xi^2+\nu^2\le C^2D_1^2 .
\]
In row order the sources are
[the two original rows with \((d_*,M_*)=(.25,2),(.30,1.2)\)](../../../ALL_CONE.md),
[row A](../../../UNIFORM_MODE.md#1-three-incoming-cones),
[the half cone](../../../HALF_CONE.md),
[the next four rows](../../../BROADER_CONE.md),
[the next two rows](../../../HIGHER_CONE.md) and
[the quadratic cone](../../../QUADRATIC_MODE.md#3-a-larger-cone-for-an-earlier-test).
For \(d_*=.25, M_*=2\), the original barrier constant is 1.65.
The checker uses 1.90 as a weaker necessary bound for exclusions
and for the forcing estimate below. The original variational cone
continues to use the proved 1.65 bound on actual stable shots.
These proofs use the energy constraint on the underlying stable shot.
The tests on the variational faces hold without imposing the
linearized constraint for fixed \(K\). This distinction matters for changing \(K\).

**Claim.** Each of these tests remains valid with *arbitrary*
\(\delta K\ge0\), and gives positive orientation.
Indeed \(X'=Y-.75zRE^2\) and
\(Y'=\mathscr D/2-E\mathscr D_E/4+.75zR'E^2\).
The extra terms in \(((\delta X)',D_1',T',\xi',\nu')\), divided by
\(\Lambda/2\) when positive, are
\[
 \left(0,\ W,\ Yzc,\ 0,\ 2\sqrt M d(-f/6+zcE/4)\right),\qquad
 W=1-zfE/2+.75z^2cE^2.
\]
Use the stable upper barrier
\(Y\le M(F+g_+ z)-.75z L_*E^2\le M(1+g_+ z)\)
and the lower barrier \(Y\ge-M g_- z-.75z E^2\), since
\(0<L_*\le1\). In every row \(g_-\le g_+\) and
\(.75d_*^2 E_*^2<M_*\). Thus \(|Y|\le M_*(1+g_+ d_*^2)\).

The rational check in [the driver](halfline_interval.py) uses
\[
 z_*=d_*^2,\quad
 W_0=1-1.2z_*E_*-.75(.71)z_*^2 E_*^2 .
\]
On every row the three margins
\[
 W_0,\quad
 (A-\beta\sqrt{M_*}-\alpha(1+R_*))W_0
   -.71 M_*(1+g_+ z_*)z_*,\quad
 CW_0-2\sqrt{M_*}d_*(.4+.71z_* E_*/4)
\]
exceed \(.67,.07,.23\) respectively. Consequently the forcing points
strictly into every face and improves the lower bound for \(D_1'\).
The original continuation argument and eventual growth apply, including
rows where the growth bound starts only once \(M\) is sufficiently small.

## 2. Positive-end test and orientation

There is an alternative finite-cut test based on
[the positive cones](../../../MID_CONE.md#3-the-cone-calculation).
Write \(F_1=\mathscr D_U/2\) and normalize \(\delta p=1\) at the
instant tested. Impose \(\delta p>0\) before normalization and
\(0\le\lambda/\delta p\le\lambda_*\). The expression for \(X_0\)
there becomes \((R+pY-\Lambda/2)/F_1\), with \(Y=\delta R\)
in that notation. Add \(zc\Lambda/2\) to \(Y'\) and
\(df\Lambda/6\) to the expression \(Y Z+B_1 X+B_2\epsilon\)
in the angular norm derivative. Here \(\Lambda\) uses normalized
\(\lambda\). The equation for \((\delta p)'\) is unchanged.
The lower bound \((\delta p)'/\delta p\ge.01\) keeps the ratio
\(\lambda/\delta p\) inside the tested interval, since the unnormalized
\(\lambda\) is constant. The radial and angular face inequalities
are affine in that ratio at every direction on the disk or circle,
so it suffices to check the two endpoints. The driver generates
these tests from the original interval source for the following seven rows.
As in [the original criterion](../../../MID_CONE.md#1-statement),
require \(M\le.30,\ r\le R\le1.25,\ S(E,Z)\le s_*\), where
\(S(x,y)^2=\Omega^2x^2+y^2+dRxy\). Require also
\(\delta p>0,\ |\delta R|\le D_*\delta p,\ S(\delta E,\delta Z)\le C\delta p\)
and \(0\le\lambda\le\lambda_*\delta p\) in unnormalized variables.
Here \(k\) is the proved upper bound on \(p/S(E,Z)^2\) when the denominator
is positive.

| \(r\) | \(s_*\) | \(C\) | \(D_*\) | \(k\) | \(\lambda_*\) |
|---:|---:|---:|---:|---:|---:|
| .80 | .10 | .80 | 1.50 | 2.80 | 1.00 |
| .87 | .12 | .80 | 1.00 | 2.80 | 1.00 |
| .87 | .15 | .65 | .75 | 2.80 | .50 |
| .87 | .19 | .45 | .50 | 2.80 | .25 |
| .65 | .10 | .60 | .90 | 4.00 | .50 |
| .80 | .07 | 1.35 | 2.00 | 2.80 | 1.60 |
| .60 | .06 | 1.20 | 1.50 | 4.00 | 1.20 |

For either test, use \((p,R,E,Z,K)\) at a sufficiently late cut.
The constraint solves smoothly for \(U\), since \(\mathscr D_U\to2\).
At the reference equilibrium the linearized velocity equation is
\((\delta p)'=\delta p\). The other three dynamical variables at
fixed \(p,K\) have a strictly stable linearization by the canonical
equations (the angular pair is damped). Subtract the local stable
graph from \(p\) to get a defining function \(w\), with differential
\(dp\) at the equilibrium, also in the parameter direction since
every nearby equilibrium has zero velocity. Along a stable shot,
\((\delta w)'=(1+o(1))\delta w\).
If \(\delta w=0\), the remaining equations are a stable linear system
with bounded parameter forcing, so the variation is bounded. This
contradicts growth of either \(D_1\) or \(\delta p\). Otherwise
\((\delta R,\delta E,\delta Z)/\delta w\) is bounded by variation
of constants, since its limiting linear part shifts the stable matrix
by \(-I\) and its forcing is bounded. Thus \(\delta p/\delta w\to1\)
and the constraint gives \(\delta U/\delta w\to1\). Hence
\(D_1/\delta w\to2\). This proves positive orientation in both cases.
The physical log-volume velocity differs by a positive smooth factor.
The two stable defining functions have the same orientation near the
equilibrium, and a moving cut only adds a flow tangent.

## 3. Regular-axis interval coverage

The computed region and replay counts are given below. Both signs
of the shot are included. Constant shots already have the desired
sign by [the constant-shot formula](limit_sign.md#6-reduction-at-extreme-slopes-to-a-stable-section-derivative).

Use the [three inputs](../../../UNIFORM_FLOW.md#2-transport-of-the-variation)
\(x=\sqrt{2m(1-m)/P}, t,m\), so \(g=mx\sqrt t\). Put
\[
 k=-K'(m)=8m^2(1-m)z(3-4m),\qquad
 b_0=K+4gP^2(1-g)>0 .
\]
Take \(-\delta m=v\), where \(v=1\) or \(v=b_0\) if division by
the interval enclosing \(b_0\) is unsuitable. Then
\[
 q=\delta\log P=kv/b_0,\qquad
 \delta x=x\big(v/(1-m)-v/m-q\big)/2,\qquad
 \delta t=t\big(q+v(3/m-1/(1-m))\big).
\]
These equations give \(\delta g=0,\ \delta K=vk\) and the
variation is \(Pq\,\mathcal X\). For §2 use
\(\lambda=2v(3-4m)/(m(1-m)z)\).

The verifier uses the degree-two Taylor models, interval frame
changes, axis series and ordinary steps of
[the existing solver](../../../TUBE.md#4-enclosures-of-the-orbit-and-its-fixed-direction-variation).
The three linear derivative weights are now the interval magnitude
bounds on \((\delta x,\delta t,-v)\). The power remainder, linear
part of the product bound and final evaluation all use these three
weights. The quadratic weights still follow by the product rule.
The physical states and derivatives are converted as in
[the physical solver](../../../MIDDLE_FLOW.md#2-what-is-propagated),
always using \(\delta u=3\delta G/G+\delta L/L\). The formula at fixed \(K\) \(-\delta J/J-\delta L/L\) would omit \(\delta K/K\).

State exclusions are those of
[the uniform flow](../../../UNIFORM_FLOW.md#2-transport-of-the-variation).
The incoming routine also intersects with the convexity bound on the
physical volume velocity and uses [the shared Taylor coefficients](../../../VOLUME_CUT.md)
to bound the other state variables conditionally on that velocity.
For any chosen scalar \(a\), write each coordinate as its center plus
\(a\) times the displacement in velocity plus the remainder obtained
by subtracting the corresponding coefficients. This is an identity
before taking intervals. Subtract \(L_0\) and \(J_0\) inside the
model by adding 2 and 4 respectively to the linear coefficient in
\(m\). The incoming routine uses
\(0\le M\le-\log(t)/z\), the
[radial lower bound](../../../MID_RADIAL.md#4-a-global-bound-in-canonical-coordinates)
and the two state barriers of the applicable row. No state restriction
is differentiated.

Each tile \((n,j)\) covers \([n,n+1]/256\) in \(m\), \([j,j+1]/32\)
in \(t\), and all 268 intervals \([i,i+1]/16\) in \(x\) for
\(4\le i<272\). This covers all possible initial data by
\(P<11/4\) from [the jet bound](../../../TRIJET.md) and
\(0<g<1\). The endpoint \(m=1/2\) need only enclose limits from below.
The continuation and cones apply to every nonconstant stable shot of
positive angular constant in the boxes. The program uses the
arithmetic assumptions and compiler flags of
[the previous flow verification](../../../MIDDLE_FLOW.md).

The threshold in each row is inclusive. For \(m\in[n,n+1]/256\),
take all \(t\) from the listed minimum divided by 32 through 1.

| \(n\) | Minimum \(32t\) |
|---:|---:|
| 88 | 26 |
| 89 | 24 |
| 90 | 22 |
| 91 | 20 |
| 92–93 | 18 |
| 94–95 | 16 |
| 96 | 14 |
| 97 | 13 |
| 98–113 | 12 |
| 114–117 | 13 |
| 118–123 | 14 |
| 124 | 13 |
| 125–126 | 14 |
| 127 | 13 |

In particular the proof covers both rectangles
\[
 0<K\le 675/16384,\quad t\ge 7/16,
 \qquad\text{and}\qquad
 0<K\le2934855/67108864,\quad t\ge 13/16 .
\]
Their lower \(m\)-endpoints are \(3/8\) and \(11/32\) respectively.
The second angular interval occupies over 99.6% of the length of
the positive angular range, **conditional on the volume bound**.
This percentage concerns only the angular parameter.

All 711 tiles passed. There were 2,361,328 cells with 558,884
successful cone tests, 554,094 flow exclusions, 162,960 axis
exclusions and 115,612,839 attempted steps. Grid attempts beyond
this region were subject to time limits. No inference is made
from those unfinished attempts.

## 4. Replay

Run from the PC-3461 root with Python 3.9+ and a C++20 compiler.
The full replay regenerates both executables, verifies the eleven
forcing estimates and fourteen positive-end rows (seven rows at each
of two endpoints), then covers every tile. Use the first command for
the full replay, the second for four sample tiles including all cone
checks, or the third to check only the saved counts and forcing estimates.

~~~sh
python3 research/detached/general/halfline_interval.py --jobs 6
python3 research/detached/general/halfline_interval.py --sample research/detached/general/halfline_interval.txt
python3 research/detached/general/halfline_interval.py --audit research/detached/general/halfline_interval.txt
~~~

Each [saved line](halfline_interval.txt) records \(n,j\), total cells,
maximum depth, failures, successful cone tests, flow exclusions, axis
exclusions, germs and attempted steps. The full proof uses successful
interval subdivision. Counts alone do not certify an inequality.
For a single tile, use `--build /tmp/pc3461-half` and run
`/tmp/pc3461-half/flow n j 4 272` with the desired integer indices.
