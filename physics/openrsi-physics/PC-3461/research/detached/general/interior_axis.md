# Small initial warp and an explicit low angular interval

Use the notation of [the contact criterion](slope_contact.md).
In particular the axis data have \(Q_x(0)=1\), \(g=G(0)\),
\(P=G_x(0)+2g(1-g)\), \(D=2(1-g)(P-g)-S\) and
\(K=2gPD=8m^3(1-m)^2(1-2m)\), \(1/3<m<1/2\).
The variation \(X=\partial_P+2(1-g)\partial_D\) fixes \(g,S\).

**Computer-assisted theorem.** For every regular stable half-line,
\[
       0<K\le 27/2^{20}\quad\text{or}\quad g\le 1/512
       \qquad\Longrightarrow\qquad X\Phi>0 .
\]
Here and throughout the angular constant is positive.
Thus the [low angular theorem](slope_faces.md) has a numerical
threshold, including equality. It gives at most one solution for a
prescribed pair \(g,S\) in this angular interval. In the stated warp
range the same conclusion holds across all positive levels. Indeed
the slope increases \(K\) strictly and the
[oriented residual](halfline_order.md) crosses upwards at every root.
At \(S=0\) use the separate constant solution rule.
This proof is outside Lean.

## 1. Domain and two tilted coordinates

We first prove the warp assertion. In the slab
\(0<g\le1/512\), let \(M_i=\max(P,D), Y_i=\min(P,D)\).
By the [vertex and sum exclusions](contact_interval.md) and the
[jet bounds](slope_faces.md#1-four-estimates-for-positive-angular-constant)
we need only consider
\[
 g+Y_i\ge1/128,\quad M_i+Y_i\ge1/4,\quad
 1/8\le M_i\le4,\qquad 1/256\le Y_i\le11/4.
\]
In fact \(Y_i\ge3/512\). Chart 1 uses \(M_i=P\) with \(M_i\le11/4\),
chart 2 uses \(M_i=D\). Use ten shells per chart, indexed by
\(n=-1,\ldots,8\), and put \(r=2^{-n-1}\).
The ordinary input intervals in the two charts are
\[
 H=Y_i\in[2r,4r],\qquad s=M_i+A(g+H-3r)\in[-1/4,9/2],
 \qquad 0\le g\le1/512 ,
\]
where \(A=1\) for \(1\le n\le5\), zero otherwise. The shift in
\(s\) then lies between \(-1/4\) and \(1/4+1/512\).

**Two exceptional boxes.** For chart 2 at \(n=2,3\) use instead
\[
 H=P-g/2,\qquad s=D+3g/2+H-3r,\qquad
 |s-(3/4-3r)|\le17/4 .
\]
Take \(H\in[1/4,1/2]\) at \(n=2\) and \(H\in[3/32,1/4]\) at
\(n=3\). Together these cover \(1/8\le P\le1/2\) since
\(1/8-1/1024>3/32\). The \(s\) intervals include the full needed
range for each \(H\). This change follows the affine jet
\(P=(1+g)^2/4,\ D=(1-g)^3/2\) to first order in \(g\) in both
coordinates. Thus the long integrations near that jet require
less subdivision. The validity of the boxes uses only the affine
coordinate formulas, independently of this motivation.

In all charts \(Xg=0,\ XH=XY_i,\ Xs=XM_i+A\,XY_i\).
Use the variation \(X/512\) with
\(\delta K=2g(D+2(1-g)P)/512\). The axis series is evaluated at
\(x=5/16,3/8\) respectively, reduced to \(3/16\) if the lower
bound for \(H\) exceeds 1.8. Discard boxes missing the displayed
conditions. The projected physical inputs are the only ones that
must pass the tests.

## 2. Positive orientation on either side of the radial turn

Use the [raw propagation, conditioning and three positive-end tests](contact_interval.md#3-tests-and-arithmetic),
with the same binary64, tail and subdivision assumptions. The bound
\(G^3L_{\rm ph}\le m^3L_0\) at each step uses the enclosed \(m\) when
available. We also test a cone before the radial velocity has become
positive. This is useful for trajectories that spend a long time
near the negative equilibrium.

Use the frozen canonical reference and the
[final incoming row](halfline_interval.md#1-an-incoming-cone-with-increasing-angular-constant).
Write \(z=3m-1=d^2,\ a=3m/(4-2m),\ b=a^2/6+1/8,\ \rho=1/2-a/3\),
\(M=-U\), \(h=m(1-m)/(2-m)\). Here \(U\) is **scaled** log-volume
relative to the reference. The code divides its log-volume variable
by \(z\) to obtain this \(U\). Stability requires \(M\ge0\) and
\(R>-1/(1+hM)\) by the [global comparison](../../../MID_RADIAL.md#4-a-global-bound-in-canonical-coordinates).
Use the state and variation bounds of
[the quadratic cone](../../../QUADRATIC_MODE.md#3-a-larger-cone-for-an-earlier-test)
with \(D_1>0\) and the upper enclosure of \(M\) in both cone widths.
The program tightens decimal constants slightly, for example using
.291599 in place of \(.54^2=.2916\). The bounds
\(10^{-32}\le\inf D_1\le10^{40}\) keep squared thresholds in range.

For the extra intersection write \(L=L_{\rm ph},\ J=K/(G^3L^2)\),
\(W=6G+L+J-4\). The two half derivatives of
\(\mathscr D=e^{-2\chi}W/z^2\) in \(U,E\) are
\[
 F_r=\frac{e^{-2\chi}}{2z}
 (6\rho G+(1-3\rho)L+(3\rho-2)J+2bW),\qquad
 N_E=\frac{e^{-2\chi}}{2z}(6G-3L+3J-2aW).
\]
When \(F_r>0\) use the
[second enclosure of the radial difference](../../../SCALED_MODE.md#two-evaluations-of-the-radial-face).
In equation (7) there, replace \(N_E\delta E+3Z\delta Z\) by
\[
       N_E\delta E+3Z\delta Z+
       \frac{e^{-2\chi}\delta K}{2z^2G^3L^2}.
\]
This is the explicit \(K\) derivative of half the potential, as in
[the curvature transfer](interior_curvature.md#2-variation-and-cone).
Adding \(Y\delta R\) encloses \(D_1\) a second way by the differentiated
energy identity. An empty intersection rules out the physical candidate.
All base-shot restrictions are imposed on the state alone. The
variation is never constrained by differentiating a stability inequality.
A failed cone or a failed enclosure requires further integration or
subdivision. A work limit without proof is an error.

## 3. A numerical angular threshold

The [transverse estimates](interior_faces.md) already give
\(K>9/2^{19}\) at any failure with \(g\ge1/512\). Two further scalar
checks improve this. We use
\[
 \begin{aligned}
 g\le1/64,\ Y_i\le1/128 &\Longrightarrow M_i>9/8,\\
 g\le1/128,\ Y_i\le1/64 &\Longrightarrow M_i>15/16 .
 \end{aligned}
\]
This uses the same
[scalar cover](interior_faces.md#3-angular-consequence), with
\(N=0\). Here are the extra boxes in units of \(1/128\).

| Maximum \(g\) | Maximum \(P\) | Maximum \(D\) | Nodes | Trial steps | Depth |
|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 144 | 850,701 | 30,357,173 | 24 |
| 2 | 144 | 1 | 3,341 | 66,027 | 13 |
| 1 | 2 | 120 | 96,841 | 3,383,210 | 19 |
| 1 | 120 | 2 | 903 | 17,081 | 12 |

At a failure we have \(g>1/512,\ Y_i>1/512,\ g+Y_i>1/128\).
Thus \(gY_i>3/512^2\) by expanding
\((g-1/512)(Y_i-1/512)>0\). If \(g\le1/64\) and \(Y_i\le1/128\),
this gives \(K=2gY_iM_i>27/2^{20}\).
For the other cases use the transverse estimates as follows.

* If \(g\le1/32,\ Y_i\le1/32\), then \(M_i>3/4\).
  Either \(Y_i>1/64\) or \(g>1/64\) suffices by this bound.
  If both coordinates are at most \(1/64\) and \(Y_i>1/128\),
  then for \(g>1/128\) use \(K>2(3/4)/128^2\).
  Otherwise the second scalar check gives
  \(K>2(15/16)/(512\cdot128)\).
* If \(Y_i>1/32\), then \(PD>7/1024\) by \(P+D>1/4\), which
  again gives the claimed bound.
* If \(g\ge1/32\), the transverse bound \(K>127/2^{22}\) suffices.

## 4. Replay

Run the [driver](interior_axis.py) from the problem directory.

~~~sh
python3 -B research/detached/general/interior_axis.py --jobs 4
~~~

| Chart | Nodes | Positive cones | Exclusions | Trial steps | Maximum depth |
|---|---:|---:|---:|---:|---:|
| 1 | 251,390 | 62,867 | 62,833 | 15,287,312 | 27 |
| 2 | 1,203,794 | 145,507 | 456,395 | 53,900,254 | 39 |

Both sums include all ten shells. The \(n=3\) tile in chart 2
used 599,223 nodes, close to the limit of 600,000. The
[transverse driver](interior_faces.py) supplies the complementary
angular estimate. All three coordinates in the
[remaining contact search](slope_contact.md#5-a-smaller-search-entirely-at-positive-angular-constant)
are now bounded away from zero explicitly.
