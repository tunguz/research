# Finite-time curvature bounds on nonconstant half-lines

Use [the projected direction problem](bend_normal.md). Its jet band
is (1) there, **without** any restriction on the angle. The Euclidean
coordinates on the stable surface are \(y=(2\log g,P,D)\).
Let \(S=2(1-g)(P-g)-D\), \(K=2gPD\), and
\(\mu=\nu\cdot(0,1,2(1-g))/\sqrt{1+4(1-g)^2}\) for the oriented unit
normal \(\nu\). Put \(g_c=19/128\) and \(J=g_c[1-2^{-16},1+2^{-16}]\).

**Computer-assisted theorem.** Over each of the following closed
rectangles there is exactly one stable half-line in the jet band
for each \(g,P\). They form a smooth graph \(D(g,P)\) with
\(\mu>.9\). For **every** unit tangent \(\xi\) the table gives an
upper bound on \(|\mathrm{II}(\xi,\xi)|\).

| \(g\) | \(P\) | Sign of \(S\) | Upper bound | Cells |
|---|---|---|---:|---:|
| \(J\) | \([9/32,19/64]\) | negative | 23.108 | 256 |
| \(J\) | \([3/8,7/16]\) | positive | 10.352 | 1,024 |
| \([5/64,11/64]\) | \(25/64\pm2^{-15}\) | positive | 86.968 | 3,072 |
| \([7/64,3/16]\) | \(73/256\pm2^{-15}\) | negative | 74.193 | 3,072 |

The notation \(\pm\) denotes the entire closed interval. The
[checker](finite_transport.py) validates both the existence of the
graph and the exclusion of any further stable shots in the band.
A nonpositive derivative anywhere would have to be in the band
by [the earlier localization](slope_contact.md#7-inside-the-polynomial-band).
Thus the strict derivative sign holds on these rectangles even
without imposing a band on \(D\). Uniqueness at fixed \(g,P\)
outside the band is a different question.

Two useful consequences are proved in §4.

* For \(g\in J\) and \(S\in[-.116,-.080]\cup[.104,.237]\)
  there is exactly one stable half-line over **all** positive
  angular levels \(0<K<32/729\).
* At each fixed \(P\) in the third row the graph crosses every
  \(K\in[.021,.034]\) exactly once within that row. For the
  fourth row this holds for \(K\in[.024,.033]\).

[Section 5](#5-additional-rectangles-in-34-tiles) gives the same
graph conclusion and a bound of 81.902 on 36 additional rectangles,
including two very close to the upper angular threshold. These
windows are narrow. No uniform bound over the entire nonconstant
region follows from the calculation.

## 1. Charts and the two sides of the graph

Tile the first two pressure intervals by cells of width \(2^{-14}\).
Tile the third warp interval by cells of width \(2^{-15}\).
In the fourth warp interval use \(2^{-16}\) below \(1/8\) and
\(2^{-15}\) above. In each cell use the exact binary coordinates
\[
 g=g_0(1+x/2),\qquad P=P_0+y_1,\qquad
 D=d_0+b x+c y_1+t.
\]
Here \(t\) is a transverse offset, separate from either time variable.
Use cell midpoints \(g_0,P_0\), with the other coordinate centered
at the specified strip center. A preliminary iteration takes
\(d_0,b,c\) from the pressure-velocity value and first derivatives
at increasing finite times. Any resulting affine function is allowed.
No claim uses convergence or accuracy of that iteration.

The real box has \(|x|\le r_x,\ |y_1|\le 2^{-15}\).
Use \(r_x=2^{-15}\) in the pressure strips, \(2^{-11}\) in the
third row below \(g_0=1/8\), and \(2^{-12}\) in the remaining
warp cells. The checker verifies \(g_0 r_x\) is at least the
required cell width whenever tiling the warp. Let \(l=2^{-23}\)
in row three, \(2^{-24}\) elsewhere. We call \(|t|\le l\) the core.
The checker verifies all the jet inequalities there. In particular
on each closed polynomial tile meeting the box it checks
\[
 |d_0+b x+c y_1-f_{ij}(g,P)|+l<5/8192 .
\]
Thus the core lies in the band, and \(|t|\le2^{-9}\) contains
**all** candidate band values since \(5/8192+1/1024<2^{-9}\).
This works at mesh seams. Throughout this larger interval the
checker enforces \(D>0,\ 0<K<.043,\ g^2P<4/81\) and the stated
strict sign of \(S\). In particular the
[signed residual](halfline_order.md#1-a-global-signed-residual-and-its-terminal-sign)
is continuous and regular at its zeros.

Use the [regular finite events](halfline_order.md#3-finite-witnesses-without-computing-the-limiting-graph).
Partition \([l,2^{-9}]\) into subintervals with endpoint ratio
at most eight. Use both signs, recenter in \(D\) at the midpoint
of each signed interval, and bisect further as needed. The
checker requires a strictly negative volume velocity for every
box on the negative side and volume strictly above \(2m^3(1-m)\)
for every box on the positive side, at possibly different times.
Here \(m\) is the upper homogeneous root at \(K\). A decreasing
bisection gives an upper bound on \(m\), using \(m\in[11/32,1/2]\)
since \(K(11/32)>.043\). These strict inequalities give opposite
signs also at the two faces \(t=\pm l\). Consequently there is a
stable shot in the interior of each transverse core interval, and
none in the two exterior intervals. Section 3 proves every core
zero crosses upwards as \(t\) increases, giving uniqueness.

## 2. Enclosing the two derivatives of the finite flow

The checker uses the [raw polynomial solver](halfline_vertex.py)
with its axis series to degree 30 at radial coordinate \(1/4\).
It then uses the [physical flow](../../../MIDDLE_FLOW.md#2-what-is-propagated)
in time \(\tau=\sqrt2 s\), with \(s\) proper distance, Taylor
degree 12 and step \(1/8\). Its variables are
\[
 R_f=(\log\sqrt Q)_\tau,\quad G,\quad a_f=(\log G)_\tau,\quad
 L,\quad F_f=L(\log(G^3L))_\tau,\quad B_f=L a_f.
\]
The [axis initialization](../../../AXIS_ADJOINT.md) avoids dividing
by the angular constant. The code checks positivity of \(G,Q/x_{\rm rad}\)
along that series by the sums of absolute nonconstant coefficients
and the certified tails. Afterwards \(G,Q\) stay positive by their
linear scalar equations. Also \(L\) cannot vanish while the
polynomial trajectory remains regular. Multiplying (2) of the
physical flow by \(G^3L^2\) gives \(K=-2G^3 F_f^2\) at any such
first zero, impossible. Thus the finite events in §1 use regular
trajectories. Every successful transport includes the original
tail tests. A failed step supplies no conclusion past that step.

**Complex enclosure.** For the core use a *larger* polydisc in
\((x,y_1,t)\) centered at zero with radii \(2r_x,2^{-i},2^{-j}\).
Here \(i=13\) in row three and 14 otherwise, \(j=i+8\).
The flow calculation encloses each of the six outputs by a
quadratic polynomial and an absolute remainder on this polydisc.
For clarity, this is the extension of the
[real Taylor model](../../../TUBE.md#4-enclosures-of-the-orbit-and-its-fixed-direction-variation)
that is needed for Cauchy's estimate.

* The affine inputs have real dyadic coefficients. The polynomial
  product drops only terms bounded by sums of absolute products.
  The monomial weights are products of the input radii. These bounds
  and the positive power-series majorants are unchanged for complex
  parameters. The auxiliary derivative weights are zero at input.
  Only the **value** enclosure is used.
* In the seed the two nonpolynomial operations have exponents
  \(-1,1/2\). For center \(C\) and displacement at most \(b<C\),
  the whole segment stays in the right half-plane. For either
  power \(f\) the third derivative in modulus is at most
  \(|f'''(C-b)|\), the same bound as in the real code.
* The step and axis series converge by their absolute tail tests.
  These summable majorants give holomorphic dependence in the open
  polydisc. The real frame changes apply to complex error vectors
  by the same absolute row sums. They are fixed on each box.
  Taking a real output direction does not involve differentiating
  the chosen floating-point frame.
* The binary64 assumptions and padding are those of the
  [polynomial band solver](core_graph.md). In particular no
  fast-math or contraction is enabled. Its \(2^{-44}\) accumulator
  allowance covers the degree-30 convolutions, with at most 31
  products per sum and fewer than 200 unit roundoffs per path.
  The code caps incoming frame radii at \(10^{10}\).
  Transverse centers are quantized at \(2^{-44}\), and the exterior
  shifts are checked exact. Python verifies the round trip of the
  input numbers. The final polynomial and radii pass to Arb as
  binary64 numbers using 17 significant digits.

Let \(B\) be a component remainder bound, \(H_i\) the three complex
radii, and \(w\) any real direction. At a point \(u=(x,y_1,t)\)
of the core put
\[
                \alpha=\max_i |w_i|/(H_i-|u_i|).
\]
Apply Cauchy's inequality on the complex line \(u+\zeta w\) for
\(|\zeta|<1/\alpha\). The remainder costs in the value, first
and second derivative are \(B,\alpha B,2\alpha^2B\). The errors
are zero in either derivative for \(w=0\). Differentiate the
retained polynomial exactly and add these errors. This avoids
finite differences of neighboring stable roots. Equivalently
the second coefficient transports the quadratic forcing of the
first-variation integral by variation of constants.

For the core the cut is at \(\tau=26\) **after** axis initialization.
Use [the early graph estimate](finite_tail.md#1-test-at-a-finite-cut)
with coefficients frozen at the reference \(m\). For example,
\[
 U=\log(G^3L/(m^3L_0))/z,\quad E=\log(G/m)/z-\rho U,\quad
 p=\sqrt2\,e^{-\chi}F_f/(zdL).
\]
Obtain \(Z,R\) there by using
\(E_\tau=(a_f-\rho F_f/L)/z\),
\(\chi_\tau=zaE_\tau-b_{\rm can} F_f/L\) and
\((\log\sqrt Q)_\tau=R_f\). The checker converts the finite data
and its two derivatives with Arb at 112 bits. The variation of
\(\lambda\) includes both derivatives of \(K=2gPD\), with fixed
denominator \(m^3L_0^2 z^2\). Enclose \(m\) for the entire core
by monotone interval bisection. This allows its true value for
each shot to be used as a **frozen** constant at differentiation.
The test enforces \(U>-.30,\ .9<R<1.1\) and
\(S(E,Z)<.1\) in the notation of the graph estimate. Stability
itself implies \(U\le0\). In the rational budget round the
oscillator norm bound up to multiples of \(1/200\) and \(d\)
up to multiples of \(1/20\).

## 3. A bound for every tangent and the normal

Use the finite-cut graph \(p=\mathcal P(V)\) for
\(V=(R,E,Z,\lambda)\). Write \(\mathcal F=p-\mathcal P(V)\).
Let \(\mathsf G,\mathsf H\) denote the homogeneous linear and
quadratic majorants of [the tail proof](finite_tail.md). An
expression such as \(\mathsf G(V_w)\) uses the absolute radial
and angular-parameter components and the oscillator norm of the
other two components. Every bound below is evaluated over the
whole real core, with the stable graph statements conditional
on a stable base point. In particular the check
\[
                B=\inf p_t-\sup\mathsf G(V_t)>0
\]
gives \(\partial_D\mathcal F\ge B\) at every stable point.
The [orientation proof](finite_tail.md#3-four-bounds-for-tangent-solutions)
gives the upward crossing in §1. Thus each cell gives a smooth
graph \(t=t(x,y_1)\), and these graphs agree at cell boundaries
by uniqueness in the common band.

For \(|a_1|\le1+r_x/2,\ |a_2|\le1\) put \(w_0=(a_1,a_2,0)\).
The graph derivative in these two base components satisfies
\[
 |a_1t_x+a_2t_{y_1}|
 \le C=\frac{\sup |p_{w_0}|+\sup\mathsf G(V_{w_0})}{B}.
\]
In particular every unit tangent in the specified metric lifts to
a direction \(w=(a_1,a_2,a_3)\) with \(|a_3|\le C\), since
\(a_1=(1+x/2)\xi_0,\ a_2=\xi_P\). Take a curve on the graph
with \(x,y_1\) affine in the curve parameter and this initial
velocity. Its acceleration in the physical initial coordinates is
\((-\xi_0^2/2,0,t'')\). By differentiating \(\mathcal F=0\) twice,
\[
 \boxed{\displaystyle
 |\mathrm{II}(\xi,\xi)|\le
 \frac12+\frac{\sup |p_{ww}|+\sup\mathsf G(V_{ww})+
                          \sup\mathsf H(V_w)}{B}.}
\]
Here \(ww\) in the numerator differentiates on a straight line
in the three affine chart variables. The acceleration \(t''\)
contributes the separate term \(\mathcal F_t t''\) in the identity.
The estimate uses only the normal component of acceleration, so
the curve need not be a geodesic. The code allows all three velocity
components to vary independently within their bounds.

The two graph slopes in \(2\log g,P\) satisfy
\[
 n_0=(1+x/2)(b+t_x)\in(1+x/2)b\pm C,\qquad
 n_1=c+t_{y_1}\in c\pm C .
\]
With \(w_g=2(1-g)\) the oriented normal is proportional to
\((-n_0,-n_1,1)\). The checker verifies
\[
     w_g-n_1>.9\sqrt{1+w_g^2}\sqrt{1+n_0^2+n_1^2},
       \qquad D+2n_0>0 .
\]
The first inequality gives \(\mu>.9\). The second gives
\(dK/dg=2P(D+2n_0)>0\) along the graph at fixed \(P\).

## 4. Consequences for the shooting counts

For the last two rows use the endpoint enclosures
\(D\in f_{ij}\pm1/1024\) and the strictly positive \(dK/dg\)
just proved. The endpoint values strictly straddle the indicated
angular intervals for every \(P\) in each strip. This proves the
fixed-pressure assertion. It makes no assertion about other values
of \(P\) at those angular levels.

For the first two rows fix \(g\in J\) and put
\[
    T_j(P)=2(1-g)(P-g)-f_{4j}(g,P).
\]
The checker verifies \(T'_j>0\) on each complete tile
\(4\le j\le7\). Take either row with pressure interval \([a,b]\)
and corresponding prescribed interval \([s_0,s_1]\) from the
theorem. At the right endpoint of every tile portion with \(P\le a\)
the checker verifies \(T_j+5/8192<s_0\). At the left endpoint of
every portion with \(P\ge b\) it verifies \(T_j-5/8192>s_1\).
This checks both sides at every applicable seam without assuming
continuity of the fitted quadratics.

On the actual graph, \(|S-T_j|<5/8192\) at the two pressure
endpoints. Thus every \(S\in[s_0,s_1]\) is attained by continuity.
Any nonpositive crossing at those fixed \(g,S\) would have
\(1/4<P<1/2\) and \(|S-T_j|<1/2048\) by the
[polynomial localization](band_width.md#1-two-successive-enclosures).
The preceding inequalities force \(a<P<b\). There \(\mu>.9\)
on the band, contradicting nonpositive orientation. All crossings
are therefore strictly upwards on the single admissible
[slope interval](halfline_order.md#1-a-global-signed-residual-and-its-terminal-sign).
There can be at most one, proving the assertion for all \(K\)
allowed to vary.

## 5. Additional rectangles in 34 tiles

The [input table](finite_tiles.tsv) specifies 36 closed rectangles,
18 of each sign. For each \(g,P\) there is exactly one stable shot
in the jet band over that rectangle. It lies on a smooth graph
with \(\mu>.9\), \(dK/dg>0\) at fixed \(P\), and
\[
        |\mathrm{II}(\xi,\xi)|\le81.902
        \qquad\text{for every unit tangent }\xi.
\]
As in §1, this also proves strict orientation on the rectangles
without a restriction on \(D\). On the last two rectangles the
graph satisfies \(.04388875<K<.04388880\), close to
\(K_e\simeq .04388928436\).

The first 34 rows include one small rectangle in each polynomial
tile represented in the [numerical survey](finite_probe.md).
Neither the original survey points nor the complete tiles are
being certified. Some centers moved to improve the enclosures.
The [checker](finite_tiles.py) uses the survey only to compare
the list of tile indices.

**Reading a row.** Read the five coefficients \(g_0,P_0,d_0,b,c\)
from columns `g P d b c` as the nearest binary64 numbers. Use §1's
chart, with both base radii \(2^{-x_{\rm tab}}\), and core
half-width \(2^{-l_{\rm tab}}\) in the transverse coordinate.
Thus the rectangle has \(g\)-width \(g_0 2^{-x_{\rm tab}}\) and
\(P\)-width \(2^{1-x_{\rm tab}}\). The larger complex radii are
\((a2^{-h},a2^{-h},2^{-r})\), using column `h_factor` for \(a\).
The cut is the listed elapsed \(\tau\) after initialization.
The tile check uses strict inclusion in
\(i<32g<i+1,\ j<16P<j+1\).

Three changes suffice for the proof in §§1–3.

1. The core has \(K<.04388928<K_e\). In the two exterior
   intervals one only needs to exclude stable shots with \(K<K_e\).
   Use \(343/1024\) as the lower endpoint for the decreasing
   bisection since \(K(343/1024)>.04388929>K_e\). Even if an
   exterior box includes higher angular levels, the volume bound
   uses its lower \(K\) endpoint and applies to every possible
   shot with \(K<K_e\). At \(t=\pm l\) and everywhere between,
   the whole core satisfies the stricter bound, so the intermediate
   value argument still applies.
2. On the negative side also accept \(R_f<-.75\), which implies
   \(Q_x/\sqrt Q=2\sqrt 2 R_f<-2\). This is the second negative
   [finite event](halfline_order.md#3-finite-witnesses-without-computing-the-limiting-graph).
   It can decide a box before the radial velocity becomes singular.
   Allow up to 1,400 steps per exterior trial.
3. In three rows the numerical choice of error basis changes.
   For the first step the proposed basis columns are permuted in
   the order \(032541\) or \(302514\) (zero based). Later steps
   continue to use the adjusted thresholds for orthogonalization.
   The matrix being enclosed is unchanged. The interval inversion
   and the multiplication by the **original** propagated columns
   in `frame` certify every change of basis. In particular these
   permutations never act on the input coordinates or Hessian.

**Coverage.** For scale, the sum of the areas in \(g,P\) of the four
strips and all 36 rectangles is less than \(1.086\cdot10^{-5}\).
This follows by adding
\[
 |J|\frac5{64}+\frac{11}{64}\,2^{-14}
       +\sum_{\rm rows}g_0\,2^{1-2x_{\rm tab}}.
\]
This is under \(0.0143\%\) of the surrounding rectangle
\((.0312,.3335)\times(.248,.5)\). That denominator ignores
all other constraints, including stability. It gives no estimate
of the fraction of actual witnesses excluded. The separate
[first-variation angle argument](finite_angle.md) covers a
larger region without estimating the curvature.

## Replay

From the problem directory run with Python 3.9+, python-flint,
SymPy and Clang C++20. The recorded run used python-flint 0.6.0.

~~~sh
python3 -B research/detached/general/finite_tail.py
python3 -B research/detached/general/finite_transport.py --jobs 6
python3 -B research/detached/general/finite_tiles.py --jobs 4
~~~

The `--sample` option checks only endpoint cells. The complete
run has six batches, splitting each of the last two strips at
\(g=1/8\). Each core uses 208 accepted steps. The exterior counts
include attempts on parent intervals subsequently split.

| Strip | Cells | Upper bound rounded upwards | Exterior steps |
|---|---:|---:|---:|
| First | 256 | 23.108 | 1,071,823 |
| Second | 1,024 | 10.352 | 3,300,047 |
| Third, lower \(g\) | 1,536 | 86.968 | 3,545,951 |
| Third, upper \(g\) | 1,536 | 26.689 | 6,297,765 |
| Fourth, lower \(g\) | 1,024 | 74.193 | 4,960,685 |
| Fourth, upper \(g\) | 2,048 | 69.605 | 8,075,570 |

The strips overlap, so the 7,424 cells and 27,251,841 exterior
steps count computational work. For §5 the separate replay gives

| Frame | Rectangles | Upper bound rounded upwards | Exterior steps |
|---|---:|---:|---:|
| Base | 33 | 79.189 | 217,318 |
| Upper | 1 | 7.845 | 48,401 |
| Tip | 2 | 81.902 | 161,065 |

The [angle cover](finite_angle.md)
handles additional regions separately. The [numerical survey](finite_probe.md)
does not supply any part of the proof. These results are outside Lean.
