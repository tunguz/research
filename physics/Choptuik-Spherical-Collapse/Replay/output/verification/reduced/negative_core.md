# The negative interiors reach a regular vertex

[Checker](negative_core.py) · [Result](negative_core.json) ·
[Ledger](negative_core_ledger.json.gz) · [Tests](../../../tests/test_reduced_negative_core.py)

Take the [reflected launch](negative_family.md) at radius \(R_c\) on
the original incoming generator. Write \(h=(r\psi)_r\) and
\(w=R h_r\) on a cut of current outer radius \(R\). The following
bounds hold on all 14 closed launch intervals, including the extra
\(10^{-14}\) ordinary wave tolerance in the launch proof. The wave
must still have the indicated classical regularity. The input can
have any constant scalar offset.

* The cone stays regular and untrapped up to a cut with
  \(.01058235 < R_w/R_c < .04865819\), \(\|w\|_\infty<.793065\),
  and \(\|r h_r\|_\infty<.109\).
* From that cut through the shrinking cone, \(1-2m/r>5/6\) and
  \(\|w\|_\infty=O(R/R_w)\). The generator ends at an ordinary
  regular center. The proof below uses just a cubic differential
  inequality at the actual wave sizes and a strictly larger cut.
* On \(B=R_w/32\), the normalized wave is below .040653.
  Thus \(\sup_{0\le x\le1}(1+x)^3|\partial_x^2(x\psi)|<.325224\)
  for \(x=r/B\).
* The [fixed exterior](negative_exterior.md) uses the edge intervals
  and the bound on \(r h_r\) **already at \(R_w\)**. It needs neither
  a change to the exterior nor a gluing construction. The interior
  estimate alone gives no control of arbitrary exterior radiation.

## Which numerical problem was checked

In the notation of [the wave reconstruction](wave_proof.md), choose
units \(R_c=1\), use the incoming label \(v\), \(a=e^{-\tau}\),
\(y=1-(1-v)/a\), and \(D=\partial_\tau+(y-1)\partial_y\).
Write \(A_i f(y)=\int_0^1 t^i f(ty)\,dt\). Set
\[
 L=e^Z,\quad C=L(0),\quad K=A_0 L,\quad X=yK=r/a,\quad
 N=A_1(KM/L)/K^2,\quad g=\exp(2y^2 A_1(KLN^2)),\quad
 b=A_0(Lg)/K,\quad d=2y A_2(K^2LgN^2)/K^2.
\]
Here \(b=\bar g\) in physical coordinates. With initial values
\((0,w_{\rm in})\), solve
\[
 DZ=-Cd,\qquad DM+M=CL^2N(2XgN^2-3d).
\]
The [characteristic construction and identities](wave_proof.md#1-recovering-a-physical-solution-from-the-two-transported-variables)
are independent of sign. In particular \(r_v=L,\ a h_r=M/L^2,\ a\psi_r=N\),
\(g-b=Xd,\ Dr=-aCb,\ Dh=Cd(h-\psi)\). The checker redoes the algebra
of this conversion and of the derivative used in the comparison.
A physical launch overrides the label coordinates with initial areal
radius. It leaves the ray \(v=1\) fixed. Reflections reverse the scalar
and preserve the metric.

Use the normalized magnitude \(x\) of the negative launch label in units
of .0000151. The [input check](negative_core.py) matches the nine cut
polynomials by digest, the intervals end to end on \([15/64,24]\), and the
actual weighted allowances including \(41\cdot10^{-14}\), since the polygon
is at least \(1/41\). On the prefix the nine nodes have \(x=3i\),
\(0\le i\le8\). On the suffix they are at eighths of the current
interval \([l,h]\). Thus restriction of the prefix to these nodes
evaluates it at \((l+(h-l)i/8)/12-1\) in the original \([-1,1]\)
coordinate. No pointwise interpolation of the unknown solution occurs.

| Segment | Polynomial slabs per template | Duration per slab | Comparisons | Accepted steps |
|---|---:|---:|---:|---:|
| Shared prefix | 120 | \(1/500\) | 14 | 3,360 |
| First 3 groups | 320 | \(4/500\) | 24 | 30,720 |
| Next 2 groups | 275 | \(4/500\) | 16 | 17,600 |
| Last 9 groups | 230 | \(4/500\) | 72 | 66,240 |

The [residual pass](negative_core_residual.py) reconstructs all
3,700 distinct slabs, 33,300 node occurrences, from the seven integer
polynomials. It uses the [integer Laurent product calculations](ray_algebra.py)
and [continuum residual inequalities](ray_residual.md). Specifically,
the seven node bounds include the radial integration constants, and the
two transport defects are first multiplied by the slab speed \(\beta\).
For a residual with node maximum \(p\) and coefficient majorants \(b_j\),
charge \(\Lambda p+\sum_{j=9}^{65} b_j\|x^j-I_8 x^j\|_\infty\), with
\(x\) here the local phase coordinate. The interpolation norm and
monomial remainders are bounded in rational Bernstein form on 64 cells.
Divide the last two prices by \(\beta=1\) or \(4\), respectively for
prefix or suffix. For both dynamic fields take the exact nodal
right-to-left face differences, including restriction at the clock
change. Multiply the largest radial coefficient sum by \(\Lambda\).
These jumps have phase degree at most eight. Across the nine prices
the largest fraction of a positive allowance, rounded upward to a
billionth, is .697730580. A zero allowance requires exact zero.

## Propagation and the actual edge

The [transport replay](negative_core_flow.py) uses the historical
time loop as a source of candidate bounds. It replaces the production
matrix by the [independent directed assembly](jacobian_kernel.cpp)
on **every** attempt. A second [integer verification](transport_kernel.py)
checks all matrix products, radial moments, origin updates, jumps and
accepted states. The [field reconstruction](negative_core_ranges.py)
reopens the integer proposals and verifies their ordered hashes against
the residual pass. The [range calculation](range_kernel.md) checks
the rational phase transform and encloses all times and radii by direct
vertex evaluation with curvature and rounding allowances. On every
attempt it checks inclusion of the constrained fields for the whole
proposed error segment and verifies the forcing vector. The ordered
hashes of the segment radii, constraint caps, restart densities, all
nine allowances, field intervals and forcing vectors join these passes.

For clarity, on a single parameter path the foot at \(y\) remains
\(v=1-(1-y)e^{-\tau}\). The suffix starts at elapsed time \(6/25\)
and retains the complete prefix error arrays on 2,048 origin cells.
The [stencil check](wave_proof.py) uses outward Arb exponentials to
exclude every omitted neighboring origin on both sides of each of 512
closed spatial cells. For each incidence the integer check requires
the incoming error plus the step times the source bound to be strictly
inside the proposed tube. Integrating along the characteristic excludes
a first contact, even on shared cell edges. At the endpoint the scalar
component keeps the exponential damping from \(DM+M\). Errors in
\(L\) at a face cost at most \(\delta/(\inf l-\delta)\) in \(Z\)
for jump bound \(\delta<\inf l\) and new reference \(l\).
The 115 rejected attempts keep the old state. The remaining 117,920
steps cover 60,375,040 space-time cells and 186,073,802 incidences.

Throughout the comparison \(L>1/20,\ |N|<35,\ |M/L^2|<83,\ g<7\).
Also \(L\le1\) and \(1\le b\le g\) by the exact equations.
Consequently \(Z,M\) stay bounded and the local characteristic
solution continues to the next face. The radius map is increasing
and \(1-2m/r=b/g>0\). At the last face \(E=\int_0^1 L\,dy\) gives
\[
 R_w/R_c=e^{-\tau}E,\qquad w=EM/L^2.
\]
The [boundary checker](negative_core_boundary.cpp) evaluates this
using the whole last slab's error envelope and the reference on its
final eighth, contained in the last accepted quarter. It encloses
\(e^{\pm\delta_Z}\) by degree four with remainder \(2\delta_Z^5/120\)
and uses the fixed-point alternating Taylor enclosure of \(e^{-\tau}\).
Summation over 512 cells encloses the integral including axis and edge.

On the accepted strips let \(J=d/X\), with its continuous moment
representation at zero. The boundary checker independently encloses
\[
 (q,k,Q)=(XN,g/b-1,XM/L^2)
\]
on the last radial cell, intersecting \(k\) with \([0,\infty)\).
It also checks the maximum of \(|Q|\) over **all** radial cells.
Each row fits the corresponding seven binary64 endpoints in blocks
1 through 126 of the [edge archive](../../../plan/centre_cone/results/bondi_stage4_exterior_edges.json.gz).
Each block has a separate hash. The earlier history comes from the
[launch verification](negative_family.md).

For an optional check of the scalar trace take \(H=h|_{v=1}\) with
\(H(0)=0\) at the reflected cut. Integrate \(H_\tau=C(XJ)q\).
On each step enclose all partial increments by the hull of zero and
the step times the derivative interval. Subtract \(q\) to enclose
\(\psi\) on the edge. Carry the full-step enclosure into the next
step, including the prefix to suffix transition, in one orientation.

## A cubic bound at the actual restart size

Use central proper time \(2t\), \(R'=-\bar g(t,R)\), \(s=\log(R_w/R)\)
and the normalized areal coordinate \(y=r/R\) from now on. Put
\(n=\psi_y=A_1w,\ G=g/\bar g(t,R),\ B=A_0G\).
The [areal equation](continuum_proof.md#1-recovering-the-spherical-equations)
gives
\[
 (\partial_s+(y-B)\partial_y)w=-w+(2w-3n)B_y+2yn^3G,\qquad
 B_y=2yA_2(n^2G).
\]
On any interval with \(M=\|w\|_\infty\le4/5\),
\[
 |n|\le M/2,\quad
 1\le \bar g\le g\le e^{M^2/4}\le25/21<6/5,\quad
 0\le B_y\le (6/5)M^2/6.
\]
Hence the absolute forcing after moving \(w\) to the left is at most
\((6/5)(7/12+1/4)M^3=M^3\). Backward characteristics remain in the
interval. Integrating with the damping factor and comparing the
resulting Volterra inequality with \(z'=-z+z^3\) gives
\[
 M(s)\le z(s)=\frac{m_0 e^{-s}}
 {\sqrt{1-m_0^2(1-e^{-2s})}},\qquad m_0=M(0)<4/5.
\]
For example multiply by \(e^s\) and use Grönwall on the positive
difference from the equality solution on each finite interval.
The bound decreases, so the assumed range persists and the
[finite-clock continuation criterion](continuum_proof.md#3-a-regular-evolution-with-fixed-labels)
applies for every finite \(s\). This includes zero input.
The weak and delayed numbers use only exact rational comparisons of
\(z(\log32)^2=m_0^2/(1024-1023m_0^2)\) with the stated caps squared.

The remaining drift of \(H\) has absolute derivative
\(|B_y(1)n(1)|\le M^3/10\) in \(s\). Integration of the cubic comparison
therefore costs at most
\[
 \frac{1}{10}\int_0^{m_0}\frac{z^2\,dz}{1-z^2}
 \ \le\ \frac1{10}\left(\frac{m_0^3}{3}+\frac{m_0^5}{5}
                      +\frac{m_0^7}{7(1-m_0^2)}\right).
\]
Adding \(\max(m_0/2,.001)\) to this drift and the final enclosure of
\(|H|\) controls both the remaining edge scalar and a possible taper
with \(H\)-change at most .001. Combining with the earlier trace gives
an absolute bound .465 from the reflected cut, checked cell by cell.
This optional estimate concerns one shifted trace.

## Why the vertex is regular

The strict gap below \(4/5\) avoids any derivative estimate on a shrinking
collar. Extend the physical wave \(\Omega=h_r\) at \(R_w\) a short
distance \(\delta>0\) as a \(C^2\) function. A given compatible exterior
can be used. With \(\widetilde R_0=R_w+\delta\), continuity gives
\(\widetilde R_0\sup_{r\le\widetilde R_0}|\Omega|<4/5\) for small
enough \(\delta\). Apply the same cubic bound on this larger cone.
For its initial normalized maximum \(\widetilde m\) this gives
\[
 |\Omega|\le
 \frac{\widetilde m}{\widetilde R_0\sqrt{1-\widetilde m^2}},
 \qquad \bar g_r=2r A_2(\psi_r^2g),\qquad \psi_r=A_1\Omega .
\]
Thus \(0\le\bar g_r\le C\) uniformly in physical units. The larger
ray reaches its limiting zero radius at finite time since
\(1\le\bar g<6/5\). By radial uniqueness the old interior agrees
with this larger solution. While its radius is positive,
\[
 \widetilde R(t)-R(t)\ge\delta e^{-Ct}
\]
by the difference of the two ray equations. The old generator
therefore reaches zero strictly before the larger one. Its vertex
lies at a finite clock of the larger solution, with a neighborhood
extending past it. The [Cartesian center construction](continuum_proof.md#2-regularity-at-the-center)
on that neighborhood supplies a \(C^2\) metric and scalar solving
the equations through the axis. No assertion of a uniform collar
width over the family is needed.

## Reproduction and scope

~~~sh
p=output/verification/reduced
.venv/bin/python -B "$p/negative_core.py"
.venv/bin/python -B "$p/negative_core.py" --rebuild --workers 16
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_negative_core.py
~~~

The short check verifies the saved ledger, launch joins, stencil,
counts, edge hashes, terminal inequalities and algebra. To reconstruct
the prices and interval streams use the integer trees under
`tmp/stage4-late` and `tmp/stage4-negative` as described in
[the proposal instructions](../../../plan/centre_cone/bondi_stage4_negative_cover.md#reproduction).
The three passes can also run separately as `negative_core_residual.py`,
`negative_core_flow.py`, then `negative_core_ranges.py`, followed by
`negative_core.py --collect`. The numerical claims assume correct
integer and rational operations in Python and FLINT, Arb inclusions,
the [range rounding budget](range_kernel.md), the directed floating-point
environment of the matrix and boundary checks, and SHA-256 for matching
streams. This is a computer-assisted argument conditional on these
arithmetic premises and the named family and continuum results.
