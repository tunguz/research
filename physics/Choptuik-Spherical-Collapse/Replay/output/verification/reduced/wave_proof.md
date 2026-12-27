# Continuation of the signed wave up to the physical restart

[Result](wave_proof.json) · [Checker](wave_proof.py) · [Integer face comparison](wave_faces.py) · [Tests](../../../tests/test_reduced_wave_proof.py)

The input is the [family transfer](family_proof.md) at generator radius
\(R_n\). In units of that radius take the same smooth member and
\(x=t_{n-1}/.0000151\) in one closed group. Its reflected wave differs
from the corresponding one of three degree-eight templates by at most
the group's allowance times the polygonal weight. The output is a
regular cone of radius \(R_b>.01107995 R_n\) on **that generator**,
with the two signed errors in [the last faces](last_faces.json.gz).
The [annular proof](trapping_proof.md) starts from these data.
We give a proof for all times of each comparison, including both sides
of changes of polynomial and every change of speed.

## 1. Recovering a physical solution from the two transported variables

Use the initial areal radius \(v\) to label incoming nulls. In the
launch units set \(a=e^{-\tau}\), \(y=1-(1-v)/a\),
\(D=\partial_\tau+(y-1)\partial_y\).
For \(A_j f=\int_0^1 t^jf(ty)\,dt\), take unknowns \(Z,M\) and set
\[
 L=e^Z,\quad C=L(0),\quad K=A_0L,\quad R=yK,\quad W=M/L,\quad
 N=A_1(KW)/K^2,\quad g=\exp(2y^2 A_1(KL N^2)),\quad
 b=A_0(Lg)/K,\quad d=2y A_2(K^2L gN^2)/K^2 .
\]
Zero arguments denote the axis on the current cut. Solve
\[
 DZ=-Cd,\qquad DM+M=CL^2N(2RgN^2-3d),\qquad (Z,M)|_0=(0,w_{\rm in}).
\]
Here is a converse check that avoids assuming prior existence up to
restart. All maps on the right are locally Lipschitz on bounded sets
of continuous pairs. Integrate along the explicit feet
\(1-(1-y)e^{-h}\), using the factor \(e^{-h}\) for the scalar.
Short-time iteration is a contraction since the Lipschitz constant
of the integral map on a fixed larger ball is at most the interval
length times a bound for the source derivative. The feet stay in
the closed interval. At each positive derivative order \(j\),
\(\partial_y^j A_i=A_{i+j}\partial_y^j\), the foot derivative is
at most one and highest derivatives occur only linearly. Induction
and Grönwall propagate all finite smoothness as long as the sup
bounds persist. Time derivatives then follow from the equations.

Recover \(r=aR\), \(dU/d\tau=2aC\) in central proper time,
\(h_y=W\), \(h_\tau(\tau,0)=W(\tau,0)\), choosing the actual initial
scalar constant. Put \(r\psi=\int_0^r h\,dr'\) on each cut.
In particular \(r_v=L\), \(a\psi_r=N\). The definitions imply
\[
 (R^2N)_y=RW,\qquad b_y=Ld,\qquad g-b=Rd,\qquad
 d_y=L(2gN^2-2d/R).
\]
The last quotient extends by the positive moment formula above.
Since \(\partial_y D=(D+1)\partial_y\),
\[
 (Dr)_y=-aCLd,\qquad
 (Dh)_y=C\{LN(2RgN^2-3d)+dW\}=(CdRN)_y .
\]
At the axis \(Dr=-aC,\ Dh=0\). Thus \(Dr=-aCb\),
\(Dh=Cd(h-\psi)\), precisely the null and scalar equations in
[central time](continuum_proof.md#1-recovering-the-spherical-equations).
The metric constraints also agree by change of variable. These
identities recover the full regular solution with no unspecified
boundary trace. The central equations give the same Cartesian
regularity at intermediate vertices as on the initial cone.

Writing \(E=K(1)\), the physical radius is \(aE\).
The clock \(s=-\log(aE)\) has derivative \(Cb(1)/E\).
The physical variables at fixed clock obey
\[
 X=R/E,\qquad X_y=L/E,\qquad w=h_X=EM/L^2,\qquad \psi_X=EN .
\]
The integrated radial coordinates are increasing, including the
endpoints. Reset at an actual physical cut by using \(X\) as label,
which sets \(L=1\) there. The outermost null still has label one.
This inverse construction works at earlier finite returns as well.
A sign reflection acts on \(h,\psi\) together. Undo it when comparing
to the original exterior. All metric and mass data are invariant.

## 2. What is bounded between faces

Use the [integrated residual equations](ray_residual.md) on the
prescribed log-density and scalar segment. The five constraint errors
give the interval enclosures in [the field proof](range_kernel.md).
In particular, for the Volterra equation for the lapse, if the
primitive defect is at most \(\delta\), solving the positive linear
equation for the error bounds it by \(\delta\) times the homogeneous
exponential. The evolution defect for \(L\) is divided by the
polynomial density. Keep the exact damping on \(M\) separate.

For clarity, the following variation checks identify the matrix
applied by the [signed kernel](jacobian_kernel.md). At fixed \(y\)
put \(z=\delta Z,\ u=\delta R,\ v'=R\delta N\) (the prime here
denotes a variable), \(t=\delta\log g-2RN^2u\),
\(B=R^{-2}\int_0^y Rb\,t_y\), \(U_1=M/L^2\). Then
\[
 u_y=Lz,\qquad t_y=4LN[v'-(U_1-2N)u],\qquad
 \delta(Rb)=Rb\,t-R^2B+g u .
\]
The last identity follows by differentiating and using its zero
axis value. For \(F=N(2RgN^2-3d)\) this gives
\[
 \delta d=dt+B+2(gN^2-d/R)u ,
\]
\[
 \delta F=(6gN^2-3d/R)v'+Ft-3NB+
  [2gN^3(1+2R^2N^2)-6N(gN^2-d/R)]u .
\]
Vary \(C,L^2\) separately. Fubini applied to \(\delta\int RW\)
gives the signed triangular row for \(v'\). The axis cell uses
\(\int_0^y x/y^2\,dx=1/2\) for the history \(B\). Thus the matrix
bounds the derivative integrated on the straight segment in \((Z,M)\).
The [symbolic check](wave_proof.py) also derives these identities.

For a fixed physical parameter the affine speed is constant within
each clock segment. After rescaling time the backward characteristic
keeps its original \(v=1-(1-y)e^{-\tau}\). For a closed strip at
elapsed times in \([t,u]\), the smallest and largest feet for cell
\(i\) occur at its lower edge at \(t\) and upper edge at \(u\).
The checker reevaluates both exponentials in Arb and proves strict
exclusion of the neighboring omitted cells on the 2,048-origin grid.
Shared endpoints therefore cannot be lost. Elapsed time on the
suffix includes \(240/500\). The change of clock preserves the
original error array indexed by \(v\).

Given a nonnegative candidate tube \(T\), use the maximum of
\(JT+f\) over the current cells incident to each origin, where
\(J\) is the matrix and \(f\) the forcing. Call it \(G\).
If the initial bound is \(A\), the strict inequality
\(A+h_+G<T\) on **every** incidence excludes first contact by
integration on the same characteristic. This works for closed
cells even if the earliest contact is a shared edge. At the end
retain \(A+h_+G\) for \(Z\) and
\(e^{-h_-}A+(1-e^{-h_+})G\) for \(M\).
The actual step lies between the two positive durations.
The [integer comparisons](kernels.md) verify all these inequalities
and the jump charges. They discard 344 failed widths before advancing.
The terminal array covers every substep of the final slab.

A fresh scan of the eight constrained field intervals, matching the
three ordered streams by digest, gives throughout the post-cut evolution
\[
 L>1/61,\quad |N|<88,\quad |M/L^2|<979,\quad g<67 .
\]
The exact signs give \(L\le1,\ 1\le b\le g\), even when an interval
for \(b\) has a negative lower endpoint. Hence \(1/61<s_\tau<4087\),
\(X_y>1/61\), and \(Z,M\) stay bounded. The contraction and
continuation argument applies up to a proposed first contact and
then inductively through every accepted strip. The scan includes
74,477,568 accepted space-time cells and 308,141,934 incidences.

## 3. Independent reconstruction of the joins

[The face pass](wave_faces.py) reads the authenticated integer
time polynomials, evaluating the two dynamical fields at both ends
by odd and even sums in units of \(2^{-104}\). On the first three
launches take density one and the actual 25 reflected coefficient
vectors, including the two shared nodes. At each group change,
restrict the old template to its physical subinterval. At a split,
restrict the old parent to each child. All comparisons use the
right limit of the previous slab and left limit of the next.

Let \(V_{ij}=\binom8j(i/8)^j(1-i/8)^{8-j}\).
Evaluation at nine distinct points is invertible on polynomials of
degree at most eight. On a subinterval \([a,b]\) replace \(i/8\)
by \(a+(b-a)i/8\) to define \(V_{ab}\). Thus
\(V_{ab}V^{-1}\) restricts nodal values. For the new nodal difference
matrix \(D\), on each eighth use \(V^{-1}V_{ab}V^{-1}D\).
Clear denominators and form the differences before taking norms.
Bound each field by the largest Chebyshev coefficient sum of a
Bernstein row. This follows from positivity and partition of unity.
All costs are compared to the actual dyadic jump allowances. The
largest fraction is below .306 across all 6,727 changes.
A density jump \(d_l\) with new minimum \(l_*>d_l\) costs at most
\(d_l/(l_*-d_l)\) in log density, by integrating the reciprocal.
No differentiation of a piecewise reference is needed across faces.

All rightmost integer coefficients agree with the corresponding
restart arrays. Independently integrate the shifted density modes
using weights zero for odd \(j\), \(1/(1-j^2)\) for even \(j\).
Apply the same Bernstein transform to these means. Multiply each
lower bound by \(1-\max e_Z\) on the enclosing tile and the order-19
Taylor lower bound for \(e^{-\tau_{\max}}\). The maximum time is
at an endpoint by affinity. This proves the radius floor before any
annular subdivision. It also checks that patch and tile endpoints
align. The size and signs of the expansion at later times are
established separately.

## Replay

~~~sh
.venv/bin/python -B output/verification/reduced/wave_proof.py
.venv/bin/python -B output/verification/reduced/wave_proof.py --rebuild --workers 10
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_wave_proof.py
~~~

The short check reads the [jump ledger](wave_faces.ndjson.gz), validates
coverage and stream joins, and recomputes the identities and integral
bounds. The rebuild recomputes all jump prices, extrema, incidence
and damping bounds from the local integer proposals, nodal ledger and
captured Jacobian inputs. See [replay](replay.md) for their production.
It uses the checked residual, range, derivative and transport
calculations as premises. The arithmetic assumptions of those
calculations, exact integer and rational arithmetic in FLINT and
Arb inclusions apply here.
