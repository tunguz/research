# Where the small gravitational eigenvalue changes sign

The [independent review](../../../review/independent-2026-12-14-perturbations/README.md)
asks which of the two horizons at the same angular momenta loses the small
negative eigenvalue. Near the first branching point **there are generically
three local choices at the spins of a non-affine solution**, counting
ordered axes and including Kerr. In the region identified by the review,
one non-affine horizon has a positive small eigenvalue and the other two
horizons have a negative one. The positive one has **the least area of
the three**. This is a statement about one angular mode, without a
dynamical endpoint or exterior existence claim.

All local results below are mathematical arguments using the analytic
near-horizon families, the previously derived angular identities and
exact polynomial computations. The finite-amplitude scan in §5 is
numerical. None of this note is formalized in Lean.

## 1. Local sign diagram

Use the conventions of [physics.md](../../physics.md), with \(\Lambda=-1\),
\(c=1\), ordered positive spins, and the smooth spherical cover. The
first seed is \(n=0,\ G=3/14\). Set
\[
 W=G'''/G,\qquad \tau=W(0),\qquad u=G'(0),\qquad a=u/\tau .
\]
We take \(\tau\ne0\) on the non-affine sheet. Reflection exchanges the
axes and sends \((\tau,u)\) to \((-\tau,-u)\). The comparison Kerr solution
\(G_K=m+zx\) matches **both** angular momenta. Write \(N\) for the selected
non-affine solution and \(K\) for this Kerr solution.

We track the simple \(j=3\) mode at zero in the biaxially invariant
\((0,0)\) gravitational sector. It is the **second** eigenvalue on both
geometries near the seed. The lowest remains strictly between \(-1/4\)
and zero locally. The exact inertia test in [exact.py](exact.py) uses the
symmetrized Berger blocks of [transverse.md](../transverse.md). For
\(j=0,1,2,3\) all available leading principal minors at zero are positive
except the full determinants at \(j=2,3\), negative and zero respectively.
All are positive after adding \(I/4\). For \(j\ge4\), each minor in either
test has positive coefficients in \(j(j+1)-20\). The spectral separation
persists by elliptic perturbation theory.

There are analytic even functions \(a_K(\tau), a_A(\tau), a_N(\tau)\).
For all sufficiently small \((\tau,u)\) with \(\tau\ne0\), the signs of
the two small eigenvalues and of \(\Delta=A_N/A_K-1\) are as follows.

| Tilt \(a\) | \(\lambda_2(N)\) | \(\lambda_2(K)\) | \(\Delta\) |
|---|:---:|:---:|:---:|
| below \(a_K(\tau)\) | − | + | + |
| \(a_K(\tau)<a<a_A(\tau)\) | − | − | + |
| \(a_A(\tau)<a<a_N(\tau)\) | − | − | − |
| above \(a_N(\tau)\) | + | − | − |

On each dividing curve its corresponding quantity is zero. Put
\(B=910/5973,\ D=13/123750\). The curves bend as follows.

| Curve | Exact limiting tilt \(a_i(0)\) | Decimal | Coefficient of \(\tau^2\) |
|---|---:|---:|---:|
| Matched Kerr zero | \(181543/31302180\) | 0.00579969190644 | −0.00006124628146 |
| Equal area | \(40513/2086812\) | 0.01941382357395 | −0.00027293980203 |
| Non-affine zero | \(1033847/31302180\) | 0.03302795524146 | −0.00060646177134 |

The error after these two terms is \(O(\tau^4)\). Equal area is exactly at
the midpoint **at leading order only**. In particular the fixed ray
\(a=a_N(0)\) has positive \(\lambda_2(N)\) at small nonzero amplitude.
There is no explicit radius of the local theorem.

For branch order \(n=1\) on the separate symmetric slice \(u=0,\ \tau=W'(0)\), the
\(j=4\) mode instead has leading shifts
\(\pm(4050/2887027)\tau+O(\tau^2)\), plus on \(N\), minus on \(K\)
([derivation](../transverse.md#3-exact-perturbation-calculation)). The rest of this note
addresses order zero.

## 2. Fixed angular momenta and exact zero modes

Here is the geometric reason for the two spectral boundaries. Use
\((\gamma,h)\) for horizon data, \(D_i\) for the section connection and
\(k=k^a m_a\) for the rotation vector in a fixed basis of primitive
circle generators. Thus \(k^\flat=Gh+dG\), \(k\) is Killing and
\[
 \operatorname{Ric}_{ij}+D_{(i}h_{j)}-\tfrac12 h_i h_j-\Lambda\gamma_{ij}=0,
 \qquad \Delta_\gamma G=h(k)-2-2\Lambda G .
\]
In this section \(A=\int dV\) and \(J_a=\int h(m_a)\,dV\), absorbing
\(16\pi G_5\) into the Komar momenta. Thus
\(k^aJ_a=2A+2\Lambda\int G\,dV\). All variations keep the periods,
\(c\) and \(\Lambda\) fixed.

**First variation.** Identify sections by their normalized volume
coordinate \(x\) and angles of fixed period. This is the interval
coordinate of the ansatz since its volume density is constant.
Write \(H=\delta\gamma,\ t=\operatorname{tr}H=2\delta A/A\), constant
on the section, and \(S_i=\delta h_i+D^jH_{ij}\). Differentiating
\(R=|h|^2/2-D\cdot h+3\Lambda\) gives
\[
 D\cdot S-h\cdot S=\Lambda t .                                      \tag{1}
\]
Indeed \(\delta R=D^iD^jH_{ij}-\operatorname{Ric}:H\), while
\(\delta(D\cdot h)=D^i(\delta h_i-H_{ij}h^j)\) for constant \(t\).
Multiply (1) by \(G\) and integrate by parts. Since
\(k=DG+Gh^\sharp\) is Killing, the integral of \(k^iD^jH_{ij}\)
vanishes, giving
\[
 \int k^i\delta h_i\,dV=-\Lambda t\int G\,dV,\qquad
 k^a\delta J_a=2\delta A .                                         \tag{2}
\]
This identity is intrinsic to the near-horizon data.

**Gauge at fixed spins.** Suppose \(\delta J=0\), so \(t=0\).
Choose the background angles with \(\gamma_{xa}=0\), and let
\(M_{ab}=\gamma(m_a,m_b)\). Since the generators are Killing,
\(S_a=\delta h_a+\partial_x(\gamma^{xx} H_{xa})\).
An invariant angular diffeomorphism generated by \(\xi^a(x)m_a\)
preserves \(t\) and \(\delta h_a\), and adds
\(\partial_x(\gamma^{xx}M_{ab}\xi^{b\prime})\) to \(S_a\).
Solve
\[
 \gamma^{xx}M_{ab}\xi^{b\prime}=-\int_{-1}^x S_a(y)\,dy .
\]
The integral is zero at both ends by the fixed spins and smoothness.
At an axis write \(s=1\mp x\). The right side is \(O(s^2)\) in the
collapsing component, since the contraction of a smooth invariant
one-form with the vanishing generator is \(O(s)\). It is \(O(s)\)
in the other component. In a rod basis \(\gamma^{xx}\) has a simple
zero, and \(M^{-1}\) has a simple pole only in the collapsing diagonal
entry. Smooth division therefore gives smooth \(\xi^{a\prime}\).
Now \(S_a=0\), so (1) implies
\(\partial_x(G\gamma^{xx}S_x)=0\). The flux vanishes at either axis.
Thus in this gauge
\[
 \operatorname{tr}H=0,\qquad \delta h=-\operatorname{div}H .        \tag{3}
\]

**Angular equation.** For any trace-free invariant tensor \(H\), the
linearized horizon equation with the choice (3) has left side
\(\mathcal O_k^{(2)}(H/G)/2\), by the \(p=0\) specialization of
[the angular identity](../../reconstruction/hertz.md#3-angular-equations).
Equivalently, set \(f=1,\ F=r,\ J=r^2/2\) in the primitive formulas
there. The \(ij\) perturbation is \(H\), the \(vi\) perturbation is
\(-\rho D^jH_{ij}\) in Gaussian null coordinates, and the \(ij\)
Einstein residual is precisely the linearized section equation.
This substitution uses only the angular identity. It avoids division
by \(\lambda=0\) in the wave reconstruction. The opposite sign convention
for \(k\) is conjugate by angle inversion.

It follows that a fixed-spin tangent gives a zero eigenfunction
\(H/G\) whenever this \(H\) is nonzero. In both applications below
\(\delta\tau=1\), which guarantees nonvanishing. Indeed if \(H=0\)
then \(\delta h=0\). The equation
\(\operatorname{div}(DG+Gh^\sharp)=0\), linearized at fixed data,
implies \(\delta G/G\) is constant. Multiply its linearization
\(\operatorname{div}(G D(\delta G/G)+(\delta G/G)k)=0\) by
\(\delta G/G\) and integrate. This would give \(\delta\tau=0\) in
the normalized interval coordinate, unchanged by the angular shear.

**Rotation variation at a Kerr bifurcation.** We also need one
second-order area fact. At a tilted Kerr intersection take a fixed-spin
tangent of the two intersecting families, allowing linear combinations
of their tangents. For this tangent \(\delta k=0\) as a vector in the
fixed primitive basis. To see this, take any Kerr variation \(H_*,\delta_*h\)
with constant trace \(t_*\), and write \(S_*\) as in (1).
Its angular equation is
\[
 0=\tfrac12\mathcal O_k^{(2)}((H_*-t_*\gamma/3)/G)
    +D_{(i}S_{*j)}-h_{(i}S_{*j)}-\Lambda t_*\gamma_{ij}/3 .
\]
The constant trace part contributes only the last term. Pair with
\(G H\) and integrate. Self-adjointness for \(G^2 dV\)
([operator comparison](../transverse.md)) and (3) give
\[
 0=\int(G\delta h_i-H_{ij}k^j)S_*^i\,dV
   =\int\big[(\delta k)^\flat-\delta G\,h-d(\delta G)\big]\cdot S_*\,dV .
\]
Here \((\delta k)^\flat\) lowers the varied vector with the background
metric. Since \(\delta k\) is a constant combination of Killing fields,
(1) gives
\[
 0=\delta k^a(\delta_*J_a-t_*J_a/2)+\Lambda t_*\int\delta G\,dV .
\]
But \(\delta k^a J_a=2\Lambda\int\delta G\,dV\) by the integrated
warp identity at fixed spins and zero trace. Thus
\(\delta k^a\delta_*J_a=0\) for all Kerr variations. The Kerr spin
Jacobian is nonsingular near the seed, proving the claim.

## 3. The second non-affine horizon and factorization of the signs

The [analytic branch construction](../../../BIFURCATION.md) gives
\((\tau,u)\) as local coordinates because the order-zero seed
eigenfunction is constant and \(1-3G(0)\ne0\). The matched Kerr
parameters are analytic by the nonsingular spin Jacobian. Put
\[
 c_0=3/140,\qquad b=a_K(0)+c_0=213076/7825545 .
\]
Write \(O_d\) for analytic terms of total degree at least \(d\).
The [matched-spin calculation](../../../review/response-2026-12-14/area_sign.py)
and [exact.py](exact.py) give
\[
 z=u+c_0\tau+O_3,\qquad
 m(\tau,z)=\frac3{14}-\frac7{45}z^2+\frac{13}{550}\tau(z-b\tau)+O_4 .
                                                                    \tag{4}
\]
Thus \((\tau,z)\) also gives coordinates. At fixed \(z\),
\(\partial_{\tau\tau}m<0\) nearby. The projection onto spins has a
nondegenerate fold. To find the other point with the same two spins solve
\[
 \frac{m(\tau,z)-m(\nu,z)}{\tau-\nu}=0 ,
\]
extending the quotient analytically to the diagonal. The derivative
in \(z\) at the origin is \(13/550\), so the solution is an analytic
symmetric function \(z=z(\tau,\nu)=b(\tau+\nu)+O_3\).
Equivalently \((\tau,\nu)\) are local coordinates on the selected sheet,
with exchange of the two solutions given by swapping them. By strict
concavity there is no third root on this sheet locally. If \(\nu=\tau\)
the two roots coalesce. If \(\nu=0\) the other root is Kerr itself.
For \(z=0\), reflection exchanges the two roots. These counts concern
the normalized local families with ordered axes, without a global
multiplicity claim.

Here are the exact vanishing sets of the small eigenvalues in a
sufficiently small neighborhood.

* On \(\tau=0\) the non-affine family meets Kerr. Subtract from its
  \(\partial_\tau\) tangent at fixed \(z\) the Kerr tangent with the
  same spin variation. The resulting fixed-spin linearized solution
  has \(\delta\tau=1\). By §2 the common horizon has a zero mode.
  The matched Kerr horizon is also on this intersection if \(\nu=0\).
* On \(\tau=\nu\), \(\partial_\tau m|_z=0\), so the non-affine tangent
  at fixed \(z\) itself satisfies the fixed-spin condition and gives
  a zero mode.

The small eigenvalues are analytic by simplicity. The
[known shifts](../transverse.md#3-exact-perturbation-calculation) are
\(B(a-a_N(0))\tau^2\) on \(N\) and \(B(a_K(0)-a)\tau^2\) on \(K\) at
leading order. Since \(a_N(0)=a_K(0)+b\), these shifts and the two
analytic divisibilities just proved imply
\[
 \begin{aligned}
 \lambda_2(N)&=\tau(\nu-\tau)\,[Bb+O_2],\\
 \lambda_2(K)&=-\tau\nu\,[Bb+O_2],\\
 \lambda_2(\text{partner})&=\nu(\tau-\nu)\,[Bb+O_2].
 \end{aligned}                                                     \tag{5}
\]
Each bracket is strictly positive locally. This excludes additional
nearby zeros, including along paths that approach a dividing curve
to arbitrarily high order.

**Area at the same spins.** Evaluate the two areas along the families
\(N(\tau,z)\) and its Kerr match. They agree at \(\tau=0\), as do their
first derivatives by (2). There the difference of their tangents
has zero spin variation, hence zero rotation-vector variation by the
last part of §2. Differentiating (2) along each curve shows equality
of the second area derivatives as well, since the spin functions agree
identically. Therefore \(\Delta\) is divisible by \(\tau^3\) as an analytic
function of \((\tau,z)\). The [quartic area coefficient](../../../review/response-2026-12-14/README.md)
\(D(a_A(0)-a)\), with \(a_A(0)=a_K(0)+b/2\), gives
\[
 \Delta(\tau,\nu)=\tau^3[Db(\tau/2-\nu)+O_3].
                                                                    \tag{6}
\]
Moreover,
\[
 \Delta(\tau,\nu)-\Delta(\nu,\tau)
 =(\tau-\nu)^3(\tau+\nu)\,[Db/2+O_2].                              \tag{7}
\]
Indeed the difference is odd in \(\tau-\nu\) at fixed sum.
Its first derivative in that direction vanishes on the diagonal by
(2), because the spins are symmetric in the two arguments.
Reflection sends \((\tau,\nu)\) to \((-\tau,-\nu)\) and preserves the
areas, giving the remaining factor \(\tau+\nu\).

Since \(\partial_u\nu=1/b+O_2>0\), the roots \(\nu=0\),
\(\nu=\tau/2+O(\tau^3)\) from (6), and \(\nu=\tau\) are analytic odd
graphs in \(u\) over \(\tau\). Dividing by \(\tau\) gives the three even
tilt curves in §1. This proves the sign diagram, also for unbounded
\(a\) if \((\tau,u)\) remains sufficiently small. In particular
\(\lambda_2(N)>0\) requires \(\nu/\tau>1\), so both other small
eigenvalues are negative by (5). Equations (6) and (7) show that
\(N\) then has strictly less area than either of the other horizons.

## 4. Exact curvature of the three dividing curves

[exact.py](exact.py) computes a higher Taylor term on each limiting ray.
It combines the regular polynomial recurrence in
[area_sign.py](../../../review/response-2026-12-14/area_sign.py) with
the full harmonic residual checks in
[transverse_shift.py](../transverse_shift.py). It matches the two
squared spins to the same Taylor order. All arithmetic in these tests
is rational. If a quantity divided by \(\tau^p\) has leading term
\(L(a-a_i(0))\), its root has quadratic coefficient
\(-C_{p+2}(a_i(0))/L\), where \(C_{p+2}\) is the next coefficient of
the undivided quantity. The values below are rounded for display.

| Quantity | \(p\) | \(L\) | \(C_{p+2}(a_i(0))\) |
|---|---:|---:|---:|
| \(\lambda_2(K)\) | 2 | \(-B\) | \(-9.3310088946252\,10^{-6}\) |
| \(\Delta\) | 4 | \(-D\) | \(-2.8672464051364\,10^{-8}\) |
| \(\lambda_2(N)\) | 2 | \(B\) | \(9.2395816494799\,10^{-5}\) |

As an independent algebraic test, the script also solves the spin fold
\(\det\partial(m,z)/\partial(\tau,a)=0\) and the Kerr resonance
\(m(\tau,z)=m(0,z)\) to the same order, after removing the seed factors.
Both spectral root coefficients agree exactly with these calculations.

## 5. Finite amplitudes

![Tilt boundaries for the small eigenvalues and area](map.png)

The sampled signs follow the local diagram. These statements away from
the seed are observations, without certified interpolation or a proof
that no further roots occur between samples.

| \(\tau\) | \(a_K\) | \(a_A\) | \(a_N\) | \(\lambda_1(N)\) at \(a_N\) |
|---:|---:|---:|---:|---:|
| 0.5 | 0.00578439 | 0.01934549 | 0.03287552 | −0.24817313 |
| 1 | 0.00573853 | 0.01913928 | 0.03240867 | −0.24831647 |
| 2 | 0.00555618 | 0.01829962 | 0.03042358 | −0.24920256 |
| 2.5 | 0.00542077 | 0.01765898 | 0.02885425 | −0.25019156 |
| 3 | 0.00525720 | 0.01687046 | 0.02690901 | −0.25174861 |

At \(\tau=1,\ a=0.04\), the scaled spins are approximately
\((1.02027593,2.42227245)\). Solving for the other non-affine member
gives \((\nu,a')\simeq(1.28881235,0.02618261)\). Six such comparisons
are stored in [partners.csv](partners.csv).

| Same spins | \(\lambda_2\) | \(A/A_K-1\) |
|---|---:|---:|
| Selected non-affine | +0.001222173 | \(-2.40714\,10^{-6}\) |
| Partner | −0.001555331 | \(-2.32337\,10^{-6}\) |
| Kerr | −0.005459561 | 0 |

There is an important qualification. On the new zero curve the
**different** eigenvalue \(\lambda_1(N)\) reaches \(-1/4\) near
\((\tau,a)=(2.420347416,0.02913037217)\)
([three discretizations](intersection.csv)). At \((2.5,0.03)\),
\(\lambda_2(N)=+0.00150113\) and \(\lambda_2(K)=-0.02979418\),
but \(\lambda_1(N)=-0.25047815\). Losing a small negative mode can
coexist with another mode below the effective bound.

For this neutral small mode the stationary powers obey
\(p(p+1)=\lambda\). A small negative value gives two negative exponents.
A small positive value gives one positive exponent. Its generally
fractional power need not be smooth at an extremal horizon. These
local tests cannot establish a preferred state, nonlinear stability,
or an asymptotically AdS black-hole exterior. In particular the
[boundary response](../../exterior/driven/README.md#what-this-implies-for-the-sign-comparison)
separates these same-spin horizons perturbatively by the imposed rotation
at infinity.

### Computation and reproducibility

* [integral.py](integral.py) solves for \(w=W/\tau,\ v=G''/\tau\).
  It enforces \(v=v(0)+\int_0^x Gw\), \(w(0)=1\),
  \(10v+Qw'+3Q'w=0\), with \(G'(0)=a\tau\) and \(Q''=6G-2\)
  integrated twice using the two endpoint values of \(Q\). This
  discretization uses degrees \(N,N-1\) for \(v,w\) at \(N+1\)
  Chebyshev extrema. Axis charges are matched to both Kerr spins.
* [scan.py](scan.py) uses \(N=48\) and the [weak angular solver](../fourier.py)
  at degree 32. The [grid](grid.csv) has 24 amplitudes
  \(\tau=1/8,\ldots,3\) and 17 tilts from \(-0.005\) to \(0.035\)
  in steps of \(0.0025\). [curves.csv](curves.csv) records direct
  bracketed roots. Independent roots use the determinant of the
  logarithmic-spin Jacobian via implicit differentiation, and a
  bordered solve of the linearized Kerr equation for normalized \(w\)
  with an added forcing \(\beta x\) set to zero. These agree with
  the direct spectral roots to within \(4\,10^{-11}\) in tilt on
  the 24 rows. Area near zero amplitude is more sensitive to
  floating-point cancellation.
* [check.py](check.py) recomputes seven points via
  [80-digit collocation and spin quadrature](../backgrounds.py) and the
  [strong angular equations](../transverse.py), evaluated in double
  precision after profile conversion. In [checks.csv](checks.csv)
  the maximum absolute change among the first three eigenvalues is
  below \(2\,10^{-11}\), the largest strong residual below
  \(1.6\,10^{-9}\) and the maximum relative spin change below
  \(4.5\,10^{-13}\). These are convergence diagnostics, without
  rigorous error enclosures.

* [independent.py](independent.py) rechecks all 408 rows with
  [real tensor harmonics](../weyl.py) and direct numerical integration of
  the twist and Komar densities. It shares the integral profile method
  and Kerr inverse with the scan. The signs agree on every row. The
  largest changes in the first three eigenvalues, relative spins and
  absolute area ratio are below \(1.9\,10^{-11}\), \(1.4\,10^{-13}\) and
  \(1.7\,10^{-14}\) respectively.

Run from this directory with Python, SymPy, NumPy, SciPy, mpmath and
Matplotlib. The scripts use the repository's existing modules and the
review response directory. The scan rewrites the numerical CSV files.

~~~sh
python3 -B exact.py
python3 -B scan.py
python3 -B check.py
python3 -B independent.py
python3 -B plot.py
~~~
