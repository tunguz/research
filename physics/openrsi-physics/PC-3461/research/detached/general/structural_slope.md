# An all-order comparison with the Kerr profile at the same slopes

For a regular ordered negative-Λ profile use units \(c=1,\Lambda=-1\).
Fix the number \(n\) of interior zeros of \(W=G^{(3)}/G\)
and the sign of \(W\) at the left end. A detached component is a
connected component of the non-affine profiles, varying \(K>0\)
and the slope ratio, whose closure misses the regular affine
resonance curve. The [attachment theorem](../../../BRANCH_TOPOLOGY.md#components-when-k-varies)
gives a unique component of this sign reaching that curve.

Normalize the sum of the two inward slopes to **one**. Write
\[
    Q'(0)=1-h,\quad Q'(\ell)=-h,\qquad
    T=\tfrac23\log K,\quad U=\log(G^2P),\quad y_i=U_i-T.
\]
Thus \(0<h<1\). In unit interval variables the slope vector is
\(k=((1-h)/\ell,h/\ell)\). Define the same-slope Kerr comparison
\[
 m=\frac{2-1/\ell}{6},\quad q=\frac{1-2h}{2\ell},\qquad
 A(\ell,h)=\frac23\log\big[8m(m^2-q^2)(1-2m)((1-m)^2-q^2)\big].
\]
The [sharp angular inequality](../../../ADS_ANGULAR.md) says \(T<A\)
on every non-affine match.

**Main result.** Consider the single function
\[
  F=\tfrac23\log(K/K_{\rm aff}^{\sqrt2})=T-\sqrt2\,A.
\]
Every detached component must contain a local maximum of \(F\).
At **each order**, all such maxima lie in a compact subset of
the positive non-affine interior and have only finitely many values.
[Section 5](#5-excluding-the-boundary-at-every-order) proves this
even for maxima on attached families and at singular matches.
The compact set may depend on the order and has no explicit numerical
bounds here.

**Follow-up.** Universal exclusion of these maxima is false. The
[order-four certificate](hessian_census.md) proves an interior
strict maximum, and the [large-order construction](hessian_vertex.md)
gives strict maxima on the component reaching Kerr. These examples
pass the full two-dimensional curvature test. The necessary condition
above still holds. A [modified objective](hessian_tilt.md) avoids
these examples.

**Theorem.** At every finite order, a detached signed component
must have at least one of the following properties.

1. Some regular profile has a singular matching equation
   \(d\theta=0\). This requires four zero integrals of a specified
   nonzero field in Section 3.
2. **For every \(\gamma>0\)** there is a profile with a regular
   tangent \(Y\) satisfying
   \[
   \begin{split}
   d\ell(Y)&=1,\quad dh(Y)=0,\quad dT(Y)=\gamma A_\ell>0,\\
   d(U_L-U_R)(Y)&=\gamma A_h,\\
   \int_{\mathbb R}\sum_i C_i Z_i^3\,d\sigma
      &\ \ge -\gamma A_{\ell\ell}
        > \frac{\gamma}{2\ell^4}.                              \tag{1}
   \end{split}
   \]
   Here \(Z_i=\delta_Y\log|C_i|\) in the log equations below.
   Different values of \(\gamma\) require different profiles.
   In increasing order of \(\gamma\), **both** \(A\) and \(T\)
   at these maximizing profiles strictly decrease.

There is no compactness assumption on the detached component.
One may take, for instance, \(\gamma=2\) and test for twice the
Kerr response at the same slopes. Only two linear initial value
solutions from one end are needed to test (1) at a profile.
The test is necessary. No global upper bound on this response or
exclusion of the singular alternative has been proved.

## 1. The two variables and the maximizing tangent

With \(s=1/\ell\) and \(h\) fixed, \(A\) is a constant plus \(2/3\)
times the sum of the logarithms of six positive affine factors
\(m,m+q,m-q,1-2m,1-m+q,1-m-q\).
Positivity follows from the [slope inequalities](../../../ADS_PENCIL.md).
The derivative in \(s\) vanishes at zero. The term from \(m\) alone
gives \(-A_{ss}>1/6\) for \(s>0\). Consequently
\[
 A_\ell=-s^2A_s>0,\qquad
 -A_{\ell\ell}=-s^4 A_{ss}-2s^3 A_s>s^4/2 .
\]
In unit interval coordinates \(k\), \(A\) is also strictly concave
with negative definite Hessian, since the factors are affine and
their gradients span the plane.

On a detached component the function \(T-\Phi(\ell,h)\) attains
a maximum whenever \(\Phi\) is smooth on the slope domain and
bounded on the component. Indeed the component is closed in its
completed order and [compact above every positive cutoff](../../../COMPACTNESS.md).
All [possible limits at zero](../../../AXIS_PARITY.md#5-extending-the-cubic-exclusion-test-to-zero-angular-constant)
are C–C. In this normalization
[their length is two](../../../DETACHED_CONNECTIVITY.md#1-the-cc-zero-set)
and both slopes are strictly positive. Thus the limiting \(m=1/4\)
and \(|q|<1/4\) keep the affine comparison finite. In particular
\(\Phi=\gamma A\) is bounded, and \(T-\Phi\to-\infty\) at escape.

At a smooth maximum the local matching surface belongs to the
component. Use the [Lagrangian immersion](../../../INTERIOR_SUPPORT.md#5-the-full-cubic-and-an-exclusion-by-its-discriminant)
in \((y,k)\), for which \(dT=k\cdot dy\). With \(\Phi\) regarded
also as a function of \(k\), the vector
\[
                 (dy,dk)=(-\nabla_k\Phi,-k)/\ell
\]
is symplectically orthogonal to the tangent plane since
\(d(T-\Phi)=0\) on that plane. It therefore belongs to the plane.
Its preimage \(Y\) has
\[
 d\ell(Y)=1,\quad dh(Y)=0,\quad
 dT(Y)=\Phi_\ell,\quad d(y_L-y_R)(Y)=\Phi_h .                \tag{2}
\]
This argument works even at a fold of the projection onto slopes.
If the same profile maximized for two different multipliers, the
differentials would force \(dA=0\) on the plane, contradicting
\(dA(Y)=A_\ell>0\). Comparing the two strict maximum inequalities
for \(0<\gamma_1<\gamma_2\) gives
\[
    \gamma_1(A_1-A_2)<T_1-T_2<\gamma_2(A_1-A_2),
\]
proving the ordering. Existence of multiple maximizers at a single
multiplier causes no problem.

## 2. Curvature from one bounded field

Take conformal time \(dx/d\sigma=Q\), with a smoothly chosen origin.
Use the [log equations](../../../SLOPE_INDEX.md#1-a-symmetric-system-from-the-cumulative-densities)
\[
 C=(-4Q,6QG,QP/G,QK/(GP^2)),\quad X_i=\log|C_i|,\quad X''=M C,
 \qquad M=\begin{pmatrix}
 1/2&1&0&0\\1&4/3&1&0\\0&1&-2&1\\0&0&1&-2
 \end{pmatrix}.
\]
Primes here mean time derivatives. Set
\[
 E=\tfrac23(-6,3,2,1),\quad \eta=(0,1,-1/3,-2/3).
\]
Then \(ME=0,\ M\eta=\mathbf1\), and both vectors sum to zero.
Up to additive universal constants, \(E\cdot X=T\) and
\(\eta\cdot X=U-T\). Integrating the log fluxes gives
\[
                \int_{\mathbb R} C\,d\sigma=\ell E-\eta .     \tag{3}
\]
For example the second entry is \(6\int G\,dx=2\ell-1\).
The other two positive entries are
\(2\ell-2\int G\,dx\) and \(2\ell-4\int G\,dx\).

Let \(Z=\delta_Y X\) and let \(F\) be the primitive of
\((C_i Z_i)_i\) from the left. Both slopes are stationary, so
\(Z\) is bounded at both ends, \(Z'=MF\), and \(F(+\infty)=E\).
In particular
\[
 \int\mathbf1\cdot F\,d\sigma
      =\eta\cdot[Z]_{-\infty}^{+\infty}=-\Phi_h.                 \tag{4}
\]

There is an exact comparison with **any** other regular profile in
this normalization. Put hats on its variables, choose any relative
time shift, write \(\Delta=\widehat X-X\) and let \(B\) be the
primitive of \(\widehat C-C\) from the left. Then
\(\Delta'=MB-(\widehat h-h)\mathbf1\). Symmetry of \(M\) gives
\[
 (Z\cdot B-F\cdot\Delta)'=
 \sum_i C_i Z_i(e^{\Delta_i}-1-\Delta_i)
            +(\widehat h-h)\mathbf1\cdot F .
\]
At the right end \(B\to(\widehat\ell-\ell)E\), and
\(E\cdot\Delta=\widehat T-T\). The linear growth of \(\Delta\)
causes no boundary term against the exponentially small tails.
Together with (4) this proves
\[
 \boxed{\displaystyle
 \int\sum_i C_i Z_i(e^{\Delta_i}-1-\Delta_i)\,d\sigma
 =T-\widehat T+\Phi_\ell(\widehat\ell-\ell)
                          +\Phi_h(\widehat h-h).}              \tag{5}
\]
In particular the integral is strictly **negative** for the affine
comparison at identical slopes and length, regardless of time shift.

For any smooth matching curve with tangent \(v\) at this point,
differentiate (5) twice in the hatted profile. Cap slopes stay
positive locally, so a polynomial times a decaying exponential
dominates the first two integrand derivatives. With
\(\xi=\delta_v X\) and \(w=(d\ell(v),dh(v))\), the maximum gives
\[
 \int\sum_i C_i Z_i\xi_i^2\,d\sigma
   =-(T-\Phi)''_{\rm curve}-w^{\mathsf T}\nabla^2_{\ell,h}\Phi\,w
   \ \ge -w^{\mathsf T}\nabla^2_{\ell,h}\Phi\,w.               \tag{6}
\]
Taking \(v=Y\) proves (1). Translation freedom is harmless because
(5) is independent of the relative time origin. Equation (6)
also tests the whole tangent plane using only first variations.

## 3. Two columns from one axis

For a vector \(u\) solve
\[
     z''=M\operatorname{diag}(C)z,\qquad z(-\infty)=u,
     \quad z'(-\infty)=0,\qquad
     B(u)=\int\operatorname{diag}(C)z\,d\sigma .
\]
These are ordinary Volterra data at the decaying end. The solutions
grow at most linearly at the other end by the integral equation and
the finite first absolute moment of \(C\). Fix the left time gauge
by setting the first entry of the incoming variation to zero.
Use the two vectors
\[
 H=(0,1,-3,3),\qquad V=(0,0,p+2j/3,-j/3-2p),
 \quad p=\ell A_\ell+hA_h,\quad j=\tfrac32 A_\ell .
\]
Here \(V\) is chosen to have \(\eta\cdot V=p,\ E\cdot V=A_\ell\).
Indeed the two equations for its last two entries are
\(-V_3-2V_4=3p,\ 2V_3+V_4=j\) in one-based numbering.
The common kernel with zero first entry is spanned by \(H\).

A singular match requires \(B(H)=0\). The field with incoming
value \(H\) is the left \(h_L=-\tfrac12\log P_L\) variation at
fixed \(T,U_L\) and fixed left inward slope. At \(d\theta=0\)
it is regular and fixes both normalized slopes by the
[cap differential](../../../INTERIOR_SUPPORT.md#endpoint-calculation).
Hence it fixes the length as well and all four totals in (3).

For \(\Phi=\gamma A\), the endpoint first law and (2) give
\(dy_L(Y)=\ell\Phi_\ell+h\Phi_h=\gamma p\).
At a smooth support this and (3) give the necessary
linear test
\[
               \gamma B(V)+\rho B(H)=E                         \tag{7}
\]
for some real \(\rho\). The cubic uses the corresponding field
\(Z=\gamma z_V+\rho z_H\). When \(B(H)\ne0\), orthogonal
projection perpendicular to this column eliminates \(\rho\).
Equation (7) must hold as a **vector**, even if one scalar
projection has already determined the multiplier.

## 4. Two consequences

* If there is no nonzero regular field fixing \(K\) and both unit
  interval slopes anywhere on a detached component, then at every
  maximum above, \(k\) gives regular local coordinates. Otherwise
  a vector in the kernel of \(dk\) also annihilates \(dT\) there.
  For any \(\gamma>0\) and any \(p\in\mathbb R^2\), apply the same
  argument to \(\Phi=\gamma A+p\cdot k\). Then
  \[
    \nabla_k(T-\gamma A)=p,\qquad
    \nabla_k^2T\preceq\gamma\nabla_k^2 A\prec0 .
  \]
  Thus the gradient of the difference must cover the **whole plane**
  at strictly concave points of \(T\), possibly on different local sheets.
* Even allowing \(K\) to vary, **every** detached component has a
  nonzero field fixing both unit interval slopes and
  \(U_L-U_R\). If there is a singular match take the field above.
  Otherwise maximize \(|\ell-2|\), which tends to zero at escape.
  If identically zero, take any point. At this extremum \(d\ell=0\).
  In unit interval coordinates apply symplectic orthogonality to
  \(k_1+k_2=1/\ell\). It gives \(dk=0,dy=(1,1)\), hence
  \(dT=1/\ell\). This extends the applicability of the
  [fixed-slope operator with variable angular constant](../../../MODE_INDEX.md#1-the-exact-linear-problem)
  to escaping components. The fixed-\(K\) condition for
  [compact components](../../../INTERIOR_SUPPORT.md#6-an-unconditional-regular-variation-fixing-both-slopes)
  is a different constraint.

[Exact checks](structural_slope.py) cover the algebra, including the
normalization and signs of (5) and (6). These results are written
proofs outside Lean.

## 5. Excluding the boundary at every order

Consider the family of objectives
\[
       F_{\gamma,\beta}=T-\gamma A+\tfrac12\beta(h-1/2)^2,
       \qquad \gamma>1,\quad \beta\ge0 .                         \tag{8}
\]
Every detached component has such a local maximum on the full
non-affine matching set of its order and sign. This follows from
Section 1 and local connectedness of the analytic set. It applies
even when the maximizing match is singular. The simplest choice for
the following two exclusions is \(\gamma=\sqrt2,\ \beta=0\).

**Kerr exclusion.** At each regular affine resonance of **any**
order there is a neighborhood with no such local maximum on the
non-affine sheet. The neighborhood can be chosen simultaneously
for all \(\gamma>1,\ \beta\ge0\).

Indeed the [exact quadratic gap](../../../ADS_ANGULAR.md#3-exact-gap-and-transverse-nondegeneracy)
on the local analytic sheet gives coordinates \((h,u)\) in which
\[
       T-A=-u^2 .
\]
To see this, \(A-T\) is the squared amplitude times a strictly
positive analytic factor, so take the signed amplitude times its
analytic square root. On the resonance curve the tilt parameter
in the [bifurcation theorem](../../../BIFURCATION.md#1-the-statement)
is \(\tau=1-2h\), hence replacing tilt by \(h\) preserves local
invertibility. Write \(\mathcal A(h,u)=A(\ell(h,u),h)\).

Along \(u=0\) we have \(s=1/\ell=2b_n(\tau)\).
It is nondecreasing in \(|\tau|\) by the
[monotonicity of the affine eigenvalues](../../../BIFURCATION.md).
At fixed \(s\), \(A\) strictly decreases with \(|\tau|>0\)
with nonzero derivative, by its two factors involving \(q^2\),
and has strictly negative second derivative at zero tilt.
Also \(A_s<0\). Thus for \(h\ne1/2\)
\[
      (h-1/2)\mathcal A_h(h,0)<0,
\]
and \(\mathcal A_{hh}(1/2,0)<0\) since \(s\) is even and
minimized there. The first strict inequality persists in a
neighborhood of each tilted point and the second persists near
the center. At fixed \(u\) the function in (8) is
\[
   -u^2-(\gamma-1)\mathcal A(h,u)+\tfrac12\beta(h-1/2)^2 .
\]
It has nonzero first derivative in the tilted neighborhoods and
strictly positive second derivative in the central one. Neither
permits a local maximum. This uses both slope directions, and
requires no estimates on the lengths of oscillatory profiles.
For \(\gamma=1,\beta=0\) the derivative in \(u\ne0\) suffices.

**Small angular constant at comparable slopes.** Fix \(n\) and
\(0<\delta<1/2\). For every irrational \(\gamma>1\) there is a
positive angular cutoff below which (8) has **no local maximum**
on any non-affine match with \(\delta\le h\le1-\delta\).
This holds for \(\beta\) in any fixed bounded interval. At a C–C
limit it holds for every fixed real \(\gamma\), with no irrationality
requirement. Extrema here are in the full matching set, without
cutting it at the two slopes.

Use the [compact analytic jet charts](../../../ADS_COMPONENTS.md#3-finite-topology-all-the-way-to-zero-with-comparable-slopes)
at this order. Put \(X_0=K,\ Y_0=K_{\rm aff}\), so
\(0<X_0<Y_0\) on the non-affine set. Both functions and \(h\)
are globally subanalytic in these charts. One can include their
graphs in the jet set. On each piece of a finite smooth definable
decomposition, stationarity on the piece requires
\[
   Y_0\,dX_0-\gamma X_0\,dY_0
       +\tfrac32\beta X_0Y_0(h-1/2)\,dh=0                       \tag{9}
\]
on its tangent space. This is a definable condition, including
on lower-dimensional pieces. No definability of an irrational
power at zero is needed.

If such points accumulate at \(X_0=0\), take a piece with this
property and use [analytic curve selection](../../../TRANSITION_DIAGRAM.md)
on its stationary set, adjoining \(\beta\) as a bounded parameter.
On the resulting arc with parameter \(v\downarrow0\),
\(X_0=c v^p(1+O(v))\), \(Y_0=e v^q(1+O(v))\), with
\(c,e>0\), integers \(p>0,\ q\ge0\). Project the arc derivative
to the tangent of the profile piece in (9). Divide by \(X_0Y_0\)
and multiply by \(v\). The last term tends to zero because the arc
is analytic through zero. Thus
\[
                            p=\gamma q .
\]
This is impossible for irrational \(\gamma\), or for any
\(\gamma\) if \(q=0\), as at C–C. The same proof allowing
\(\gamma\) to vary in a compact interval shows that only finitely
many limiting exponents are possible there. Indeed their set is
definable by closure and projection of (9), and contains only
rationals. A definable subset of the line containing no interval
is finite.

### The other end of the slope range

At fixed order, orient the **smaller** slope on the left and write
\(a=1-h\to0\). This is allowed since (8) is reflection invariant.
For the three possible [large ratio charts](../../../SLOPE_ARCS.md#2-the-complete-set-in-the-region-of-large-ratio),
write \(D_\epsilon=\epsilon\partial_\epsilon\) at fixed \(\rho\).
We claim the uniform formula
\[
 \boxed{\displaystyle D_\epsilon\log K_{\rm aff}=1+o(1),\qquad
 D_\epsilon F_{\gamma,\beta}=\tfrac23(2-\gamma)+o(1).}          \tag{11}
\]
In particular the choice \(\sqrt2\) also excludes these ends.
Here \(K_{\rm aff}=\exp(3A/2)\) is positive on the open chart.
Uniformity includes approaching the sides arbitrarily fast.

Indeed, in a chart of type \(\alpha\) we have
\[
 K=\Omega_\alpha^2\epsilon^2(1-\rho^2),\qquad
 a=c\epsilon(1+o(1)),\quad c>0,\quad -1<\rho<1.
\]
The error for \(a\) tends to zero with the derivatives through
order two in \(D_\epsilon,\partial_\rho\) by the cited chart.
Use unit inward axis jets \((g,p,D)\), with \(K=2gpD\).
Two are constant positive multiples of
\(\epsilon(1\pm\rho)\) times factors tending to one, and the
third tends to a positive constant. This follows from the
[exact small factors](../../../ADS_PASSAGE.md#the-regular-shooting-variables)
and inversion of the active jet. The errors after removing the
explicit factors tend to zero with the same derivatives, by the
[weighted passage bounds](../../../ADS_PASSAGE.md#4-the-passage-estimate).
Since \(U_L=2\log g+\log p\), write
\[
 U_L=d_-\log(\epsilon(1-\rho))+d_+\log(\epsilon(1+\rho))+Z_L,
 \qquad(d_-,d_+)=(1,0),(2,0),(2,1)                           \tag{12}
\]
in types \(0,1,2\), respectively. The active jets are \(g,p,D\)
respectively. The factor with \(1-\rho\) belongs to \(p\) in
type zero and to \(g\) in the other two types, by the singular
coefficient in (3) of the passage proof. The regular remainder
\(Z_L\) tends to a constant with the indicated derivatives.

At the [opposite end](../../../ADS_PASSAGE.md#the-section-approached-from-the-opposite-end)
we have \(U_R=2\log K+Z_R\), where \(Z_R=-\log(4p_R D_R^2)\)
is analytic in the matched section data at the limit. Indeed both
jets have strictly positive limits there. The outgoing coordinates
transverse to the reference curve are
\(j=c_j\epsilon\rho+o(\epsilon)\), a second coordinate
\(O(\epsilon^\kappa)\) with \(\kappa>1\), and \(K=O(\epsilon^2)\)
by (13) in the passage proof. The remaining displacement is an
analytic function of these three coordinates by transversality
of the exterior root. Thus \(Z_R=C+c_R\epsilon\rho+o(\epsilon)\)
through two weighted derivatives by the holomorphic bounds at the
end of the passage proof, shrinking the parameter neighborhoods.

Set \(V=D_\epsilon-\rho\partial_\rho\). This kills
\(\epsilon\rho\), and \((1-\rho^2)V\log K=2\).
Applying the [first variation](../../../ADS_VARIATION.md) to
\((1-\rho^2)V\) yields the exact formula
\[
 \frac{4(\ell-2+3a)}{3a}
   =d_-(1+\rho)+d_+(1-\rho)
    +(1-\rho^2)\left(V Z_L+\frac{1-a}{a}V Z_R\right).           \tag{13}
\]
The bracket tends uniformly to zero with one \(D_\epsilon\)
derivative, since \(V Z_R=o(\epsilon)\). In particular its
coefficient already contains the vanishing side factor if
\(d_+=0\). This avoids division by a small uncontrolled difference.
At the sides A, B, C, the values of \((\ell-2+3a)/a\) are
\(0,3/2,3\), as also follows from the
[simple-end positions](../../../ADS_COMPONENTS.md#2-the-possible-limits).

Finally \(m+q=(\ell-2+3a)/(3\ell)\), and the prefactor of
\(m+q\) in \(K_{\rm aff}\) tends to \(1/4\) at
\((m,q)=(1/4,-1/4)\). It follows that
\[
 K_{\rm aff}=\frac{a}{32}
             [d_-(1+\rho)+d_+(1-\rho)](1+o(1))
\]
with one weighted radial derivative on the relative error.
This proves (11) everywhere on the open chart.

**Consequence for the entire order.** With \(\gamma=\sqrt2\) and
fixed \(\beta\ge0\), **all** local maxima on the non-affine set,
including those on the attached component, lie in a compact subset
of its positive non-affine interior. Indeed a sequence tending to
zero would have comparable slopes along a subsequence or approach
one of the charts of (11). The first part of Section 5 excludes
approach to every regular resonance above zero. Positive-strip
compactness gives the assertion. There are only finitely many
local maximum **values** at a fixed order. On this compact part
the logarithms are restricted analytic, the local maximum condition
is definable using slightly larger compact charts, and a definable
path of local maxima has constant
value by one-variable monotonicity. There are finitely many
definably connected pieces. This does not assert a finite number
of maximizing profiles. All bounds here can depend on the order.

## 6. Why a scalar test can miss the obstruction

Write \(\Phi=\gamma A-\beta(h-1/2)^2/2\). At a smooth support where
\((\ell,h)\) are local coordinates, take also \(v=\partial_h\)
in (6). Its necessary bound is
\[
    \int\sum_i C_i Z_i(\delta_v X_i)^2\,d\sigma
                         \ \ge -\gamma A_{hh}+\beta .           \tag{10}
\]
The mixed entry must also satisfy the positive semidefinite matrix
test (6). For nonzero \(\beta\), replace \(\gamma A_h\) in (1)
by \(\gamma A_h-\beta(h-1/2)\) and adjust the incoming vector using
(2). The length inequality is unchanged.

[The driver](structural_slope.py) checks the mass and tangent
normalizations, the chord on the full homogeneous family and its
cubic with arbitrary time translation. It then uses the five
non-affine symmetric order-one entries of the stored
[profiles](../../spectrum/profiles.json). In each case it fits
\(\gamma\) by (7) with \(\beta=0\) and computes both diagonal
entries of the matrix in (6) after moving the right side to the
left. For the second field, the dilation \(-2(2\mathbf1+\sigma X')\)
changes the left slope by \(-1\), as required for \(dh=1\). Its
total mass variation is \(-2(\ell E-\eta)\). Three zero-incoming-slope
solutions cancel this mass variation, giving stationary length.
The mixed terms vanish by reflection in the symmetric gauge.

| Stored profile | Fitted \(\gamma\) | Length margin | Tilt margin |
|---|---:|---:|---:|
| n1_−0.1 | 1.06604 | 9.6165 | −0.23023 |
| n1_−0.6 | 1.38452 | 8.7077 | −1.3436 |
| n1_0.1 | 0.93314 | 10.022 | 0.23290 |
| n1_0.6 | 0.58564 | 11.156 | 1.4402 |
| n1_1.37258 | approximately 0 | 13.328 | 3.4645 |

These are floating-point diagnostics. The residuals of (7) were
below \(5\cdot10^{-13}\). The first two examples illustrate the
importance of the second direction. They pass the scalar curvature
bound for their fitted multipliers above one and fail (10).
The other examples lie outside the chosen multiplier range.
The table gives no interval or global sign guarantee.

### A stationary point at the proposed multiplier

The same driver solves for \((g,P_L,K)\) near the second profile
with \(h=1/2\) and \(\gamma=\sqrt2\) imposed. The fitted values are
\[
 (0.2674739455502,\ 0.3983252225514,\ 0.03846560646536),
 \qquad \ell=2.596979735634 .
\]
The negative Hessian of \(F\) in \((\ell,h)\) has estimated diagonal
entries \(8.6272654,-1.4477262\). The mixed term vanishes by
symmetry. As a separate numerical check, the driver solves the
nonlinear matching equations again on both sides in each direction,
fixing the new length and slope independently. It computes the
negative central second differences of the objective itself.

| Step | Length | Tilt |
|---:|---:|---:|
| 0.0002 | 8.627356 | −1.447722 |
| 0.0001 | 8.627291 | −1.447723 |

This is evidence for a **saddle** on the known order-one family.
It shows why searching only for stationary points or checking
one second derivative could be misleading. The two evaluations
share the same numerical integrator. The later [interval proof](hessian_symmetry.md)
certifies this saddle and five more at higher odd orders.

Run from the PC-3461 directory with SymPy, NumPy and SciPy.

~~~sh
python3 -B research/detached/general/structural_slope.py
~~~
