# Two moments that any detached component must cancel

Use ordered axes, \(\Lambda=-1,\ c=1\), regular non-affine profiles,
\(K>0\), and free endpoint slope ratio. This test takes **no order as
input**. It is a necessary condition for detachment.
The [high-order calculation](moment_obstruction.md#2-why-the-unmodified-moments-cannot-be-excluded)
now proves simultaneous vanishing even at strict local maxima
on attached profiles. See [the modified pair](moment_obstruction.md)
and [the single-derivative alternative](equal_switch.md) for
conditions that remain useful for exclusion.

## The test

Mark the left axis and set \(g=G_L,\ p=P_L,\ D=K/(2gp)\).
Now shoot **from the right**, in volume coordinate \(x\) increasing
from right to left. Normalize that end to \(x=0,\ Q_x=1\). Let the
other end be \(x=\ell\), with inward slope \(k_L>0\).
Use just one variation of the right data,
\[
 (\dot g_R,\dot p_R,\dot D_R)=(g_R,-2p_R,D_R).
\]
It keeps \(K\) and \(U_R=\log(g_R^2p_R)\) fixed. Use the linearized
equations on the open interval, without imposing a return condition.
In particular \(H=\dot G\) is taken at **fixed \(x\)**. It can have a
logarithm at the far cap.

**Theorem.** Every detached component at any order has a member with
\[
 \boxed{\displaystyle M_0=\int_0^\ell H(x)\,dx=0,\qquad
                    M_1=\int_0^\ell x H(x)\,dx=0 .}                 \tag{1}
\]
One may test just presentations with \(p_L\le p_R\) for exclusion at
an order, including ties. At even orders this last reduction uses
both signs together. Without the endpoint inequality, (1) holds
on every detached component separately, whatever its sign.

Thus it would suffice at **every** order to prove that \(M_0,M_1\)
do not vanish simultaneously on the indicated non-affine profiles.
No sign condition on either scalar alone is required. In particular
\(H(0)=g_R>0\), so (1) forces at least two strict sign changes of \(H\).
Otherwise multiplication by a suitable affine function makes it
one-signed and nonzero on an interval.

### Why these moments measure the return

Write \(A=\dot k_L,\ B=\dot\ell,\ C=\sqrt3\,k_L\dot\tau_L\),
where \(\tau_L\) is the exponent angle of the continued left cap.
It is zero on the reference solution. Its variation can be nonzero.
The initial conditions for \(h=\dot Q\) are \(h(0)=h_x(0)=0\).
By \(Q_{xx}=6G-2\) and the moving endpoint,
\[
 h(x)=6\int_0^x(x-y)H(y)\,dy,\quad
 k_L B=6(\ell M_0-M_1),\qquad
 A=-6M_0-(6g-2)B .                                             \tag{2}
\]
To justify the boundary terms put \(z=\ell-x\). The
[cap expansions](../../../ADS_SPHERE.md#2-singular-cap-coordinates)
give \(H=(g\dot\tau_L/\sqrt3)\log z+O(1)\) at a regular reference
return. The change of endpoint contributes a bounded multiple of
the reference \(G_x\). Equivalently one can differentiate
the endpoint data of \(Q\) in the coordinate \(z\), then subtract
the moving-coordinate term. At fixed \(x\) the limiting values are
\(h(\ell)=k_L B\) and \(h_x(\ell)=-A-(6g-2)B\). Thus (1) is exactly
stationarity of the opposite slope and the total volume length
under this one field. It does **not** require infinitesimal
regularity of that cap.

## A supporting plane in the initial jets

Use the independent coordinates \(X=(\log g,\log p,\log D)\)
at the left end. A normal covector to matching at a non-affine
profile, allowed to vanish at a singularity, is
\[
 N=2\sqrt3\,k_R\,\nabla_X\tau_R
   =\frac13(2B-4A+C,\ 2B-A-2C,\ 2B+2A+C).                     \tag{3}
\]
Here the gradient refers to shots **starting on the left** with
the initial slope held fixed. Formula (3) follows from the
[opposite-end identity](variation.md#all-three-derivatives-from-one-opposite-end-field)
using \(\dot I_J=(2B+2A+C)/3,\ \dot I_L=(4B+A-C)/3\).
The cap angle and the [divided phase](../../../UNIFORM_SHOT.md)
are local defining submersions on the outgoing section, so their
pullbacks have proportional differentials with nonzero multiplier.
This remains true if both differentials vanish.

For **each** \(a,b\in\mathbb R\), maximize
\[
                 X_1+aX_2+bX_3
\]
on the proposed component. This maximum exists even when the
component is noncompact. In fact the [boundary exclusion](../../../AXIS_PARITY.md#5-extending-the-cubic-exclusion-test-to-zero-angular-constant)
forces \(p,D\) bounded above and bounded away from zero along any
sequence on it with \(K\to0\). Hence \(g=K/(2pD)\to0\) there.
Above any positive lower cutoff use [fixed-order compactness](../../../COMPACTNESS.md)
and closedness of the detached component in the completed order space.
At a maximum, either the matching differential vanishes or the local
matching surface is smooth and entirely in the component. In both cases
\[
                       N=\lambda(1,a,b)                         \tag{4}
\]
for some real \(\lambda\), possibly zero. The order is locally constant
on the non-affine matches.

Choose **\(a=-2,\ b=1\)**. The objective becomes
\(\log(K/(2p_L^3))\). Now \(N_1=N_3\) and \(N_2+2N_3=0\).
Since \(N_3-N_1=2A\) and \(N_2+2N_3=2B+A\), this is precisely
\(A=B=0\), proving (1). Maximizing over the union of a detached
component and its reflection preserves the argument and gives
\(p_L\le p_R\). Reflection preserves attachment to the affine family,
so a detached component would give a detached reflection as well.

This particular normal is different from \((1,1,1)\) at an angular
critical point. At a smooth maximum of the new objective, (3) implies
\(C\ne0\). There the profile is a regular point of angular projection,
and \(H\) has a genuine logarithm. This is why a test restricted to
variations regular at both caps would miss the new obstruction.

## A stronger test if one sign fails

The [fixed-warp alternative](variation.md#a-necessary-oscillation-at-a-stationary-first-warp)
uses \(a=b=0\). At that maximum the variation of **each** of
\(\int P/G\) and \(\int K/(GP^2)\) vanishes. In that version one may
use \(g_L\ge g_R\) by maximizing over reflections. One need not find
the two different maxima at the same profile.

More generally, every detached component forces one of the following.

1. At some member \(N=0\) and the full Hessian of the matching
   angle in \(X\) is semidefinite, allowing zero.
2. On the smooth part of the component the map
   \((N_2/N_1,N_3/N_1)\), restricted to \(N_1\ne0\), takes **every**
   value in \(\mathbb R^2\). For almost every pair \(a,b\), a supporting
   point is a strict nondegenerate maximum of the objective there.

Indeed a singular zero with indefinite Hessian cannot support any
nonzero linear objective. Regular null vectors of the quadratic form
span the ambient space, by diagonalization, including the case of a
kernel. Take one on which the objective increases. Along nearby
directions divide the analytic matching equation by squared radius.
At zero radius the implicit function theorem applies in an angular
direction because the chosen null vector is regular. This gives a
curve of matches increasing the objective, a contradiction. In the
absence of alternative 1 every maximum in (4) is thus smooth with
\(N_1\ne0\). In local coordinates \(X_1=f(X_2,X_3)\) the displayed map
is \(-\nabla f\). Sard's theorem on the countably covered regular part
gives the last assertion, since at a maximum the Hessian is already
negative semidefinite. For example, excluding an open patch on which
the two derivatives with respect to \(p,D\) have opposite strict signs
would suffice in the absence of alternative 1.

## Three weights for a single potential variation

There is a version of (3) in terms of the same potential as in
[the inverse problem](projective.md#1-inversion-in-volume-coordinate).
Keep the reference interval \([0,\ell]\), still increasing from right
to left. For the varied shot rescale the coordinate to this fixed
interval, multiplying \(Q\) by the square of the coordinate scale.
Write \(\delta\) for differentiation **after** this rescaling. Put
\[
 d=\delta\log Q,\quad V=(16G-2)/Q-2(Q_x/Q)^2,\quad f=Q\delta V,
 \quad s=\int_0^x Q^{-1/2}\,dx,\quad \mathcal T=s(\ell),
 \quad \alpha=\sqrt5/2,\quad Z=Q^{7/4}W .
\]
Here \(W=G_{xxx}/G\) is in the indicated orientation, in particular
\(W(\ell)\) is the value before reversing to the inward coordinate.
The three formulas are
\[
\begin{aligned}
 \int_0^{\mathcal T}\cosh(\alpha(\mathcal T-s)) f\,ds
   &= \tfrac83\alpha\sinh(\alpha\mathcal T)\, B/\ell,\\
 \int_0^{\mathcal T}\cosh(\alpha s) f\,ds
   &= \tfrac83\alpha\sinh(\alpha\mathcal T)\,(B/\ell-A/k_L),\\
 \int_0^{\mathcal T} Z^2 f\,ds &=2 k_L^3 W(\ell)\, C .
\end{aligned}                                                       \tag{5}
\]
Thus the necessary double cancellation in (1) is equivalent to
orthogonality of \(f\) to **both** exponentials \(e^{\pm\alpha s}\).
At a singular match \(N=0\) the third integral also vanishes.

For the first two, differentiation gives \(3f=8d_{ss}-10d\).
The rescaled slopes give \(d(0)=-B/\ell,\ d(\mathcal T)=A/k_L-B/\ell\).
At both ends \(d_s\to0\) by the cap expansion and \(Q_{xx}=6G-2\).
Indeed at the far end with \(z=\ell-x\), the variation of \(Q\)
is a linear term plus \(O(z^2(1+|\log z|))\), with the corresponding
bound on its first derivative. Two integrations by parts prove the claims.

For the last identity use \(Y=Q^2 W\). The integral is
\[
 \int_0^\ell Y^2\delta V\,dx
       =[Y_x\delta Y-Y\delta Y_x]_0^\ell .
\]
At the first end both functions vanish quadratically. At the second,
\[
 Y=k_L^2 W(\ell) z^2+O(z^3),\qquad
 \delta Y=-\frac{2k_L^2}{\sqrt3\, z}\dot\tau_L+o(z^{-1}).
\]
Indeed the singular term comes from taking three \(x\)-derivatives
of \(g\dot\tau_L\log z/\sqrt3\) in \(\delta G\).
These expansions allow one more derivative. To see this directly,
the parameter-differentiated [cap expansions](../../../ADS_SPHERE.md#2-singular-cap-coordinates)
hold with a positive power remainder after removing the constants and
logarithms. Applying \(z\partial_z\) preserves the positive power
bound by the log equations for the two fluxes and \(Q/z,Q_x\).
For the logarithms use their fluxes divided by \(Q/z\), whose limit
is nonzero in the denominator. This argument iterates for any fixed
number of derivatives, decreasing the power if necessary. Substituting
in the boundary term proves (5). This extends the
[regular variation identity](../../../ADS_PENCIL.md) to the singular
infinitesimal return required by the support test.

## Numerical control of (2) and (3)

[Direct quadrature](support_numerical.py) integrates \(H\) and \(xH\)
along twelve census profiles at \(g_L=0.21,\ K=0.024\), both signs
and orders 0 through 5. The solver uses proper distance. To hold
volume fixed the integrand is
\(H\,dx=(\sqrt Q\,\dot G|_s-G_s\dot x|_s)\,ds\).
With \(h_*=-\tfrac12\log P\), the endpoint estimate for \(C\) is
\(-3\delta(\sqrt Q\,\partial_s h_*)\) before rescaling, by the
cap logarithm. The reference flux has proper-distance derivative
tending to zero, so the movement of the final proper time makes
no contribution in the limit. The same holds for \(Q_x\).

Compare \(A,B\) against direct integration of the slope and length
variations, and (3) against the independent alternating form at
an interior cut. With \(Q_x/\sqrt Q=-1000,-10000\) as stopping
cuts, the worst Euclidean residuals divided by the norm of the
interior normal were respectively \(0.00116,0.000116\) for
the pair and \(0.00383,0.000386\) for (3), rounding upward.
The finite cutoff dominates these checks. They do not establish
the identities or test every component.

## Scope

The maximum argument uses the known exclusions on the boundary
of the shooting space. The differential identities and moments do
not need the high-order connectivity theorem or any lower bound on
the number of interior zeros. The criterion only tests connectivity
with varying \(K\). Additional angular transitions on a connected
sheet are a separate question. See [the phase and fold tests](experiment.md)
and [the angular rank test](variation.md) for that stronger conclusion.
