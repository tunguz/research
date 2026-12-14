# Two-sided support and winding tests for persistent detachment

Use ordered axes at negative cosmological constant in the normalization
of [the stable Jacobi test](ADS_JACOBI.md). The only trajectories
needed below are nonconstant, regular at the first axis and
asymptotic to the upper equilibrium. Their angular constants run over
a compact interior band. There is no large order parameter to choose
in the tests.

**Results.** If detached components occur at arbitrarily high orders,
there must be a pair of half-lines passing the opposite curvature
tests (4) below, or one half-line passing the singular test (5).
Moreover there is a test for **every** direction in the angular and
initial-volume plane, given in §4. For an obstruction collapsing to
a single angular level, the full three-variable quadratic form in
(5) must be semidefinite. All entries use only the profile and first
variations. A separate necessary condition for a smooth compact
stable component is a winding formula for two Jacobi moments.
Unless the component is a torus, one connected set of decaying Jacobi
fields must realize **every direction** of the moment vector, with
nonzero winding on some closed path.

These are exclusions conditional on the indicated signs or winding.
They neither prove the signs for general half-lines nor show that
detachment occurs. The argument is outside Lean. It strengthens the
[first-order criterion](ADS_JACOBI.md) by retaining the curvature
and the orientation of the two angular ends simultaneously. The
proof uses the [two obstructions on a band](ADS_BAND_TOPOLOGY.md)
and a half-line version of the [finite-profile cubic](INTERIOR_SUPPORT.md).
The [algebra checks](persistent_support.py) use SymPy.

## 1. Quantities on one half-line

Set
\[
 t=\log K,\quad U=\log(G^2P),\quad h=-\tfrac12\log P,\quad
 L=P/G,\quad J=K/(GP^2),\quad D=6G+L+J-4 .
\]
Use initial coordinates \((U_L,t,h_L)\) with \(Q(0)=0,\ Q_x(0)=1\).
The analytic stable test \(\Phi\) is positive for excess velocity
and negative on the local recollapsing side, as in
[the stable sphere](ADS_SPHERE.md#5-which-side-and-how-to-cut-off-d).
Any two local tests from sufficiently late cuts have the same
positive normal orientation. Put \(\chi=\partial_{h_L}\), keeping
the first two coordinates fixed.

Require first that the regular Jacobi solution
\[
 \begin{gathered}
 u=U_x,\qquad w=h_x/u,\qquad
 V=6-8G+2\big(Q(\log((e^U)_x))_x\big)_x,\\
 (Q e_x)_x+Ve=0,\qquad e(0)=1
 \end{gathered}
\]
satisfy \(e=O(x^{-5/2})\) at infinity. This is equivalent to
\(\Phi_\chi=0\) by [the scalar reduction](ADS_JACOBI.md).
In particular \(u>0\). Define the absolutely convergent moments
\[
 \beta=6\int_0^\infty w_x e\,dx,\qquad
 b_0=-6\int_0^\infty (xw)_x e\,dx,\qquad
 \mathbf m=(\beta,\tfrac23(b_0-\beta)).
\]

Denote first variations at fixed \(x\) by \(z_v=(A_v,u_v,d_v)\)
for the fields \((Q,U,h)\) in initial direction \(v\).
Thus \(u_v=\delta_v U\), distinct from the derivative \(u=U_x\).
Write \(t_v=\delta_v t\). Use the corrected first variation
\[
 z_*=z_\chi-\beta(xQ_x-2Q,xU_x,xh_x)
                   -b_0(Q_x,U_x,h_x),\qquad t_*=0.              \tag{1}
\]
Both subtracted fields solve the linear equations by scaling and
translation of volume. Define for either index \(i=v,*\)
\[
 g_i=u_i/2+d_i,\qquad l_i=-u_i/2-3d_i,\qquad
 j_i=t_i-u_i/2+3d_i,\qquad
 E(i,v)=u_{i,x}u_{v,x}/2+6d_{i,x}d_{v,x}.
\]
These are the three log variations and the kinetic pairing.
Take \(v\) with \(\mathbf m\cdot (v_{U_L},v_t)=0\), including
all three directions if \(\mathbf m=0\). The test is the quadratic
form
\[
 \begin{split}
 \mathcal H[v]={}&
 \int_0^\infty\big[
  6Gg_*g_v^2+L l_*l_v^2+J j_*j_v^2
  -A_* E(v,v)-2A_v E(*,v)\big]dx\\
 &\hspace{6mm}- b_0(6Gg_v^2+L l_v^2+J j_v^2)|_{x=0}.
 \end{split}                                                    \tag{2}
\]
The endpoint correction matters because the translation in (1)
moves the left endpoint.

**Half-line identity.** There is one nonzero factor \(M\) with
\[
 \boxed{\displaystyle
        M d\Phi=\mathbf m\cdot d(U_L,t),\qquad
        -M\Phi_{vv}=\mathcal H[v]\quad(d\Phi(v)=0).
 }                                                              \tag{3}
\]
The second derivative is on a straight line in the three initial
coordinates. Formula (2) is absolutely convergent. In §2 we give
the sign of \(M\) from the fast field, so its magnitude is never
needed.

Here are the promised angular tests. At both angular endpoints
one needs \(\beta=0\). At a nonsingular upper and lower support
respectively one needs \(b_0\ne0\) and, on the plane \(v_t=0\),
\[
    \mathcal H/b_0\preceq0\quad\text{at the upper end},\qquad
    \mathcal H/b_0\succeq0\quad\text{at the lower end}.          \tag{4}
\]
These require two distinct shots at distinct levels if neither
end is singular. At a singular support the necessary test is
\[
        \beta=b_0=0,\qquad
        \mathcal H|_{v_t=0}\ \text{is semidefinite}.             \tag{5}
\]
Both signs of semidefiniteness are allowed, including zero.
Thus if (5) is excluded, omitting even one row of (4) suffices
to exclude all eventual detachment. An indefinite full form
in (5) alone excludes collapse at that point, as explained in §4.

## 2. The fast field and the boundary pairing

In proper time let \(q=\sqrt Q,\ x_s=q,\ p=U_s\). Put
\(\gamma=\sqrt{3m-1}\) for the upper homogeneous root \(m\), and
\(q_\infty=\lim e^{-\gamma s}q>0\), using time measured from
the regular axis. For a first variation \(z=(A,u_z,d_z)\) let
\(C_z=\lim_{s\to\infty}e^{-\gamma s}\delta_z p(s)\) in proper
time. We also use this notation for fields started on a late
section. By the [unstable coefficient calculation](ADS_JACOBI.md#3-necessity-and-sufficiency-of-the-two-tests)
and its [angular extension](ADS_JACOBI.md#5-a-second-moment-for-the-full-gradient),
\[
                  C_v=c_+ d\Phi(v),\qquad c_+>0.                 \tag{6}
\]
The same propagation factor acts on a prescribed mismatch on
the cut defining \(\Phi\). Moving the cut along the orbit to
first order adds a time shift with zero growing coefficient.

We record the bounds at fixed volume. The corrected field (1)
satisfies, for a nonzero real \(C\),
\[
 \begin{aligned}
 A_*&=C+O(x^{-1/2}),& A_{*,x}&=O(x^{-3/2}),\\
 u_*&=O(x^{-3}),& u_{*,x}&=O(x^{-4}),\\
 d_*&=O(x^{-5/2}),& d_{*,x}&=O(x^{-7/2}).                       \tag{7}
 \end{aligned}
\]
Indeed \(T=\delta_\chi U/u\) satisfies
\((T_x+6we)_x=6 w_x e\), with the bracket initially zero.
Integrating and using \(w=O(x^{1/2}),\ w_x=O(x^{-1/2})\)
gives
\[
               T=\beta x+b_0+O(x^{-1}),\quad
               T_x=\beta+O(x^{-2}).
\]
Thus \(u_*=(T-\beta x-b_0)u,\ d_*=e+(T-\beta x-b_0)h_x\)
give the last two lines by the base and Jacobi estimates.
For the first line, apply [the fast-field estimate](ADS_JACOBI.md#2-stable-and-fast-fields-at-infinity).
After a constant time shift of the variation and addition of
\(\beta\) times the scaling of \((q,x)\), one has
\[
 \delta\log q=-\frac{c}{4\gamma}e^{-2\gamma s}
                     +O(e^{-5\gamma s/2}),\qquad c\ne0.
\]
This error follows directly from (11)–(12) there, by integrating
the first equation for the fast radial field with the stated
decays of the other two fields. The variation of \(x(s)\) tends
to \(-b_0\), by the expansion for \(T\) and
\(\delta U(s)=O(e^{-3\gamma s})\). Correct the limiting position
to zero by adding \(b_0\) to \(\delta x(s)\). At fixed volume
these operations give exactly (1). Integration from infinity gives
\(\delta x(s)=q_\infty c e^{-\gamma s}/(4\gamma^2)+O(e^{-3\gamma s/2})\).
Now \(A_*=2Q\delta\log q-Q_x\delta x(s)\), so
\[
           C=-q_\infty^2 c/\gamma,\qquad M=-C c_+/q_\infty .    \tag{8}
\]
Finally \(A_{*,xx}=6Gg_*=O(x^{-5/2})\), proving (7).

For an arbitrary linear variation the growth estimates at fixed
volume are
\[
 A=O(x^3),\quad A_x=O(x^2),\quad
 u_z,d_z=O(x),\quad u_{z,x}\to C_z/q_\infty,\quad d_{z,x}=O(1).
                                                                    \tag{9}
\]
In fact [the same growth bound](ADS_JACOBI.md#3-necessity-and-sufficiency-of-the-two-tests)
in proper time gives state and log scale variations \(O(x)\),
hence \(\delta x(s)=O(x^2)\). Subtract the displacement times
the volume derivative when changing to fixed \(x\).
For \(u_{z,x}\), variation of \(p/q\) has leading term
\(\delta p/q\), since \(u=O(x^{-2}),\ u_x=O(x^{-3})\).
For \(d_{z,x}\) use \(h_x=O(x^{-3/2}),\ h_{xx}=O(x^{-5/2})\).
These also give the asserted bounds for \(Q,Q_x\).

Use the boundary expression
\[
 \begin{split}
 W(*,z)={}& A_* u_{z,x}-A u_{*,x}
   +\big[A_x-(A U_x+Q u_{z,x})/2\big]u_*\\
 &-\big[A_{*,x}-(A_* U_x+Q u_{*,x})/2\big]u_z\\
 &+6(A_*h_x+Q d_{*,x})d_z-6(Ah_x+Q d_{z,x})d_* .
 \end{split}                                                    \tag{10}
\]
This is the exterior derivative of the
[variation form](ADS_VARIATION.md#pointwise-first-variation) on
the ordered pair \((*,z)\), at fixed volume. It satisfies
\(W_x=\delta_*J\ t_z\) for linear solutions, since \(t_*=0\).
By (7)–(9),
\[
        W(*,z)(\infty)=C C_z/q_\infty .
\]
For an initial variation \(v\), substitution of the left germs
into (10) gives
\[
 W(*,z_v)(0)=-\beta v_{U_L}-b_0 J_L v_t .
\]
For detail, \(A_*(0)=-b_0,\ A_{*,x}(0)=\beta-b_0Q_{xx}(0)\)
and \(u_*(0)=-b_0 D_L\). Use \(D_U=Q_{xx}-D/2\),
\(D_h=-6h_x(0)\) at the axis.
The primitive \(\mathcal A=Q(U_x/2-h_x)-2(Q_x-x)/3\) of
\(J\) has \(\delta_*\mathcal A(\infty)=0\) by (7), and
\(\delta_*\mathcal A(0)=-2\beta/3+b_0(2/3-J_L)\).
Integration of \(W_x\), followed by (6) and (8), proves the
first identity in (3).

## 3. The second derivative

Take a straight line of initial values with tangent \(v\) and
\(d\Phi(v)=0\). It gives a stable first field. All second
derivatives below are taken on finite intervals before passing
to the limit. Write \(z_{vv}\) for the second derivative at
fixed volume. On a fixed late cut replace only the transverse
coordinate \(p\) by the stable graph value, using the same
\(r=Q_x/q,\Gamma,q,x,t\) as in the energy coordinates of
[the stable test](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n).
The two cut curves agree through first order, since their
difference in \(p\) is \(\Phi\). Propagate the modified curve
forward on the stable graph. Then
\[
             z_{vv}=\widetilde z_{vv}+z^{\rm lin}
\]
on the tail, where \(z^{\rm lin}\) is a linear field with
\(C_{z^{\rm lin}}=c_+\Phi_{vv}\). Indeed the two accelerations
differ by the linear transport of the difference of their
initial accelerations, including after the change to fixed
volume. The difference in \(t\) is zero.

The modified stable family obeys, for each of its first and
second fields and some fixed \(k\),
\[
 \begin{gathered}
 A=O(x^2\log^k x),\qquad A_x=O(x\log^k x),\qquad
 u_z,d_z=O(\log^k x),\\
 u_{z,x}=O(x^{-2}\log^k x),\qquad
 d_{z,x}=O(x^{-3/2}\log^k x).                                  \tag{11}
 \end{gathered}
\]
To check these estimates, use \(r-2\gamma,\Gamma\) as stable
coordinates. Their flow has a diagonalizable constant part with
propagator \(O(e^{-\gamma s/2})\) and analytic quadratic remainder.
Differentiation once and twice in the parameter thus bounds these
derivatives by \(O((1+s)^2 e^{-\gamma s/2})\). Indeed the
homogeneous perturbation is integrable, and each differentiation
of the constant matrix costs at most one additional power of
\(1+s\) by variation of constants. The graph velocity \(p\)
vanishes to second order, so is \(O((1+s)^4 e^{-\gamma s})\)
through the two derivatives. Integration of \((\log q)_s=r/2\)
and \(x_s=q\) gives log scale derivatives bounded by polynomials
in \(s\) and position derivatives bounded by \(x\) times such
polynomials. Implicit differentiation gives polynomial bounds
on the derivatives of \(s(x)\) since \(x_s\asymp x\).
Apply these bounds also to \(p/q,h_s/q,Q_x=rq\), proving (11).
In particular the integrand of (2) is absolutely integrable by
(7) and (11).

On \([0,X]\), differentiate the action density
\[
 Q_x U_x-Q(U_x^2/4+3h_x^2)+6G+L+J-4
\]
as in [the finite endpoint calculation](INTERIOR_SUPPORT.md#differentiating-the-action),
using the fixed first field \(z_*\) as test. The first variation in
that test is the boundary difference of
\(U_x A_*+(Q_x-Q U_x/2)u_*-6Qh_xd_*\).
Differentiate twice in the line direction. The integral consists
of the cubic integrand in (2) and the second variation paired
against the acceleration. Integrating the latter by parts using
the linearized equations of \(z_*\) therefore gives
\[
 \int_0^X \text{cubic integrand}\,dx
     =\left[W(*,z_{vv})-u_* A_v u_{v,x}-12d_* A_v d_{v,x}\right]_0^X .
\]
At the left this bracket is \(-b_0 D_{L,vv}\), since the only
contribution is \(A_* U_{vv,x}\) and \(U_x(0)=D_L\).
The derivative \(D_{L,vv}\) is the parenthesis in the last
line of (2). At infinity the last two terms vanish by (7),
(11), as does \(W(*,\widetilde z_{vv})\). The linear field
contributes \(C c_+\Phi_{vv}/q_\infty\) by (9)–(10).
This proves (3).

## 4. Supports of an obstruction

Use a band with ends in the interiors of the
[small-level strip](TAIL_FACES.md) and the
[upper disk strip](NEAR_EXTREMAL.md).
If detachment persists to arbitrarily high orders, the
[band formula](ADS_BAND_TOPOLOGY.md) gives at least one of
the following bounded sets in the three regular initial
coordinates.

* An open connected component of recollapsing data whose closure
  stays strictly between the two end planes.
* A bounded connected component of the closed complement of the
  open recollapse domain, strictly between the end planes.

In the first case staying away from the planes follows because
the recollapsing slices are connected through the lower homogeneous
curve in collars of those planes, by [the sphere count](ADS_SPHERE.md).
Use \((U_L,t,h_L)\) instead of the angular coordinate \(K\) by
the monotone change on the closed band. Denote by \(B\) the
closure of the indicated set. Its boundary points are on the
stable section, by the cap trichotomy. The two affine pole curves
cannot occur there. Indeed the pole curves run to both end planes
in the closed exterior. Near them the recollapsing side in the
regular plane is a single side of a graph, by transversality
at the upper pole and [the double-end graph](ADS_SPHERE.md#4-the-missing-pole).
These local sides connect along the curves to the end planes.

Take any unit direction \(n_0\) in the \((U_L,t)\) plane and
maximize \(n_0\cdot (U_L,t)\) on \(B\). At the support point put
\(\sigma=1\) in the first case and \(\sigma=-1\) in the second.
Then
\[
 \sigma d\Phi=\lambda n_0\cdot d(U_L,t),\qquad
 \sigma\Phi_{vv}\ge0\quad\text{if }n_0\cdot(v_{U_L},v_t)=0,
                  \qquad \lambda\ge0 .                         \tag{12}
\]
For a nonzero differential this is the ordinary boundary
support calculation, since locally the chosen side is
\(\sigma\Phi<0\) with the boundary included for the closed set.
For a zero differential in the closed case, a negative second
derivative of \(\sigma\Phi\) on a tangent would continue into
the closed component along a short line and its open outer
neighborhood, impossible by support. In the open case suppose
\(\Phi_{vv}<0\) in a neighborhood of the support point.
From nearby points of the chosen open component follow the
straight segment parallel to \(v\) or \(-v\), with the sign chosen
to make the first derivative nonpositive. Strict concavity
keeps the segment in that component. A fixed short displacement
and subselection give a limiting point with \(\Phi<0\) in the
support plane, still in that component by openness of components
and local connectedness. This is impossible for an open set.
This argument handles other components abutting the same
singular point.

Equations (3) and (12) prove the directional tests
\[
 \boxed{\displaystyle
   \sigma\mathbf m/M=\lambda n_0,\qquad
   -\sigma\mathcal H[v]/M\ge0
   \quad(n_0\cdot(v_{U_L},v_t)=0).}                             \tag{13}
\]
With \(n_0=(0,\pm1)\) this gives (4)–(5). If the angular range
of \(B\) is a singleton, the closed support lies in one plane
and the gradient vanishes. In this case (12) holds in all
directions \(v\), since any strict negative direction of
\(\sigma\Phi\) can be perturbed to leave that plane. More
generally, every point of a [collapsing label](DETACHED_LEVELS.md#exact-criterion-for-collapse)
has a neighborhood with \(\Phi\le0\), giving the full semidefinite
test stated above.

## 5. Winding on a regular component

Suppose the full differential is nonzero throughout one compact
connected component \(S\) of the regular stable section strictly
between the band ends. This excludes the two poles since their curves run
through the band. Then \(S\) is a smooth compact embedded
surface without boundary. If the full differential is nonzero
on the boundary of the obstruction in §4, such a component
exists by the [stable component argument](ADS_STABLE_PAIRS.md#3-moment-conditions-and-high-orders).

Let \(\nu\) be the unit normal oriented by increasing \(\Phi\),
and take the equatorial set
\[
        Z=\{z\in S:\nu_h=0\}.
\]
This is exactly the set of decaying regular Jacobi fields on
\(S\). By (3), \(\mathbf m\ne0\) on \(Z\).
The degree of the Gauss map is \(1-g\), where \(g\) is the
genus, by Gauss–Bonnet with the orientation from \(\nu\).
There is a one-cycle on \(Z\) whose image by
\(\mathbf m/|\mathbf m|\) has winding number \(1-g\), up to
orientation. Indeed decompose \(S\) into \(\nu_h\ge0\) and
\(\nu_h\le0\), and the unit sphere into the corresponding
hemispheres. These are compatible closed subanalytic
decompositions, so Mayer–Vietoris applies by triangulation,
with no regular-value hypothesis on the equator. Use the
connecting image of the fundamental class of \(S\) in
\(H_1(Z;\mathbb Z)\). Naturality sends this class by \(\nu\)
to \(1-g\) times an equator generator, up to orientation.
On \(Z\), the normalized moment vector agrees with the equator
map or its antipode separately on each connected component.
The factor is continuous there by the stable estimates used in
(7)–(8), locally uniform also with the base profile varied.
The antipodal map of a circle has degree one, giving the claim.

A nonzero winding class yields a closed path with nonzero
winding by decomposition of cycles. Thus, for instance, if the
full differential is always nonzero and the two moments never
wind around zero, all compact stable components must be tori.
This statement concerns the stable section, with no assumption
that it is regular everywhere outside the components being tested.
Neither the winding nor the semidefinite alternatives have been
excluded on the full unresolved band.
