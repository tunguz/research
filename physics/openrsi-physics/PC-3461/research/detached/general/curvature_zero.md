# Where the fixed-curvature test could fail at any order

Use the [third-derivative selection](equal_switch.md#1-a-single-derivative-sufficient-for-connectivity).
The left axis is chosen by \(g_L|W_L|\ge g_R|W_R|\), with both
presentations allowed at equality. In the unit inward left jets set
\[
 V=\partial_p+2(1-g)\partial_D,\qquad
 \mathcal D=2\sqrt3\,pD\,d\tau_R(V),\qquad
 r=\log(k_R/k_L),\qquad a_n(K)=(n+1)\pi\gamma/\omega .
\]
Here \(K=2gpD=8m^3(1-m)^2(1-2m)\), \(1/3<m<1/2\),
\(\gamma^2=3m-1\), \(\omega=\sqrt{25-35m}/2\). The derivative varies
\(K\). It holds \(G_L,G''_L\) fixed.

**Theorem.** There is a finite constant \(C\), independent of order
and \(K\), such that every selected non-affine match satisfies
\[
             W_R\mathcal D<0 \quad\text{if}\quad
                        \big||r|-a_n(K)\big|>C .                 \tag{1}
\]
In fact the two pure responses \(W_R(\dot I_L-\dot I_J)\) and
\(W_R\dot I_J\) are separately negative in (1). At fixed order this
includes all sufficiently unequal slopes. The constant is existential.
There is no numerical bound on the width yet. [§5](#5-what-a-sequence-of-high-order-failures-would-require)
allows the **signed** offset \(r-a_n(K)\) in this statement.

The new parts are the uniformity through \(K=0\) in a long central
passage and a normal calculation at **all three** types of collapsing
initial cap. The latter also works on the limiting stable surface.
The results use the prior written and computer-assisted passage
theorems. The [algebra checks](curvature_zero.py) cover local identities.

## 1. Two long segments, including arbitrarily small positive K

Suppose \(a_n-|r|\to+\infty\). Near the upper angular limit the
[upper-strip sign](equal_switch.md#2-relation-to-selecting-the-larger-slope)
already applies. On compact interior bands use the central argument
there. It remains to let \(K\to0\), with no comparison between
\(\log K\) and \(n\). The [two-sided theorem through zero](../../../TAIL_ZERO.md#uniform-range-of-the-two-sided-calculation)
puts both axes near the affine double-end jet, with both lengths
diverging. In particular \(p_i\to1/4,\ D_i\to1/2\), so
\(g_L/g_R=p_R D_R/(p_L D_L)\to1\). Small warps alone do not cause
a new choice of axis in this regime.

The following gives the details needed to extend
[the derivative argument](limit_sign.md#5-a-positive-sign-after-selecting-the-larger-slope-axis).
Replace its \(X,H,T\) by
\[
 x=X-T=-\log(4pD^2),\qquad h=H-T/6=-\tfrac12\log p,\qquad K .
\]
The first two are regular independent jet coordinates through zero.
In particular \(x=U_L-2\log K\) for \(K>0\). At fixed \(K\)
all the differences and derivatives in \(X,H\) are unchanged.
On the double end \(p_d=(1-m)^2,\ D_d=4m^3\). Both centers
\(x_d,h_d\) are smooth through zero, and the derivative of
\(G''_L\) with respect to \(h\) at fixed \(x,K\) tends to \(3/2\)
by [the jet formula](../../../ADS_RAY_MULTIPLICITY.md#4-the-other-axis-coordinate-is-smaller-to-first-order)
or directly from \(G''_L=D-2p\) at \(K=0\).

Here are the uniform estimates and the orientation check. Use the
notation of [the two-endpoint calculation](../../../ADS_ENDPOINTS.md#2-the-two-endpoints),
\(E_i=e^{-\gamma T_i}\), \(z=E_R/E_L\), \(b=\rho\sin(2t)\),
\(k=\omega/\gamma,\ d=\sqrt{1-\rho^2}/k\). The terminal transfer
and its inverse are regular through \(K=0\) by the
[regular cap calculation](../../../TAIL_ZERO.md#regular-end-surface-near-the-double-end).
In particular the signed axis mode is the arriving signed radius
times a smooth nonzero factor even at zero. The scattering and scale
factors on the middle segment remain bounded above and away from
zero by the same two-sided theorem. Thus
\[
 \frac{W_L^2}{W_R^2}=(1+o(1))\frac{1+b}{z(1-b)},\qquad
 \frac{z}{1+z}\le (1+b)/2+o(1).
\]
The matched \(t\)-derivative of the logarithm of the absolute left
mode, by [equation (13)](limit_sign.md#52-orientation-in-the-left-jet-plane),
is
\[
 \frac{1}{1+b}\left[\rho\cos 2t-d+
                   \frac{dz}{(1-b)(1+z)}\right]+o(1)<0 .
\]
Indeed \(|\rho|/d<1/\pi,\ |\rho|<1/10\) and the bracket divided
by \(d\) is at most \(1/\pi-1+11/18+o(1)\). This also bounds \(z\)
above, so \(E_L\asymp\varepsilon^2\) with
\(\varepsilon^2=e^{-j_L\pi/k}+e^{-j_R\pi/k}\).

Two uniform error estimates and an orientation check complete the argument.

* The flux expansion for \(x-x_d\) is the one for \(U_L-U_d\).
  Its proof uses an integral of the conserved first variation at
  **fixed** \(K\), evaluated in the regular central coordinates,
  divided by the axis slope. The integration constant at zero mode
  is an affine-end difference. Equivalently one integrates from
  the double end along the affine family and then in the mode
  amplitude. The endpoint derivative in this formula is \(dx\),
  which has no pole. The coefficient of \(-E_L^2\) is strictly
  positive in magnitude by the positive affine velocity and
  terminal scale in [the flux proof](../../../ADS_ENDPOINTS.md#1-flux-on-an-outward-segment).
  All these quantities, as well as the mixed coefficient from the
  central transfer, have the same uniform estimates through zero.
  Hence equation (11) of the derivative argument holds in \(x,h\),
  with positive limiting coefficients. Its determinant has sign
  \(\sigma=(-1)^{j_L}\). On the matched curve
  \(x_t=O(\varepsilon^4)\), while \(h_t\) has sign \(-\sigma\)
  and magnitude comparable to \(\varepsilon^2\).
* At fixed lifted indices and central angle,
  \(K\partial_K(x,h)=o(1)\) along the matched surface. To see
  uniformity use the [rotating-time proof](limit_sign.md#53-allowing-k-to-vary)
  with a complex disk of radius \(c/(1+j_L)\) in **\(K\)**.
  This disk can cross zero. Only the analytic cap germs in
  \(p,D,K\), the interior equations and the scaled mode are
  continued. The singular cap exponent itself is never continued
  through zero. There is no logarithm of \(K\) in these data.
  The real part of \(\gamma/\omega\) is bounded below,
  \(j_R\ge j_L-O(1)\), and the right kernel still has terminal
  decay bounded by a constant times \(\varepsilon^2\) for the
  velocity estimate, even when \(j_R/j_L\to\infty\). The same
  implicit inverse and Cauchy estimate give an error derivative
  \(O((1+j_L)\varepsilon^2)\) in \(x-x_d,h-h_d\).
* The signs in [equations (8)–(10)](limit_sign.md#51-orientation-of-the-right-return)
  hold without a uniform lower bound on the conversion factor
  to the singular cap angle. For (8) use the regular end surface
  through zero and the central estimates just cited. For (10)
  the orientation can be checked at any fixed positive reference
  \(K\) by the Wronskian there. It continues to the small positive
  levels in question. Indeed the outer section with small nonzero
  mode radius, a specified polarity and fixed radial variable
  \(r_{\rm sec}=Q_x/\sqrt Q\) near its reference value is a graph
  in the polar angle. At radius zero use the divided end phase.
  The graph is uniform up to \(K=0\) by the immersion and transverse
  affine direction of the regular end surface. At positive \(K\)
  this is also the regular-cap hypersurface cut out by \(\tau_R\),
  a submersion. Thus the sign against increasing polar angle
  cannot change on either connected small-radius graph. The same
  check works using the transverse cut \(U_s=-p_0\) and its
  end-surface coordinates.

Subtract the matched \(K\partial_K\) tangent from each pure log
direction \(p\partial_p,D\partial_D\). The resulting directions
are at fixed \(K\) and have \(x\) components \(-1+o(1),-2+o(1)\),
respectively, and bounded \(h\) components. The determinant against
the matched \(t\)-tangent therefore has sign \(-\sigma\) in both
cases. By the determinant sign \(\sigma\) and the negative amplitude
derivative in (9) of the cited argument, both increase the right
angle. This proves both signs. It also gives
\(\dot I_J/\dot I_L\to2/3\) here.

## 2. The incoming normal at a degenerating cap

Suppose first \(r-a_n\to+\infty\), reflecting if necessary. Exclude the already settled upper strip.
The [global slope bound](phase.md#6-total-proper-length-and-a-global-bound-on-slope-ratios)
forces \(K\to0\). Take a subsequence with \(n\) fixed or tending
to infinity. In the first case use [the three arcs](../../../SLOPE_ARCS.md#2-the-complete-set-in-the-region-of-large-ratio).
In the second use [the joint limit](../../../TAIL_EXTERIORS.md#2-restoring-a-regular-first-axis).
In each case the left jets approach a vertex of type
\(\alpha=0,1,2\). The surviving jet \(\theta\) is respectively
\(g,p,D\). Write \(u,v\) for the other two, ordered so that the
[exact passage coordinates](../../../ADS_PASSAGE.md#the-regular-shooting-variables)
are
\[
  \epsilon=\sqrt{\theta/\theta_*}\,(a u+b v),\qquad
  \rho=(au-bv)/(au+bv),\qquad a,b>0 .
\]
At the outgoing section \(s=s_0\) the unstable coordinate \(z_*\)
is negative. At fixed order it tends to that of the matched
exterior. At growing order it tends to that of the unique
connection. Both limits, denoted \(z_b\), are strictly negative.
The defining equations on that section are transverse in \(z_*\),
and \(z_*-z_b=o(1)\) including its
\(\partial_\rho,\epsilon\partial_\epsilon\) derivatives, uniformly
through \(|\rho|\le1\), by the two arc theorems. These assertions
also hold for the stable equation alone, by the [connection theorem](../../../TAIL_CONNECTION.md)
and the same implicit inversion without the finite-order correction.

We claim that the graph of the surviving jet satisfies
\[
 \theta=\theta_*-B(au+bv)^\nu+o((u+v)^\nu),\qquad
 (\partial_u,\partial_v)\theta
     =-B\nu(au+bv)^{\nu-1}\big((a,b)+o(1)\big),                 \tag{2}
\]
where \(B>0,\ \nu=(\sqrt5-1)/2\). Crucially, \(B\) does not
depend on the ratio of the small jets.

Here is a proof of that independence for the two nonconstant
half-lines as well as the constant one. Work at \(\epsilon=0\)
on the incoming orbit of [the passage calculation](../../../ADS_PASSAGE.md#3-the-incoming-data),
with \(S=L/\epsilon\) interpreted by analytic extension and
\(S=M e^t\). For the \(\theta\) derivative of its \(z\) coordinate
the scalar linear equation is
\[
 Z'=(\nu+\partial_z N_z(0,Y_{\rm in}(t)))Z .
\]
The initial value \(Z(0)\ne0\) by [half-line transversality](../../../ADS_PASSAGE.md#transversality-of-the-half-line-data).
The coefficient correction is integrable. Consequently
\[
 Z(t)/S^\nu\longrightarrow C_\alpha(\rho)
   =M^{-\nu}Z(0)\exp\!\int_0^\infty
                            \partial_z N_z(0,Y_{\rm in})\,dt\ne0 .
\]
The same limit holds for \(\partial_\theta G/S^\nu\) at fixed
\(S\). Indeed the homogeneous stable coordinates decay and their
linear equations have forcing \(O(e^{(\nu-1)t})\) from the \(z\)
variation, by the normal form (7) there. Differentiate on finite
\(S\) intervals before passing to the limit. Nearby half-lines
need not exist for all time. The \(G\) component of
the \(z\) eigenvector is 1.

This leading coefficient is unchanged on passing to fixed half-line
volume \(y\). In the notation of the passage proof
\(d\log X/d\log S=q\chi/\ell\) is smooth near the equilibrium.
Its variation at fixed \(S\) is \(O(S^\nu)\), so
\(\delta X=O(S^{1+\nu})\). The identity
\(y+h_*=X+3v_Z/2\), with \(v_Z\) equal to \(X\) times a smooth
state function, gives \(\delta y=O(S^{1+\nu})\).
On the reference half-line \(S/y\to\sqrt2\) and \(yG_y\to0\)
by (2) of the passage proof. Thus the correction \(G_y\delta y\)
is \(o(S^\nu)\). At fixed \(y\) the entire \(G\) variation is
independent of \(\rho\), since the surviving jet alone parametrizes
the half-line. This proves independence. Its sign is positive.
For type 0 this is [the constant profile calculation](../../../ADS_PASSAGE.md#the-constant-half-line-and-its-subleading-term).
For types 1 and 2, a negative leading coefficient would give
\((\delta Q)_{yy}=6\delta G\sim-c y^\nu\), \(c>0\), contradicting
\(\delta Q>0\) for the increasing initial coefficient in the
half-line transversality proof.

Finally apply [the backward passage limit (17)](../../../ADS_PASSAGE.md#evaluation-of-the-leading-terms).
The scalar limit for \(z\) there uses only the integrable coefficient
and \(e^{\nu T}\epsilon\to0\), so it applies to all three stable
incoming orbits, independently of the later calculation for \(h\).
With \(T=\log(s_0/(M\epsilon))\) this gives
\[
 Z(0)(\theta-\theta_*)+O((\theta-\theta_*)^2+\epsilon)
   = (M\epsilon/s_0)^\nu
     \left(z_b\exp\! \left[-\int_0^\infty
                   \partial_zN_z(0,Y_{\rm in})\,dt\right]+o(1)\right).
\]
The uniform analytic passage bounds give the same small errors
after either weighted derivative, as in that proof. Hence
\(B=-z_b/(s_0^\nu C_\alpha)>0\). To pass to raw derivatives,
\(A=au+bv=\epsilon\sqrt{\theta_*/\theta}\) has
\(\partial_{\log\epsilon}\log A=1+O(\epsilon^\nu)\),
\(\partial_\rho\log A=O(\epsilon^\nu)\). In \((A,\rho)\) the
error in \(\theta\) is \(o(A^\nu)\) through both weighted derivatives.
Since \(A|\nabla_{u,v}\rho|\) is bounded even at the two sides,
(2) follows.

## 3. Orientation and selection

For positive small jets the inverse passage is regular. More
explicitly, with \(\epsilon,\rho\) fixed the derivative of the
incoming \(\theta\) with respect to the outgoing \(z_*\) is
\((\epsilon/s_0)^\nu(C_\alpha^{-1}+o(1))>0\), by the same
estimate before imposing the outgoing match. Keeping the outgoing
variable in a small interval is allowed by the uniform holomorphic
bounds. Together with the nonzero outgoing matching derivative
this proves regularity of the full scalar match in the incoming
jets. For fixed exterior order the outgoing test is a local
defining submersion for the opposite germ, as is \(\tau_R\) for
\(K>0\). For large exterior orders using an eliminated length,
their differential relation follows by the
[length elimination](limit_sign.md#6-reduction-at-extreme-slopes-to-a-stable-section-derivative)
with \(k=n-\alpha\). In either case \(d\tau_R\) is nonzero.
By (2), a normal with positive \(\theta\) component has all three
raw components strictly positive.

To orient it at each fixed \(n\), maintain sufficiently small
\(\epsilon\) and continue to a side of the passage with \(g>0\)
and exactly one of \(p,D\) zero. Use the A face for types 0 and 1,
the B face for type 2. Such side points are non-affine simple-end
matches by the arc construction, with the two nonvanishing jets
positive. Choose one and perturb to positive jets on the sheet.
At this positive point scale the two jets positive on the side
together, keeping the third, small jet fixed. This is an increasing
crossing for the normal just found. We claim that its upper side
is high in the [unsigned nodal partition](../../../NODAL_DOMAINS.md#2-two-open-sets-for-each-order).

Indeed there is no further hit of the completed order on this
increasing ray for points sufficiently close to the chosen side
point. Otherwise take a convergent subsequence of such hits using
the jet bounds. Both scaled jets stay bounded below. The
[boundary list](../../../AXIS_PARITY.md#control-near-the-lower-ends)
and [simple-ray uniqueness](../../../SIMPLE_RAYS.md)
force the same limiting hit at the same ratio, with no degeneration.
Local uniqueness on the ray follows from the simple-ray
transversality, or (2) extended through that side. Continue the
ray to \(g\) close to 1. Since the other scaled jet stays bounded
below, one can join to \(p=1\) there without a completed hit by
the same boundary list and compactness above positive cutoffs.
At \(p=1\) with \(g\) sufficiently close to 1 the shot escapes
by its positive initial \(G'\) and the regular jet estimates.
This proves the claim. The [cap orientation](README.md#proof-of-the-equivalence)
is precisely \(-W_R d\tau_R>0\) on an upward crossing.

Since the sector \(0<\epsilon<\epsilon_0,\ |\rho|<1\) is connected
and the three components never vanish, this proves the orientation
on the entire sector. For all sufficiently large orders there is a
common such sector by the joint passage estimates. At each of these
orders one may go arbitrarily far down its own sector to perform
the fixed-order comparison. Thus no uniformity in the simple-ray
collars is required. The same orientation holds for the stable
normal \(d\Phi\) at positive levels near these vertices. Indeed at
fixed small incoming parameters the finite outgoing tests converge
in first derivatives to the stable test, and their orientation is
the one in the length elimination. The three strict inequalities
on the stable graph itself follow from (2) and transversality.
They persist on its open face sides by the same argument.

Finally the right jets \(p_R,D_R\) tend to strictly positive
values, either from the simple C end of a fixed exterior or from
the affine double end at growing order. Thus \(g_R=O(K)\) and
\(W_R=O(1)\). In type 0, \(g_L\to1\) and \(|W_L|\asymp\epsilon^\nu\)
by (2), while \(K=O(\epsilon^2)\). In types 1 and 2, \(W_L\)
has nonzero limit and \(K/g_L=2p_LD_L\to0\). In every case the
left score strictly dominates. This proves the claimed signs
on the selected presentation.

Failure of (1) for every constant would supply a sequence of
failures with the offset tending to positive or negative infinity.
The first possibility contradicts §§2–3 after ordering by slopes,
and the second contradicts §1. This proves (1). The argument
also works with \(g_i^\beta|W_i|\) in place of \(g_i|W_i|\) for
any fixed \(\beta>\nu/2\) with a possibly different constant.
The type 0 comparison uses \(2\beta>\nu\).

## 4. The entire stable face with vanishing initial warp

**Theorem.** On every incoming cap with \(K=g=0,\ p,D>0\)
converging to the positive equilibrium, \(V\Phi>0\). Consequently
\(W_R\mathcal D<0\) eventually along any sequence of non-affine
matches tending to one of these caps as \(n\to\infty,\ K\downarrow0\).
There is no restriction on \(D/p\). Here \(\Phi\) is actual minus
stable log-volume velocity. This is an assertion about limiting
half-lines and nearby high orders. It does not decide finite
two-ended matches at \(K=0\).

There is an exact count at fixed initial second derivative on
this limiting face. Write \(p_1,D_2\) for the positive surviving
jets at vertices 1 and 2. The variable \(S=-G''_L=2p-D\)
parametrizes the two branches bijectively, with ranges
\[
                 0<S<2p_1,\qquad -D_2<S<0 .
\]
Indeed \(S=(2-q)f(q)\), \(q=D/p\), on the graph
\(p=f(q)\) below. The sign of \(V\Phi\) makes \(S'(q)<0\)
on each interval by the graph derivative formula there.
Boundedness gives \(S\to0\) at \(q=2\), and the remaining
limits follow from [vertex compactness](../../../TAIL_FACES.md#6-uniqueness-and-topology).
The inverse is real analytic on each open interval.

The [middle of the face](curvature_extremes.md#2-a-face-with-zero-initial-warp)
gives both the orientation and a certificate for
\(2^{-12}\le D/p\le2^{12}\). It suffices to extend nonvanishing to
both corners. Indeed there is one smooth graph over each of
\((0,2)\) and \((2,\infty)\) in this ratio by the
[face theorem](../../../TAIL_FACES.md#6-uniqueness-and-topology).
The sign continues on each, and the same finite-order passage
argument then applies at every point. We give the corner proof
since a mere asymptotic as the ratio diverges could leave a gap
before the certified interval.

Use the [vertex coordinates](../../../TAIL_FACES.md#vertex)
\((u,v,w,l)\) in time \(\sqrt2 s\), with \(l=L\). These are
different from the incoming jet coordinates in §2. Instead of
a cone about the slower expanding direction, use a cone about the
**faster** one. In the block
\[
 |u|\le 1/16,\qquad |v|\le1/512,\qquad |w|\le1/256,\qquad
                   0<l\le1/512
\]
require, up to simultaneous reversal of the tangent,
\[
       \delta l>0,\qquad |\delta u|\le\delta l/4,\qquad
                       |\delta v|,|\delta w|\le\delta l/16.       \tag{3}
\]
For the diagonal rates \(\nu,-1-\nu,-1,1\), write \(F\) for
the quadratic remainder of the vector field. The
[rational checks](curvature_zero.py) use the exact eigenbasis
and coefficient bounds of [the original computation](../../../verify_face_identities.py)
and prove
\[
 |F_u|<0.0006,\quad |F_v|<0.0011,\quad |F_w|<0.0002,\quad
 |\delta F_i|<\delta l/32\quad\text{for all four entries}.
\]
Also \(l'=lH,\ |H-1|<0.03,\ |G-1-u|<0.003\). Hence the \(v,w\)
faces are inward, \(u=1/16\) violates \(G\le1\), and the cap
must exit in finite time through \(u=-1/16\) or \(l=1/512\).
The cone is invariant up to exit. Indeed \((\delta l)'\ge
31\delta l/32\), and the competing upper derivatives at the
other three faces are strictly smaller than the corresponding
fractions of this rate.

The interval test excludes all states at the first exit and
those with \(u\ge-1/64\) at the second. For the remainder at
\(l=1/512\), normalize the incoming tangent to \(\delta l=1\)
at the time of exit of the reference state. Subtract the flow
direction and rescale positively by taking
\[
           \widetilde\delta=l'\delta-(u',v',w',l').
\]
The stable normal annihilates the subtracted vector. Importantly,
this removes the fast direction **after** its passage through
the block. Since \(u\le-1/64\),
\[
 \widetilde\delta u\ \ge\ \nu/64-0.0006-1.03/(4\cdot512)>0.0085,
 \qquad
 |\widetilde\delta v|,|\widetilde\delta w|<0.0046,\qquad
 \widetilde\delta l=0 .
\]
Thus it suffices to propagate all exit directions with
\(\widetilde\delta u=1,\ |\widetilde\delta v|,|\widetilde\delta w|
\le5/8,\ \widetilde\delta l=0\). The exit check uses eight equal
\(l\) intervals on \(u=-1/16\) and 32 equal \(u\) intervals
on \(l=1/512\). Only state exclusions are enabled for the first
eight and for the last 20 of the 32. The other 12 allow the
positive-equilibrium tangent cone as well. No exit verification
uses (3) recursively.

The [corner checker](curvature_corner.py) specializes the
[middle-face verifier](curvature_extremes.py), retaining the
original rigorous Taylor steps and [arithmetic assumptions](../../../TAIL_FACES.md#7-replay-and-rounding).
Its two sectors use \(t=D/p,p/D\) respectively and nine intervals
each from 0 to \(2^{-12}\), cut at powers of two down to \(2^{-20}\).
The inclusion at zero is used to cover arbitrarily small **positive**
ratios. No claim that \(l>0\) on the exact vertex is needed.
The full radial ranges are unchanged. At the axis the state frame
uses the sheared column \(b_r+\lambda_0 b_t\) and \(b_r\) when
\(\lambda_0\ne0\), where \(b_r,b_t\) are the two derivative
centers and \(\lambda_0\) is the slope center of the middle-face
calculation. The coefficient radii are
\(\operatorname{rad}(t)/|\lambda_0|\) and this same quantity plus
\(\operatorname{rad}(r)\), by direct substitution. Shear rounding
is charged against the new first radius. For zero slope center
use the original columns. All state and tangent errors are kept
separately. With a radial interval containing zero only state
exclusions can succeed. The fast cone is verified from interval
bounds on all four components in the eigenbasis, with a positive
lower bound on the magnitude of the fourth.

Run from the problem root with assertions enabled.

~~~sh
python3 -B research/detached/general/curvature_zero.py
python3 -B research/detached/general/curvature_extremes.py --jobs 6
python3 -B research/detached/general/curvature_corner.py --jobs 6
~~~

The last run passed both exit checks and all 18 intervals with
12,472 accepted axis boxes and 786 uses of (3). The middle-face
run covered 148 intervals including both approaches to the double
end. The [double-end cap](../../../TAIL_ZERO.md#regular-end-surface-near-the-double-end)
itself is not an incoming cap tending to the positive equilibrium.

## 5. What a sequence of high-order failures would require

In addition to the bounded offset in (1), if \(n\to\infty\)
and \(K\to0\), the smaller-slope axis must limit, on a subsequence,
to an incoming stable cap on **A or B**, away from the vertices.
Indeed the [long-profile alternatives](../../../TAIL_ZERO.md#how-many-transitions-can-occur)
and the face and vertex tests there give a stable face in the
bounded offset range. Section 4 removes C. On A or B the initial
warp stays positive, whereas the other warp tends to zero.
For non-affine limiting caps the initial mode stays nonzero, and
the smaller-slope axis is therefore selected. The one affine
stable cap on A also has the smaller-slope axis selected nearby.
On a fixed incoming cut the divided mode is regular and nonzero
there. Transport through the long passage multiplies the signed
mode size by \(O(e^{-a_n/2})\) by the scaled transfer of
[the one-sided test](../../../TAIL_ZERO.md#analytic-one-sided-test-on-a-face).
The regular terminal inverse preserves this bound relative to
the initial mode even as the latter tends to zero. At this affine
cap \(V\Phi>0\) by the constant-shot formula extended in the raw
jets. Indeed \(g=p=1/2,\ D=0\), and
\((6m-2)d\log(g^2p)+dK/(gp^2)\) is positive on \(V\).
By the same regular one-sided limit as in §4, a failure requires
\(V\Phi\le0\) on the limiting face. Further finite exclusions
are given by [the transverse face test](curvature_transverse.md).

At positive interior accumulation levels see the
[weak inequality test](curvature_extremes.md#1-why-a-zero-of-the-limiting-derivative-is-harmless-under-a-weak-sign).
The bounded-offset band still contains finite-order profiles
beyond the reach of these asymptotic arguments.

**Signed version of (1).** After increasing \(C\) if necessary
one can replace \(\big||r|-a_n(K)\big|\) by \(|r-a_n(K)|\)
in (1), including its separate strict signs. To see this it
suffices to exclude selected sequences with \(a_n\to\infty\)
and \(r=-a_n+O(1)\) outside the upper strip. The positive-band
[slope comparison](equal_switch.md#2-relation-to-selecting-the-larger-slope)
excludes them unless \(K\to0\) along a subsequence. At zero,
order the axes temporarily by increasing slope. In the bounded
offset range the incoming cap is a stable face as above. It is
strictly selected on A and B by the preceding mode comparison,
and on C by the comparison in [the C-face proof](curvature_extremes.md#2-a-face-with-zero-initial-warp).
This contradicts the assumed opposite ordering. In particular,
at all sufficiently large orders **every score tie** passes the
single-derivative test in both orientations, uniformly in \(K\).
