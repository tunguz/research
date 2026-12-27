# A Cauchy family with the prescribed complete cone

[Calculation](spacelike_proof.py) · [Record](spacelike_proof.json) ·
[Large-radius proof](spacelike_end.md) · [Window theorem](spacelike_window.md)

Fix initial radius unit \(R_0=1\) and use \(u=U/2\), where \(U\) is central
proper time. For **all** \(|p|\le 4\,10^{-90}\) there is a common smooth
construction of one-ended, complete asymptotically flat Cauchy data on
\(\mathbb R^3\). Every sphere away from the regular center is initially
untrapped. The outgoing cone from the center on this slice carries the
[specified scalar and geometry](window_taper.md), including the whole
tail to infinity. For the maximal globally hyperbolic development, the
part of the future on and after this cone is the regular characteristic
development with its regular center. This identification requires no
assumption about how long the center survives.

## 1. Constructing a collar before the cone

On the given cone \(\mathcal C\), set \(v=r\) and follow this label on
incoming null rays. The [initial bounds](window_taper.md) give a common
constant \(D=1\) for \(|r\psi|\) on \(v\ge e^5\) and the initial Bondi
mass. Fix \(V=1024\) now. There is no dependence of \(V\) on a subsequently
chosen time of existence.

At the vertex the fixed wave and its direction are analytic on a common
disk. The latter is a polynomial and analytic time and ray corrections
of the former. The coefficient majorant and evenness argument in
[the vertex proof](causal_proof.md#1-one-initial-cone) apply jointly
in the parameter. Indeed the initial Cauchy bounds can be taken on a
larger complex parameter disk. Each recursively computed coefficient is
analytic there and convergence is uniform on a smaller spacetime disk.
The additive scalar constant follows by integration of the actual
tapered profile and depends smoothly on \(p\). Thus a whole neighborhood
of the vertex is available, on both sides of \(\mathcal C\). Regular
diagonal coordinates there have time \(T\), \(U(T,0)=T\),
\(U_r|_T=-1/\bar g\). The even radial fields give smooth Cartesian data.

Choose a fixed small incoming label \(v_*>0\) in this neighborhood,
leaving an overlap. Use the trace there as input on \([v_*,V+1]\).
For clarity the evolution off the cone can be done in either direction.
In the notation of [finite characteristic evolution](exterior_proof.md#1-finite-characteristic-evolution)
integrate \((\log(-\nu))_v=2\kappa m/r^2\) and
\(\zeta_v=-\nu\vartheta/r\) at each time. The right sides for
\((r,m,\kappa,\vartheta)_u\) then define a smooth vector field on the
open subset of the fourfold continuous-function space with \(r,\kappa>0\).
The inner trace supplies \(\nu<0\). On the compact set of initial
functions, all denominators have positive margins. A uniform short
time follows from local existence and compactness in \(p\). The two
constraint errors solve the same homogeneous ODEs backwards. Higher
spatial derivatives satisfy linear equations at top order with already
controlled lower derivatives, giving smooth dependence on the same
strip. Uniqueness on the overlap with the vertex gives one solution.
By shrinking the time, \(\lambda=r_v>0,\ d=1-2m/r>0\) there. Near the
axis the strip is understood in the regular chart, truncated to the
physical side of the center.

Set
\[
 \sigma=r(u,V)-V,\quad c_*=-\sigma_u,\quad
 a=r_\sigma,\quad \lambda=r_v .
\]
Initially \(c_*=\bar g(0,V)\ge1\). On a common short interval this is
an invertible smooth change with \(c_*>0\), increasing into the past.
Since \(r_u=-\bar g\), the two-dimensional metric becomes
\[
 \Omega^2 d\sigma\,dv,\qquad
 a=\bar g/c_*,\qquad \Omega^2=4g\lambda/c_*=4a\lambda/d.
\]
On the past side both \(a,\lambda\) are positive. If \(L\) bounds the
derivative of \(F=r\psi\) on the trace at \(V\), choose
\(0<\eta\) inside the collar with \(\eta(1+L)^2<2^{-24}\).
This is a choice independent of \(p\). The extension in
[the end proof](spacelike_end.md#1-data-in-the-collar) preserves that
trace through \(\eta/2\) and keeps \(r=V+\sigma\) at \(v=V\).
Its contraction on the infinite quadrant has displacement below
.027 and Lipschitz constant below .171 on a ball of radius \(1/4\).
It matches on an open overlap by rectangle uniqueness. In particular
the free trace is extended only to the past. The mass and transverse
derivatives on the entire given cone are fixed by the radial equations.

## 2. Joining the regular cap to the asymptotic end

Near the vertex use \(T=0\) as the slice. Along this cap
\[
 u_r=-1/(2\bar g),\quad v_r=1/(2\lambda),\quad
 \sigma_r=c_* /(2\bar g).
\]
Thus it is a graph \(\sigma=b_0(v)\), with \(b_0(0)=0,\ b_0'>0\).
The regular vertex interpretation at \(v=0\) uses \(v\sim r/2\) and
\(\sigma\sim\bar g(0,V)r/2\). Choose a common \(\delta>0\) so that
\(b_0(2\delta)<\eta/8\) and this graph lies in the vertex chart there.
On \([0,V]\) integrate from zero a convex smooth blend of \(b_0'\)
and \(\beta=\eta/(8V)\), equal to the former through \(\delta\)
and to the latter from \(2\delta\). Call the result \(b(v)\).
It is positive off the center with \(b(V)<\eta/4\).
The matching region can be chosen small enough near \(V\) for the
continuation to stay in \(\sigma<\eta/2\). Use the
[end graph](spacelike_end.md#5-a-spacelike-graph-and-its-asymptotic-derivatives)
to blend to \(b'=\lambda/a\) by \(V+1\).

With \(z=b'>0,\ h=\Omega\sqrt z\), radial unit tangent \(E\) and
future unit normal \(N\) are
\[
 E=h^{-1}(z\partial_\sigma+\partial_v),\qquad
 N=h^{-1}(-z\partial_\sigma+\partial_v).
\]
The future null derivatives \((N+E)r=2\lambda/h\),
\((N-E)r=-2az/h\) have strict opposite signs. In particular \(Er>0\),
\((Er)^2-(Nr)^2=d\). The checker verifies the mass constraint even
in the transition, where generally \(Nr\ne0\),
\[
 Em=r^2\{Er[(E\psi)^2+(N\psi)^2]-2Nr(E\psi)(N\psi)\}.
\]
All Cauchy constraints follow from the spacetime equations by
Gauss–Codazzi. On the end \(Nr=0\). The metric is
\(d^{-1}dr^2+r^2d\omega^2\) with \(d^{-1}=1+2M_{\rm ADM}/r+O(r^{-2})\).
The scalar, normal derivative and second fundamental form are respectively
\(O(r^{-1}),O(r^{-3}),O(r^{-4})\) with differentiated estimates in
[§§5–6](spacelike_end.md#6-induced-data-adm-mass-and-radiation).
The slice \(\Sigma\) is complete and smooth in fixed areal coordinates,
including in \(p\). The stronger trace choice gives
\[
 0\le M_{\rm ADM}-M_B(0)
 \le(2^{-12}+28/(\sqrt3 V^{3/2}))^2<10^{-6}.
\]
This difference is past radiation. It is never added to the final
Bondi mass.

## 3. Embedding the constructed future

Use the smooth Einstein–scalar Cauchy theorem in
[Ringström, *Existence of a maximal globally hyperbolic development*](https://people.kth.se/~hansr/mghd.pdf),
Theorems 2.3–2.4, Definition 2.5, Lemma 2.8 and §10. This reference
supplies the corrected maximality proof. With zero potential and field
\(\phi=2\psi\), its Ricci normalization is the one used here. Use
\(\bar k=-K\) for its sign of the second fundamental form. This is an
external theorem for smooth data. The argument here checks which
solution that theorem identifies.

Let \(S\) consist of \(0\le\sigma\le b(v)\), \(v\ge0\), with the
vertex filled in. Attach along \(\mathcal C\) the union of the regular
finite characteristic past regions with these data. Use interior points
of regular regions, with a neighborhood at every regular center. Here
and below, "past" includes the part interior in radius all the way down
to the axis. A finite outer boundary at which the solution was simply
truncated is excluded. Initial center charts and the regular null
equations give uniqueness on overlaps, including where \(r_v=0\).
One can cover a common compact past by small regular rectangles off
the axis and regular center neighborhoods, starting at the cone.
At positive radius the rectangle proof evolves the integrated radial
system in [§1 of the exterior proof](exterior_proof.md#1-finite-characteristic-evolution).
At a regular axis use the smooth Bondi evolution on short moving-label
intervals, possible since \(d=1\) there. The scalar shift is fixed.
Hence the fields agree wherever the same regular past is present.
Incoming labels on the axis agree as well, by tracing the same rays.
Equivalently, compare along successive constant \(u\) sections up to
the smaller common outer label. At any first possible disagreement
the shared section extends by these local uniqueness statements.
This gives a single open coordinate domain off the axis and smooth
center charts without duplicated boundary points. The collar gives
smooth matching also across the initial cone on every compact segment.

Every past-inextendible causal curve in this future must reach the
slice. In the characteristic part, both null labels decrease weakly
to the past. The curve stays in a compact regular past triangle until
it reaches the cone. At the center the two labels extend continuously
and are monotone along the axis itself. The limiting labels give a
past endpoint, since away from the axis the angular variation costs
at most a constant times the sum of the label variations, by the
causal inequality. At the axis the spheres shrink to a point.
In \(S\), \(v\) decreases and \(\sigma\) increases to the past,
so the same argument applies in the compact part \(v\le v_{\rm start}\).
There is no past escape through the outer end. On the slice
\(\sigma=b(v)\) the strict crossing sign follows from \(b'>0\),
and at the vertex from the regular cap.

To apply maximality, glue the **whole past half** of any globally
hyperbolic development of these Cauchy data to this constructed
future along \(\Sigma\). The metric and scalar have matching smooth
germs. For example, extend each small piece of the slice locally using
the smooth solution in its neighborhood and apply local Cauchy
uniqueness. Equivalently, in Gaussian normal coordinates the induced
data determine all normal jets by the evolution equations. The gluing
is along closed boundary copies by their common identity, with
two-sided charts of possibly varying width. A curve staying to the
past of the slice must reach it to the future by the Cauchy property
in the retained past. On the other side we just proved the reverse
assertion. Strict crossing gives uniqueness. This produces a globally
hyperbolic development and therefore an isometric embedding into the
maximal one \(M\), fixing \(\Sigma\).

## 4. Exhaustion in the opposite direction

It matters that maximality gives only the preceding inclusion. To
establish the reverse one, extend rotations to \(M\) by applying
maximality to the rotated embedding of the data. Inverses and the
group law hold because isometries agreeing on \(\Sigma\) and on its
future normal coincide by propagation in normal neighborhoods.
This argument intertwines the rotations of the constructed future
with those in \(M\). The action is smooth by the exponential map,
starting from the smooth action on the initial orthonormal frames and
propagating along finite chains of such neighborhoods.

Average a smooth future timelike field over rotations. Multiply by a
positive invariant factor to give bounded length in a complete
auxiliary Riemannian metric. For example average a complete metric
first. The averaged length of every divergent path is infinite,
since the square root of the average dominates the average of square
roots, and each rotated path diverges. The resulting invariant
timelike field is complete. Each orbit meets the Cauchy slice once,
so its flow gives a smooth equivariant product with \(\Sigma\).
There is one regular axis. In the quotient write \(\tau\) for flow
time and \(y\) for initial radial label. Off the axis the quotient
metric and null slopes are
\[
 -A\,d\tau^2+2B\,d\tau\,dy+C\,dy^2,\qquad
 \frac{d\tau}{dy}=\frac{B\pm\sqrt{B^2+AC}}{A},\qquad A>0 .
\]
Future means \(A\dot\tau-B\dot y>0\). Hence \(y\) increases on
outgoing rays and decreases on incoming rays. Opposite rays cross
at most once, since the derivative of outgoing minus incoming time
is positive at every zero on their common \(y\)-interval. Rays of
the same family have unique continuations. Neither sign of \(C\)
nor monotonicity of the *areal* radius is used.

Every outgoing ray from the slice already reaches arbitrarily large
radius in \(S\) at constant \(\sigma\), including \(\mathcal C\) at
zero. It has no further regular endpoint since orbit radius would
be finite there. Every incoming ray from the slice off the axis has
its constant-\(v\) segment to the cone in \(S\). A point of the
Cauchy future outside \(S\) therefore has a past outgoing segment
to the axis strictly after the vertex. Indeed following it backwards
must hit the slice or axis by the Cauchy property. Its past incoming
segment reaches the slice and crosses \(\mathcal C\) exactly once.
For an axis point use the unique incoming family in the quotient
and take its own emission time.

Assign \(u\) by central half-proper time and \(v\) by crossing
radius on \(\mathcal C\). Smooth dependence and transversality give
null coordinates away from the axis. On the past incoming segment
emission times run continuously and once through \([0,u]\), by
radial order. For each emission time \(u'\) the past outgoing
segment runs through all the labels from its regular center
\(v_\Gamma(u')\) to \(v\). These segments fill the closed triangle
\[
 0\le u'\le u,\qquad v_\Gamma(u')\le v'\le v .
\]
It is compact by continuous dependence along the two compact families
of segments, with regular axis charts. The sign \(r_u<0\) required
in the finite null system persists by incoming Raychaudhuri from the
cone, \(\partial_u(r_u/\Omega^2)=-2r\psi_u^2/\Omega^2\le0\) in
future-oriented coordinates. There is no division by \(r_v\).
Consequently this is one of the regular characteristic past regions
used above. Taking a slightly later regular off-axis point puts the
given point in the interior of the union. This proves exhaustion
even across a marginal sphere, with no continuation past a singular
center presumed.

## 5. Outcomes and completeness

The added region can send outgoing signals to infinity. Its null
end matches smoothly by the [compactification argument](spacelike_end.md#4-the-null-end-before-the-prescribed-cone)
on bounded \(\sigma\)-intervals. Thus the set of escaping cuts at
and after the vertex, their radii and their Bondi masses are
unchanged. On the positive side every nonescaping regular point is
still nonescaping by §4. On the critical side divergence of curvature
on the unique axis precludes a further regular emission time beyond
the finite endpoint in this Cauchy future.

For a future causal geodesic in \(S\), \(\sigma\) is nonincreasing
and \(v\) is nondecreasing. If \(v\) remains bounded, the compact
regular region gives continuation unless affine time is infinite.
Indeed the label limits give a point as in §3. In a small temporal
chart there the causal velocity has norm bounded by a constant times
the time component. The geodesic equation bounds the derivative
of the logarithm of that component with respect to chart time.
It stays bounded over the remaining finite chart interval. This also
covers the vertex in regular coordinates. If \(v\to\infty\), a zero
of \(\dot v\) would force a radial incoming null geodesic of constant
label by uniqueness. Otherwise the
[geodesic identity](spacelike_end.md) and \(r\asymp v\) imply, for
fixed angular momentum \(J\),
\[
 \frac{d\dot v^2}{dv}=2\ddot v
 \le C v^{-2}\dot v^2+C J^2 v^{-3}.
\]
Both coefficients are integrable, so \(\dot v\) is bounded and escape
requires infinite affine time. Geodesics crossing the cone on the
negative side are complete by [the characteristic argument](causal_proof.md#4-completeness-on-the-negative-side).
Every future-inextendible causal geodesic from the past side of
\(\Sigma\) first crosses it. Hence the asserted negative completeness
holds in the maximal development.

The identities and numerical margins in this argument are replayable.
The collar size, graph blending radii near the vertex, and past cutoff
time are existential common choices. The causal and smoothness
arguments are mathematical proofs subject to review.
