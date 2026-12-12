# Endpoint oscillations on the high-order AdS fibers

Fix \(0<K<K_*=32/729\). Keep the axes ordered and use
\[
 \begin{gathered}
  K=8m^3(1-m)^2(1-2m),\qquad 1/3<m<1/2,\qquad
  \gamma=\sqrt{3m-1},\qquad \omega=\tfrac12\sqrt{25-35m},
  \qquad k=\omega/\gamma,\\
 U=\log(G^2P),\quad h=-\tfrac12\log P,\quad
 U_d=2\log((1-2m)(1-m)),\qquad
 e_n=\exp(-\pi(n+1)/(2k)).
 \end{gathered}
\]
The subscripts \(L,R\) mean evaluation at the two axes. The value \(U_d\)
is that of the regular axis on the affine double end
[of the long-interval theorem](FIXED_K_TAIL.md#one-long-side-or-two).
Write \(D\) for its axis data \(G=1-2m,\ P=(1-m)^2\).

**Theorem.** For each sign of \(W\) at the left axis the following counts
hold as \(n\to\infty\) at the given \(K\).

1. The projection of the order-\(n\) fiber to \((U_L,U_R)\) has
   \(2n+O(1)\) ordinary semicubical cusps, counted on the source.
   There are at most \(O(1)\) other stationary points.
2. At the fixed value \(U_L=U_d\) the number of profiles is \(n+O(1)\).
   The **maximum** over all prescribed values of \(U_L\) is \(2n+O(1)\).
   This latter growth is attained at \(U_L=U_d+c e_n^2\) for a suitable
   constant \(c>0\) independent of \(n\) and the sign.
3. All these counts, with the same error convention, already hold on
   the distinguished circle of
   [the fixed-level stabilization](TAIL_STABILIZATION.md), with its two
   affine points removed.

The corresponding limiting locus of regular half-lines tending to
\(E_+\) closes at \(D\) by a single arc. Near \(D\) it is a
\(C^{1,1}\) graph in the first-axis mode parameter. It is **not twice
differentiable** there. The signed difference \(U_L-U_d\) changes sign
infinitely often on **each** side.

Thus even the endpoint coordinates with the particularly simple
[variation law](ADS_VARIATION.md) have substantial multiplicity.
This occurs on the main component. It gives no evidence by itself
for the existence of extra circles. The
[algebra checks](verify_ads_endpoints.py) cover the local identities
and the shape calculations below.

## 1. Flux on an outward segment

Use \(s\) increasing outwards, \(dx/ds=q=\sqrt Q,\ r=Q_x/q,\ p=U_s\),
\(y=h_s\), and the mode pair
\(\Gamma=(q^2G_{xx}/G,q^3 W)\) of
[the long-interval analysis](FIXED_K_TAIL.md#1-the-middle-of-a-long-profile).
In a variation at fixed \(K\) the one-form
\[
 \mathcal F=q\big[2\,dp+6y\,dh-(r-p/2)\,dU\big]
\]
is conserved along an orbit by
[the pointwise formula](ADS_VARIATION.md#pointwise-first-variation).
Moving the evaluation section adds zero. At a regular **outer** axis
it is \(\kappa_{\rm ax}\,dU_{\rm ax}\), where \(\kappa_{\rm ax}>0\)
is the inward slope. Throughout we take \(q=1\) on the starting section.

First consider one wing starting at \(r=0\) with
\(\Gamma=\delta e_\vartheta,\ e_\vartheta=(\cos\vartheta,-\sin\vartheta)\),
and ending at a regular outer axis. Write \(T\) for the time to the
fixed section \(p=-p_0\) near that axis, and \(E=e^{-\gamma T}\).
Let \(A_0,c_e,I,D_c,D_e,\psi\) have the conventions of
[the wing calculation](FIXED_K_TAIL.md#3-the-three-asymptotic-matching-quantities).
For a fixed large lifted angle integer \(j\), the terminal phase equation
determines a unique large \(T\) for every sufficiently small
\(\delta\ge0\) and bounded \(\vartheta\), with
\[
 \omega T=j\pi-\psi(\vartheta)+o(1),\qquad
 \kappa_{\rm ax} E=e^{c_e}+o(1),\qquad
 p(0)=-A_0 E+\delta^2 I(\vartheta)+o(E+\delta^2).
 \tag{1}
\]
At zero amplitude use the divided mode, so the selected background is
affine. The first equation has derivative \(\omega+o(1)\) in \(T\)
in residual form by the transfer estimates. Only the indicated large
solution is used. All errors here and in the wing expansions below are
uniform for \(\vartheta\) in compact sets, \(j\to\infty,\ \delta\to0\),
irrespective of the relative rates.

More explicitly, take bounded changes of \(T\) around a large base
length \(T_0\) and write \(\delta=\epsilon z\) with \(\epsilon\to0\)
and \(z\) bounded. The error in the last row of (1), divided by
\(e^{-\gamma T_0}+\epsilon^2\), and the other \(o(1)\) errors tend
to zero with every fixed finite number of derivatives in these local
variables and the angle. This follows from the fixed complex neighborhood
bounds and real convergence in
[the derivative estimates](FIXED_K_TAIL.md#derivative-control).
Indeed Cauchy bounds on any higher derivatives allow repeated real
difference quotients on slightly smaller boxes. For \(T\) solved from
the phase equation use \(T_0=j\pi/\omega\), absorbing the bounded
angle term. The local divided angle extends through \(z=0\) via the
propagator and the signed terminal radius of the prescribed parity.
The implicit solution has the same derivative estimates by the uniform
lower bound for the length derivative.

Set \(\Omega^2=6-8m\), and let \(X\) be the linearized \(F=\log G\)
on the reference central trajectory with \(\Delta p=0,\ \Delta\Gamma(0)
=e_\vartheta\). In this variation \(\Delta U=0\), so
\(\Delta h=X\) and \(\Delta y=X_s\). Put \(X_0=X(0),\,Y_0=X_s(0)\)
and \(h_0=-\log(2m(1-m))/2\). In the central coordinates
\[
 h(0)=h_0+\delta X_0+O(E+\delta^2),\qquad
 y(0)=\delta Y_0+O(E+\delta^2),\qquad U(0)=U_0+O((E+\delta)^2)
\]
where \(U_0=\log(2m^3(1-m))\). The last estimate uses the energy at
\(r=0\) with potential derivatives \(D_U=2\gamma^2,\ D_h=0\) there
at the reference state. The bounds with derivatives in the local
variables just specified follow by Taylor expansion, with \(\epsilon\)
replacing \(\delta\) on the right.

We claim the following expansion, in which \(C=A_0e^{-c_e}>0\):
\[
 U_{\rm ax}-U_d
   =-C E^2+
       e^{-c_e} E\delta^2\big(2I(\vartheta)+3 X_0Y_0\big)
       +o\big(E(E+\delta^2)\big).
 \tag{2}
\]
To see the integration constant, first put \(\delta=0\) and take arbitrary
large lengths without imposing the divided phase. The trajectory is
affine and lands on the regular end surface for every such length,
since the surface contains the \(r\)-line \(\Gamma=0\). Its data
tend to \(D\). At the central cut the flux gives
\(\kappa_{\rm ax}\partial_T U_{\rm ax}
=2 A_0\gamma E+o(E)\), by (1) before imposing the phase, with the
terms \(6y\,\partial_T h+(p/2)\partial_T U\) of higher order.
Integration up to infinite length gives \(-C E^2+o(E^2)\).

Now impose the phase, fix its integer and the central angle, and
integrate in \(z\) from zero. Then \(T_z=o(1)\), so the relative
change of \(E\) is \(o(1)\). By (1) the term \(2p_z\) gives
\(4\epsilon^2 z I+o(e^{-\gamma T_0}+\epsilon^2)\), and \(6y h_z\)
gives \(6\epsilon^2 z X_0Y_0\) with the same error size.
The remaining term is negligible. Divide by \(\kappa_{\rm ax}\)
and integrate to get (2), with error \(o(e^{-\gamma T_0}
(e^{-\gamma T_0}+\epsilon^2))\) on bounded \(z\)-sets. This argument
holds through any fixed number of angular and scaled amplitude
derivatives. For the constant of integration one differentiates its
integral in length using the same flux bounds.

### The one-sided quadratic form

We need the mixed term in (2), including its sign. With the conventions
of [the scattering calculation](ADS_FOLDS.md#1-monodromy-and-the-quadratic-form-of-the-central-mode),
let \(P_+\) take the central vector to the free amplitudes at \(+\infty\)
of \(Y=\sqrt{\cosh t}\,X\), \(t=\gamma s\). Then
\[
 2 I(\vartheta)+3X_0Y_0=3\gamma k^2 |P_+ e_\vartheta|^2 .
 \tag{3}
\]
Indeed set \(V=\operatorname{sech}^2t,\ a=\tanh t,\ D_0=k^2-V/4\).
Here primes refer to \(t\), and \(Y''+D_0 Y=0\). Integrating on
the positive half-line gives
\[
 \begin{aligned}
 \frac{I(\vartheta)}{3\gamma}
 &=\int_0^\infty V(Y'-aY/2)^2\,dt\\
 &=-Y(0)Y'(0)+\int_0^\infty[(k^2+5/4)V-2V^2]Y^2\,dt\\
 &=\tfrac12 k^2|P_+e_\vartheta|^2-\tfrac12 Y(0)Y'(0).
 \end{aligned}
\]
In the last line use the primitive
\((a''Y^2-2a'YY'+2a(Y'^2+D_0Y^2))/4\), whose value at zero is
\(-Y(0)Y'(0)/2\). Now \(Y(0)=X_0,\ Y'(0)=Y_0/\gamma\).
This proves (3).

## 2. The two endpoints

Use the left central angle \(-\theta\) and the right central angle
\(\theta\), lengths \(T_i\), factors \(E_i=e^{-\gamma T_i}\) and
lifted angle integers \(j_i\) for \(i=L,R\). Write \(\kappa_i\) for
the inward slopes and \(\mathfrak r=\log(\kappa_R/\kappa_L)\).
For the matched two-wing profiles we have
\[
 \begin{gathered}
 j_L+j_R=n+1,\qquad \operatorname{sgn}W_L=(-1)^{j_L+1},\\
 \delta^2[I(\theta)+I(-\theta)]=A_0(E_L+E_R)(1+o(1)).
 \end{gathered} \tag{4}
\]
For every sufficiently large pair of integers this defines profiles
with \(\theta\) as free variable on any fixed compact angle interval
by [the central charts](ADS_RAY_MULTIPLICITY.md#1-central-phase-as-a-free-parameter).
The scaled amplitude is bounded away from zero for
\(\epsilon^2=e^{-\gamma j_L\pi/\omega}+e^{-\gamma j_R\pi/\omega}\).
The equations for the lengths and scaled amplitude have uniformly
invertible derivative in those three variables by the same charts.
Consequently all errors in (1), (2), (4) have the asserted angular
derivative control on the matched profiles. Every sequence with
both lengths diverging uses these charts up to a lift change,
by [the matching analysis](FIXED_K_TAIL.md#5-the-two-sided-matching-equations).

Use the increasing angular coordinate \(t=t(\theta)\) of
[the periodic factor](ADS_FOLDS.md#2-shape-of-the-limiting-periodic-factor).
From here on \(t\) denotes this angle, not time. Write \(\rho\) for
the normalized inner product of the two columns of \(D_c\). Set
\[
 b=\rho\sin 2t,\qquad d=\sqrt{1-\rho^2}/k,\qquad
 0<|\rho|=\operatorname{sech}(\pi k).
\]
Then \(t(\theta+\pi)=t(\theta)+\pi\) and
\[
 |D_c e_{\pm\theta}|^2=N(1\mp b),\qquad
 N=\alpha^2\cos^2\theta+\beta^2\sin^2\theta
\]
where \(\alpha,\beta>0\) are the column lengths.
The same ratio of squared norms holds for \(P_+\), by conformality
in [the central linear equation](ADS_RAY_MULTIPLICITY.md#3-nonzero-reflection-in-the-central-linear-equation).
The product \(X_0Y_0\) changes sign under \(\theta\mapsto-\theta\)
by the even and odd central solutions. Thus (3) gives
\[
 2I(\pm\theta)+3X_0(\pm\theta)Y_0(\pm\theta)
       =[I(\theta)+I(-\theta)](1\mp b).
\]
Equations (2) and (4) now imply the central formulas
\[
 \boxed{\begin{aligned}
 U_L-U_d&=C E_L[ E_R+b(E_L+E_R)+o(E_L+E_R)],\\
 U_R-U_d&=C E_R[ E_L-b(E_L+E_R)+o(E_L+E_R)] .
 \end{aligned}} \tag{5}
\]
In addition, using \(t'(\theta)=\alpha\beta/N\) and
\(\psi'(\theta)=\det D_c/|D_c e_\theta|^2\) in (1) gives
\[
 \frac{d\log E_L}{dt}=-\frac{d}{1+b}+o(1),\qquad
 \frac{d\log E_R}{dt}=\frac{d}{1-b}+o(1),\qquad
 \frac{d\mathfrak r}{dt}=-\frac{2d}{1-b^2}+o(1). \tag{6}
\]
All errors in (5) divided by the indicated sum and those in (6)
tend to zero with any fixed number of angular derivatives.
In particular (5) applies even if one scale is arbitrarily smaller
than the other.

## 3. Compactifying the stable half-lines

At the fixed \(K\), let \(\mathcal S\) be the set of regular left
axis data with positive solutions on the whole forward \(s\)-half-line
tending to \(E_+\), the state
\(G=m,\ U=U_0,\ v=p=0,\ r=2\gamma\). The constant profile is included.
These data need not be assumed to be limits of finite profiles.

**Compactness.** The set \(\mathcal S\cup\{D\}\) is compact.
Off \(D\), \(\mathcal S\) is locally a real analytic zero set with
the stable test \(\Phi=0\) of
[the fixed-level analysis](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n).
In fact \(q\) grows exponentially at infinity on each such half-line,
so its volume coordinate extends to infinity. Also \(G<1\).
Otherwise its maximum is at least one and is attained since the
limit is \(m<1\). At an interior maximum this contradicts
\((Q(\log G)_x)_x=2G-2+P/G\). At the axis the same equation
forces strictly positive inward derivative at such a maximum.
The [uniform axis estimates](COMPACTNESS.md#1-uniform-axis-bounds)
therefore apply unchanged up to \(x=1/4\) in unit initial slope.
Past a common large inward \(r\) section one has bounded \(r\)
by \(r_s=6G-2-r^2/2\) and its required positive limit. The energy
then places the rest of the orbit in a fixed compact part of the
state space as in [the middle estimates](COMPACTNESS.md#2-the-middle-interval-has-bounded-length).

Consequently, from every sequence of these data we obtain a regular
limiting trajectory on the entire forward half-line. Translates
with distance to the axis tending to infinity have full-line limits
of exactly the three kinds in
[(2) of the long-interval analysis](FIXED_K_TAIL.md#1-the-middle-of-a-long-profile).
That proof uses only the bounded full-line state and the equations.
It follows in particular that the limiting half-line must tend to
\(E_+\) or to its negative-\(r\) counterpart \(E_-\). Indeed, far
enough out, \(r\) is close to \([-2\gamma,2\gamma]\) and
\(r_s\) is strictly positive on each fixed compact subinterval of
\((-2\gamma,2\gamma)\). In the \(E_-\) case the half-line is the
affine double end by the mode argument of the same proof.

If the limit tends to \(E_+\), the sequence stays uniformly close
to \(E_+\) beyond some common time for all sufficiently large
indices. To check this, take the starting time far enough that
all later translates are close in \(G,U,v,p\) to their equilibrium
values, with \(r\) close to the stated interval, uniformly by the
full-line limits. At this starting time the limiting \(r\) is
near \(2\gamma\). The derivative test prevents a return through
any chosen slightly lower interior value. Taking the time large
and using continuous dependence proves the assertion. Hence in
a neighborhood of each such axis point the forward stable graph
test is both necessary and sufficient, by its local uniqueness.
This proves the compactness and local analytic assertions.

**The end at \(D\).** A sequence in \(\mathcal S\) tending to \(D\)
has a unique distant upward crossing of \(r=0\).
In fact the limiting half-line enters the negative regime and each
actual half-line tends to \(E_+\). By the same translated limits,
all crossings far out are transverse upward crossings, and the
crossing times go to infinity.

Use the left wing from the crossing as before. The right side now
continues to infinity with no terminal phase condition. The same
boundary contraction as in
[the central problem](FIXED_K_TAIL.md#the-central-boundary-problem)
works with \(T_R=\infty\). Integrate \(r-r_c,\Gamma\) forwards
and \(p\) backwards from infinity. The estimates there hold with
the terminal weight omitted, giving
\[
 |\Gamma|+|r-r_c|\lesssim\delta e^{-\gamma s/2},\qquad
 |p|\lesssim\delta^2e^{-\gamma s}.
\]
Here \(s=0\) at the crossing. The backward formula is necessary
for every uniformly small bounded solution. The quadratic expansion
on that side gives \(p_R(0)=\delta^2 I(\theta)+O(\delta^3)\)
by integrating \(Z/q\), or by analytic dependence in the weighted
norms. Every sequence under consideration uses these small
solutions for large indices by the translated limits and the
uniqueness of the distant crossing.

Thus (4) for the amplitude holds with \(E_R=0\).
Solving the left phase equation and this amplitude equation by
the same triangular inverse argument gives for each large \(j_L\)
one arc parametrized by \(\theta\) on any fixed bounded interval,
with the previous derivative control. Conversely these solutions
give regular half-lines in \(\mathcal S\) by the two boundary
problems. The first row of (5) and (6) for \(E_L\) remain valid.
Also, with \(\lambda=G_{xx}(0)\) at the left axis in unit inward
slope, the terminal mode transfer gives
\[
 \begin{aligned}
 U_L-U_d&=C E_L^2(b+o(1)),\\
 \lambda&=(-1)^{j_L}C_1 E_L(\sqrt{1+b}+o(1))
 \end{aligned} \tag{7}
\]
for a fixed constant \(C_1>0\). Indeed
\(|\lambda|\sim \delta E_L^{1/2}|D_c e_{-\theta}|/|D_e^{-1}b_e|\)
as in [the first-mode calculation](ADS_RAY_MULTIPLICITY.md#2-the-first-mode-amplitude),
and (3) identifies \(I(\theta)+I(-\theta)\) with a fixed positive
multiple of \(N\). The errors after factoring out the displayed
powers obey the angular derivative bounds already proved.

The coordinates \(U_L,\lambda\) are nonsingular at \(D\) by
[the jet derivative](ADS_RAY_MULTIPLICITY.md#4-the-other-axis-coordinate-is-smaller-to-first-order).
Furthermore
\[
 \frac{d\log|\lambda|}{dt}
      =\frac{-d+\rho\cos 2t}{1+b}+o(1)<0,
\]
since \(|\rho|<d\) by \(k<\sinh(\pi k)\).
At \(0\le\theta\le2\pi\) the last point of the arc with integer
\(j_L\) is the first of the one with integer \(j_L+2\), by the
lift convention and uniqueness. The same identification on
slightly larger intervals gives smooth overlap. The two signs
therefore give one graph over a punctured interval of \(\lambda\)
closing at \(D\), with no other branches there. All sufficiently
nearby points in \(\mathcal S\) are captured by the preceding
sequence argument. The first row of (7) gives derivative zero at
\(\lambda=0\), derivative \(O(|\lambda|)\) near zero, and bounded
second derivative on the punctured interval by the angular bounds
and the strict logarithmic derivative bound. This is \(C^{1,1}\)
across zero. The ratio
\[
 \frac{U_L-U_d}{\lambda^2}
       =\frac{C}{C_1^2}\frac{b}{1+b}+o(1)
\]
takes both signs bounded away from zero along sequences of either
sign of \(\lambda\). This proves the failure of twice differentiability
and the asserted oscillations.

**No horizontal intervals.** For each fixed \(u\), the set
\(\mathcal S\cap\{U_L=u\}\) is discrete away from \(D\).
Indeed its points with \(h_L\) in an open interval of such data
would form an open and relatively closed set on the line
\(U_L=u\) with \(D\) deleted. Relative closedness follows from
compactness with \(D\) adjoined and the identity theorem for the
local analytic test restricted to this line. Each connected
component of the punctured or unpunctured line is unbounded in
\(h_L\), contradicting compactness. Now the analytic identity
theorem gives discreteness. In particular the horizontal line
at \(U_d\) has only finitely many hits on every compact part of
\(\mathcal S\) away from \(D\), despite the infinite sequence at
the missing end.

## 4. Bounded counts in the two extreme regions

Set \(a_n=\pi(n+1)/k\). Fix any sufficiently large constant \(H\).
First take \(\mathfrak r\ge a_n-H\), using the left axis as
initial point. In the compact family of limiting axis points in
[the stabilization proof](TAIL_STABILIZATION.md#1-limit-data-at-the-smaller-axis)
the limits are in \(\mathcal S\) and exclude \(D\).
Writing \(u=U_L,\ h=h_L\), the exact local test for order \(n\) is
\[
    g_n(u,h)=y_n,\qquad g_n=\Phi/c_n,\qquad y_n=-e^{-a_n},
    \qquad c_n\to c_\infty>0, \tag{8}
\]
by [the phase and length calculation](TAIL_STABILIZATION.md#3-the-exact-tests-near-the-extreme).
Here the convergence is holomorphic on sufficiently small fixed
complex neighborhoods after shrinking. In detail, the length is
\(T=\pi(n+1)/\omega+O(1)\) with the additive part determined by
the phase equation, whose length derivative tends to \(\omega\).
The complex bounds of the stable passage apply to bounded small
changes of this additive part and the incoming data. Local angles
are taken on the nonvanishing scaled **divided** vector near each
real base point, after subtracting its lifted constant. The bounds
on the rotation transfer and its inverse give a uniform lower
bound on its real norm there, so a fixed smaller complex disk
suffices by Cauchy estimates. These estimates also give bounded
second derivatives for the implicit equation, hence a fixed
complex neighborhood of the base data for the solved additive
length by the uniform inverse argument. The exponential factors
defining \(c_n\) then stay bounded there by the integral estimates
for the stable passage. Real convergence and holomorphic local
boundedness give holomorphic convergence on smaller disks by
subsequence compactness and the identity theorem. Shrink so the
unit is nonvanishing there. This argument applies also through
the affine point.

### A local discriminant bound

We show that both the number of points above **any** horizontal
level \(u\) and the number of stationary points of \(u\) on (8)
are bounded independently of large \(n\) on a neighborhood of
each limiting axis point. Take the point as origin in these two
coordinates. The restriction of \(\Phi\) to \(u=0\) has finite
order \(l\ge1\) in \(h\) by section 3. Put \(g=\Phi/c_\infty\).
Prepare \(g_n-y\) and \(g-y\) in \(h\), giving monic polynomials
of degree \(l\) with coefficients holomorphic in \(u,y\) on
common neighborhoods, converging locally uniformly. For example
choose a small circle about \(h=0\) on which \(g(0,h)\ne0\) with
no other zeros inside. For small \(u,y\) the \(l\) zeros inside
are counted with multiplicity by the argument principle. Their
power sums are contour integrals of \(h^j\partial_h(g_n-y)/(g_n-y)\)
and hence converge holomorphically. This gives the polynomials by
Newton's identities and proves the horizontal bound immediately.

Let \(\Delta_n(u,y),\Delta(u,y)\) denote their discriminants.
At \(y=0\) all the polynomials are identical since \(c_n,c_\infty\)
are units. For generic \(u\) near zero let the multiplicities of
the distinct roots of this common polynomial be \(l_i\), and put
\(J=\sum_i(l_i-1)\). The list is constant away from \(u=0\) in a
sufficiently small punctured disk by factoring over meromorphic
germs and taking the discriminant of the square-free part.
At any such \(u\) each cluster splits for \(y\ne0\) at order
\(y^{1/l_i}\) with distinct leading terms. Indeed use a local
\(l_i\)-th root of the nonvanishing analytic factor of \(g_n\)
or \(g\) at the given root as part of a new local coordinate.
The product of the squared pairwise differences therefore has
order exactly \(J\) in \(y\), also for \(g\). It follows by the
identity theorem that all the discriminants are divisible by
\(y^J\), and
\[
       y_n^{-J}\Delta_n(u,y_n)
       \longrightarrow \big(y^{-J}\Delta(u,y)\big)\big|_{y=0}
\]
holomorphically on a smaller disk. Division preserves convergence
by the Cauchy formula in \(y\). The limit is not identically zero.
Thus on a small disk about the center the number of zeros of
the left side is bounded by the argument principle.

The exact curves are regular for large \(n\) by
[the analytic gradient estimate](TAIL_STABILIZATION.md#4-regularity-and-stabilization).
At any stationary point of \(u\), the derivative in \(h\) of the
level equation vanishes, forcing a discriminant zero. Each \(u\)
gives at most \(l\) points. This proves the local stationary bound.
Finite covers now give both bounds throughout the positive extreme.
In the negative extreme \(\mathfrak r\le-a_n+H\) the same proof
bounds the stationary points of \(U_R\), which coincide with those
of \(U_L\) by
\[
                dU_R=-e^{-\mathfrak r}\,dU_L . \tag{9}
\]
For the specific level \(U_L=U_d\) in this negative extreme we
need one further sign.

### The larger-slope endpoint

We claim that throughout \(\mathfrak r\le-a_n+H\) for all large \(n\),
\[
                         U_L>U_d . \tag{10}
\]
Prove this along a sequence, reversing orientation to start at
the smaller right axis. Its limiting half-line belongs to
\(\mathcal S\). Take a fixed cut far out on it where \(r_i\)
is close to \(2\gamma\) and the mode is small. Use the same cut
time on nearby profiles, and rescale \(q=1\) there. The outgoing
passage to the large left axis has length \(T\to\infty\) to
the fixed terminal section and starts with
\(r=r_i,\ \Gamma=\delta e_\vartheta\).
If \(\Gamma=0\) use the direction of the divided mode. We vary
\(\delta\) from zero at fixed \(r_i,\vartheta\) and large terminal
angle integer, imposing the terminal phase throughout.
The passage is the stable finite boundary problem of
[the extreme calculation](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n)
with freely prescribed \(r_i,\Gamma_i\) and terminal \(p=-p_0\).
No continuation back to the small axis is required for this variation.

Here are the relevant uniform estimates. For \(r_i\) close to
\(2\gamma\) and \(\delta\) small, \(T\) equals the large integer
times \(\pi/\omega\) plus a bounded term with bounded first
\(\delta\)-derivative. The slope at the large axis is comparable
to \(e^{\gamma T}\), and
\[
   p(0)=P_s(r_i,\delta e_\vartheta)+O(E),\qquad E=e^{-\gamma T},
 \tag{11}
\]
where \(P_s\) is the analytic stable graph. The error is \(O(E)\)
also after differentiation in \(\delta\).
Indeed the stable difference equation (2) and the terminal
formula (4) of the cited calculation apply to these arbitrary
small incoming data. Their integrals have the same complex
bounds. The phase equation uses the transported initial unit
vector \(e_\vartheta\) instead of the divided axis mode, giving
length derivative \(\omega+o(1)\) by the same rotating transfer.
The slope estimate follows by integrating \(r/2\) and multiplying
by the finite terminal scale factor. The estimates are uniform in
the direction on its compact circle using bounded local angle
lifts and either parity. In particular \(E\) is comparable to
\(E_0=e^{-\gamma T(0)}\) over this variation.

The initial flux on the *infinite* stable graph, in the direction
\(\partial_\delta\), is positive to first order in \(\delta>0\).
For clarity, from [the half-line flux calculation](ADS_VARIATION.md#a-half-line-formula)
it is
\[
 \frac{6\omega^2}{\gamma}\,q_\infty \rho_*^2
        \left(\partial_\delta\log\rho_*+
                    \frac{\gamma}{2\omega}\partial_\delta\varphi_*\right).
 \tag{12}
\]
The derivation of this evaluation at infinity uses just the
stable estimates beyond the cut. Here \(\rho_*,\varphi_*\) are
the outgoing oscillator amplitude and phase in that calculation.
The free vector is \(\delta\) times a nonvanishing analytic vector,
by the invertible divided rotation transfer on the stable graph.
The linearized correspondence with the oscillator is invertible
and \(q_\infty\) is positive analytic, uniformly near these cuts.
Hence (12) equals \(B(r_i,\vartheta)\delta+O(\delta^2)\) with
\(B\) bounded below by a positive constant. By (11) and the
regular state coordinates, the initial flux of the finite problem
differs by \(O(E_0)\). Dividing by the large slope and integrating
in \(\delta\) gives, with constants \(c_1,c_2>0\),
\[
 U_{\rm ax}(\delta)-U_{\rm ax}(0)
       \ \ge\ c_1 E_0\delta^2-c_2 E_0^2\delta . \tag{13}
\]

For the affine term, use arbitrary large \(T\) with \(\Gamma=0\)
before imposing the phase. Formula (11) gives
\(p(0)=-A_i E+o(E)\) with \(A_i>0\) continuous in \(r_i\) and
the error differentiated in \(T\) still \(o(E)\).
Indeed \(P_s(r,0)=0\), and the coefficient in the terminal
formula tends to a strictly positive limit by splitting the
integral into its two ends. At fixed \(r_i\), the energy
linearizes to \(2\gamma^2\,dU(0)=r_i\,dp(0)\) at \(p=\Gamma=0\).
Thus the flux for \(\partial_T\) at the cut is
\[
    \left(2-\frac{r_i^2}{2\gamma^2}\right)
                      \gamma A_i E+o(E).
\]
The terminal data tend to \(D\), so integration from \(T(0)\)
to infinity gives \(U_{\rm ax}(0)-U_d=O(E_0^2)\).
When \(r_i\) lies in a fixed compact subinterval strictly above
\(2\gamma\) within this neighborhood, the flux is negative
to leading order, giving
\(U_{\rm ax}(0)-U_d\ge c_3 E_0^2\) with \(c_3>0\).

If the limiting initial half-line is nonconstant, the mode
at the fixed cut is nonzero. Indeed an affine \(G\) bounded
on the infinite volume interval is constant. Then (13) dominates
the affine term. If the half-line is constant it has
\(r=2\gamma\coth(\gamma s)>2\gamma\) at every positive finite time
from the regular axis, and \(\delta\to0\). The positive affine
term now dominates the negative term in (13). These alternatives
prove (10), including the affine case.

## 5. Counting stationary points and horizontal sections

Fix one of the signs. For each sufficiently large pair
\(j_L,j_R\) of the parity and sum in (4), take \(0\le t\le2\pi\).
The last point of this chart is the first of the chart with
\(j_L+2,j_R-2\), whenever both are used. This follows from the
angle lifts and uniqueness as in section 3. Interiors of these
charts are disjoint by the uniqueness of the distant central
crossing. One can equally use any interval of length \(2\pi\).
The angle gives a regular parameter by (6). For a sufficiently
large fixed lower bound on \(\min(j_L,j_R)\), all these charts
lie in the interior range of the long-interval theorem by
\[
 \mathfrak r=(j_R-j_L)\pi/k+O(1).
\]
They lie on the distinguished circle by that theorem and the
path through intermediate ratios. The omitted parts are in the
two extremes of section 4 with sufficiently large fixed \(H\).
Indeed otherwise there would be a sequence with
\(a_n-|\mathfrak r|\to+\infty\) outside the charts. Such a sequence
has two long wings by the long-interval theorem, so the lift
with the chosen \(t\) range has both integers diverging and must
lie in the charts by the inverse argument of section 2.

There are \(n/2+O(1)\) charts. The two regimes
\[
 \begin{array}{ll}
 \text{(i)} & j_R-j_L\to+\infty,\quad j_L\to\infty,\\
 \text{(ii)}& j_L-j_R\to+\infty,\quad j_R\to\infty
 \end{array}
\]
correspond respectively to \(E_R/E_L\to0\) and \(E_L/E_R\to0\).
Any assertion proved for all sufficiently large indices in each
such sequential regime holds when the two indicated growing
integers exceed some common fixed bound. Otherwise a sequence
violating it would tend to that regime. For the count we may
thus take \(n/4+O(1)\) charts of each kind, with only a bounded
number of transition charts \(|j_R-j_L|\) bounded and possibly
a larger extreme region by increasing \(H\).

### Stationary points and cusps

In regime (i), divide \(dU_L/dt\) by \(C E_L^2\). In regime (ii)
divide it by \(C E_L E_R\). The respective limits in \(C^1\)
from (5)–(6) are
\[
          b'-\frac{2db}{1+b},\qquad
          b'+\frac{2db}{1-b},\qquad b=\rho\sin 2t .
\]
Each has exactly four simple zeros for \(0<t<2\pi\), and none
at the ends. Indeed there is no zero at a zero of \(\sin 2t\).
For \(x=2t\) the two root equations are
\[
       \cot x+\rho\cos x=d,\qquad
       \cot x-\rho\cos x=-d ,
\]
respectively. Between successive multiples of \(\pi\) the left
sides are strictly decreasing with negative derivative through the
whole real line since \(|\rho|<1\). The \(C^1\) convergence therefore
gives four simple stationary points in each such exact chart.

On the bounded number of transition charts the stationary count
is bounded. To see this pass to a subsequence with \(j_R-j_L\)
fixed, and divide \(dU_L/dt\) by \(C E_L(E_L+E_R)\).
The limit is analytic in \(t\) by (1), (5), (6). In fact
\(E_R/E_L\) has a finite positive limiting analytic function,
and the limit of the normalized derivative is
\[
 b'+2db\left(\frac{E_R}{(1-b)(E_L+E_R)}
                 -\frac{E_L}{(1+b)(E_L+E_R)}\right)
\]
with the ratios taken in that limit. Its value at zero is
\(2\rho\ne0\). Each of its finitely many zeros on the compact
interval has finite order. Convergence through that many
derivatives on a neighborhood gives a uniform bound on the
number of zeros there by Rolle's theorem. The same reasoning
bounds the number of hits of \(U_L=U_d\) on transition charts,
or one can apply Rolle's theorem directly to \(U_L\).

At every simple stationary point in these interior charts the
projection to \((U_L,U_R)\) has an ordinary cusp. In fact by (9)
its velocity is \(U_L'(1,-e^{-\mathfrak r})\). The determinant
of its second and third derivatives there is
\[
             2(U_L'')^2 e^{-\mathfrak r}\mathfrak r'\ne0
\]
by (6). To obtain the semicubical form, take the first coordinate
relative to its central value with sign chosen to have a minimum,
make it the parameter squared by taking the square root of its
analytic unit, and subtract the even part from the second
coordinate as an analytic function of the first. The odd part
starts with a nonzero cubic term by the determinant, so division
by a unit in the first coordinate completes the form.
Together with section 4 this proves the stationary and cusp counts.

### The two horizontal counts

For \(U_L=U_d\) the normalized residual in regime (i), divided
by \(C E_L^2\), tends in \(C^1\) to \(b\) by (5). Choose the angle
interval \([\pi/4,\,9\pi/4]\) to avoid endpoint roots. There
are four simple hits per chart. In regime (ii) division by
\(C E_L E_R\) gives the strictly positive limit \(1+b\).
Section 4 and the transition bound prove \(n+O(1)\) in all.

For any prescribed \(U_L\) the stationary count implies an upper
bound of \(2n+O(1)\) hits by Rolle's theorem. Indeed for each
sign the source consists of an open interval and a fixed finite
number of circles by the fixed-level stabilization theorem.
The stationary count excludes constant subarcs. For a matching
lower bound take \(U_L=U_d+c e_n^2\). In regime (ii)
\[
 \frac{U_L-U_d}{e_n^2}
   = C(1+b)\exp((\psi(\theta)+\psi(-\theta))/k)+o(1).
\]
This follows by summing the two phase equations. The limiting
factor is positive and \(\pi\)-periodic in \(t\). Its logarithmic
derivative is
\((b'+2db/(1-b))/(1+b)\), by (6). It has one nondegenerate
maximum and one nondegenerate minimum per period. Choose \(c\)
strictly between the two values, avoiding the value at \(t=0\).
Thus in regime (ii) there are four simple hits per chart with
\(0\le t\le 2\pi\). In regime (i) the term \(c e_n^2/E_L^2\)
tends to zero with its derivative, so the four hits near zeros of
\(b\) persist on the shifted intervals used above. Since the
two groups of charts are separated by an arbitrarily large
fixed gap in \(j_R-j_L\), there is no duplication from shifting
the angle interval. This gives \(2n+O(1)\) hits already on the
distinguished component. It completes all the counts.
