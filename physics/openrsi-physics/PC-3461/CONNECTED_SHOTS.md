# A complete small-level fiber at order one

Use ordered axes, \(\Lambda=-1,\ c=1\), and the angular parameter
\(K\). The order is the number of interior
zeros of \(W=G'''/G\). An affine solution is included only at its
own resonance and only where indicated. A detached component is
one whose closure misses the affine solutions.

## Results

There exists \(\delta>0\) such that, at **every** \(0<K<\delta\),
the complete order-one fiber with its two resonances adjoined is
one circle. Removing the resonances gives one open interval of
each sign. Reflection preserves each interval, reverses its ends
and has exactly one fixed point on it. Projection to \(K\) on
the additional sheet is regular throughout this strip.

This proves the positive-sign entry left open by the
[previous small-level count](SMALL_K_COUNTS.md). In particular
every putative detached component of either sign at order one
is compact in the open angular range. The [full angular diagram](research/detached/positive_orders/README.md)
now excludes such components by a separate argument.

There are also conclusions for **every** order. Consider the
limiting problem at \(K=0\) with two C axes. At a C axis all
three functions \(Q,G,P\) vanish simply, with \(L=P/G\) extending
to a positive finite value. At either axis in
unit inward slope the nonzero jets and angular ratio are
\[
    p=G_y(0)>0,\qquad D=G_{yy}(0)+2p>0,\qquad
    \lambda=D/(2p)=L(0),\qquad L=P/G.
\]
Here \(y\) is the inward volume coordinate for the jet formulas.
For every \(n\ge1\) and **each** \(0<\lambda_L\le 1/4\), there
is exactly one ordered C–C match of order \(n\). Its left sign
is positive. Each such point is regular with local coordinates
\((\lambda_L,K)\) on the matched surface. This entire part of
the C–C boundary lifts to attached solutions. The reflected
statement holds at the other axis. At order one these two parts
cover the whole boundary problem.

These results use an interval certificate and analytic arguments
outside Lean. The bound on \(\delta\) is existential. The
uniqueness in the preceding paragraph concerns **two C axes**.
Other endpoint types can contribute to the positive problem.

## 1. Why one endpoint is sufficient at order one

Work on \([a,b]\) at \(K=0\) with two C ends, in the intrinsic
volume coordinate of [the interlacing proof](SIMPLE_ENDS.md).
Write
\[
 R=Q_x,\quad d=\tfrac12 Q(\log L)_x,\quad
 z=Q(L-1)+Rd+d^2,\qquad
 Y=L^{-1/2},\quad E=G\sqrt L .
\]
Here \(Y\) is a new auxiliary function. We have \(d_x=1-L\),
\(z_x=6Gd\) and
\[
 Q(\log G)_x=(R-x)/3-d,\qquad
 6QG=3Q+(R-x)(2R+x)/3-z.
\]
The useful identities are
\[
 \boxed{\quad \frac{Y_{xx}}{Y}=\frac{z}{Q^2}
                   =-3\frac{E_{xx}}{E}.\quad}                    \tag{1}
\]
Indeed \(Q(\log Y)_x=-d\) and \(Q(\log E)_x=(R-x)/3\).
Differentiate and use the energy identity above.

At order one the sign is positive and \(z>0\) throughout the
open interval by [strict interlacing](SIMPLE_ENDS.md). Thus
\(Y\) is strictly convex and \(E\) strictly concave. The endpoints
of \(E\) vanish. Both endpoint values of \(Y\) exceed one,
and \(\int_a^b Y^{-2}=b-a\) by integrating \(d_x=1-L\).
Put \(m=\min Y\), \(M=\max Y\). The minimum is interior.
On either side of it, bound \(Y\) above by the chord between
its end values on that segment. The average reciprocal square
of a positive affine function with endpoint values \(u,v\)
is \(1/(uv)\). Adding the two estimates, strictly by convexity,
gives \(mM>1\).

Let \(s\) maximize \(E\), let \(B\) be the affine interpolant
of the endpoint values of \(Y\), and let \(\mathcal H\) be the positive
Dirichlet Green kernel of \(-\partial_x^2\) on \([a,b]\).
The functions are smooth at the axes, with \(Y>0\) there.
By (1),
\[
 3 E(s)=\int_a^b \mathcal H(s,x)\frac{E(x)}{Y(x)}Y_{xx}(x)\,dx
     \le \frac{E(s)}m\big(B(s)-Y(s)\big).
\]
Consequently \(3\le(M-m)/m<M^2-1\). Strict convexity puts
the maximum at an endpoint, so
\[
                  \min(\lambda_L,\lambda_R)<1/4.                \tag{2}
\]
This estimate does not assume reflection symmetry. The
[exact checks](verify_connected_shots.py) cover (1) and the
chord integral.

## 2. A transverse portion of the C–C boundary at every order

Fix the left slope to be one. Use \(\beta=k_R/k_L\), so the
intrinsic endpoints are \(-2,2\beta\). The analytic matching
residual in [the C–C construction, §1](DETACHED_CONNECTIVITY.md)
is locally \(F(K,p,\lambda_L)=0\).

**Certificate.** On every C–C match with
\(0<\lambda_L\le1/4\) the following hold.
\[
              F_p(0,p,\lambda_L)\ne0,\qquad
              \beta\ge\frac{1}{2(\exp(90)-1)}.                 \tag{3}
\]

We apply the [finite two-axis tests, §§1–5](SIMPLE_RAYS.md)
to a different set of left data. Here are the details needed
for the change of domain.

* All equations past the initial cut are the same \(J=0\)
  equations. The right end is C. The upper bound \(G<1\)
  and the unit-slope jet estimate
  \(3p/16+D/48\le1\) hold by the
  [simple-end maximum test](SIMPLE_ENDS.md) and the
  [quarter-interval computation](TAIL_FACES.md). The interval
  has length \(2+2\beta>2\). All inequalities used for the
  forward exclusions, the vertex, the three gates and the
  terminal test require only these bounds, positivity, the
  equations and the C condition on the right. In particular
  the increasing-product test for positive logarithmic velocity
  uses the subsequent zero of that velocity, which exists
  since \(G^3L\) has a triple zero at the right end.
* Use pair 4 of the common
  [axis series](verify_tail_faces.cpp) with
  \(g=0,\ P_0=r=p,\ D_0=r\theta,\ \theta=2\lambda_L\).
  Thus the initial \(G_x=p,\ G_{xx}=p(\theta-2)\) are
  exactly the C jets. In `convert` the intrinsic translation
  is \(-2\). The parameter rectangle
  \([0,8]\times[0,1/2]\) contains all the required data.
  Only positive \(r,\theta\) are used in deducing the
  theorem. The derivative in `fromJet` is the derivative in
  \(p\) with \(\lambda_L\) fixed. Near \(\theta=0\) the
  removable estimate is valid by the
  [vertex identities, §4](TAIL_FACES.md), since \(L=0\)
  on the pure \(p\) jet at any fixed sufficiently early cut.
  No affine division is needed since \(\lambda_L\ne1\).
* A tangent at a match with \(F_p=0\) would pass all
  necessary right-cap tests, including the tangent bound in
  [§2 of the terminal proof](SIMPLE_RAYS.md). The certificate
  excludes each starting box either by a necessary condition
  on the reference shot or by a necessary condition on that
  tangent. Its gates and vertex exits are checked by the same
  binary. This proves the first part of (3).

For the second part there is additional information in the
finite integration. Use the time \(dt=\sqrt{2/Q}\,dx\) and set
\[
         X=x/\sqrt{2Q},\qquad \mathcal R=Q_x/(2\sqrt{2Q}).
\]
Then \(X'=1/2-\mathcal R X\), with prime denoting \(d/dt\).
The initial cut lies at most \(1/2\) from the left axis, so
is before \(x=-1\). In `Check::start` the transfer to the
second chart requires \(X>0\). Every actual match must reach
this transfer, possibly after one visit to the vertex block.
Indeed before transfer only reference exclusions and vertex
entrance can stop the early integration successfully.
`EdgeTask` disables another such entrance. Each of the two
early integrations uses at most 140 advances of size at most
\(1/4\) before transfer or entrance. Repartitioning enclosures
does not advance time. In the
[vertex block](TAIL_FACES.md#vertex) one has \(\mathcal R>0\)
and \(|X|=|2\mathcal R-p_{\rm vel}-H/2|<5\) by the displayed
eigenmatrix there. Here \(p_{\rm vel},H\) are the velocities
of \(\log(G^3L),\log L\) in \(t\). Thus while \(X\le0\) in that
block one has \(X'\ge1/2\). At most ten time units there
precede the crossing. It follows that
\[
                \int_{-1}^{0}\sqrt{2/Q}\,dx\le80 .
\]
Taylor expansion from the right end with \(Q_{xx}\le4\) gives,
for \(x\le0\), \(Q\le\beta(2\beta-x)+2(2\beta-x)^2
\le(5/2)(2\beta-x)^2\). Therefore
\[
       (2/\sqrt5)\log((1+2\beta)/(2\beta))\le80 .
\]
This gives the second claim of (3). In particular arbitrarily
long passages **after** the crossing do not affect this bound.

## 3. Counting the boundary solutions

Fix \(n\ge1\). C–C matches with \(\lambda_L\le1/4\) have
positive left sign by interlacing. For this sign the
[compactness and two ends theorem](DETACHED_CONNECTIVITY.md#2-compactness-and-the-two-ends-of-the-zero-set)
gives compactness on bounded intervals of \(\log\beta\). It
also supplies a unique end at \(\beta\to\infty\), along which
\(\lambda_L\to0\). The other possible loss of compactness,
\(\beta\to0\), has just been excluded by (3) in the entire
region.

It follows that projection to \(\lambda_L\) is proper over
\((0,1/4]\), and is locally a diffeomorphism by (3). In particular
the number of roots is finite and constant there, including at
\(1/4\) by the one-sided version. Near zero there is exactly
one. Indeed every sequence with \(\lambda_L\to0\) must go out
the unique end at \(\beta\to\infty\). On its sufficiently late
tail, \(\log\beta\) is a smooth coordinate and
\(d\lambda_L/d\log\beta\) is never zero by (3), giving strict
monotonicity. This proves the asserted count.

Every point on this graph lifts to attached positive solutions.
To see this, follow a compact segment in \(\lambda_L\) from
the chosen point to a small positive value on the large-ratio
end. By the [local matching charts](DETACHED_CONNECTIVITY.md#1-the-cc-zero-set)
and (3) this segment has a collar parametrized by
\((\lambda_L,K)\), with genuine positive matches for small
\(K>0\). Choose the terminating point so that \(\log\beta\)
is strictly above the threshold of
[the large-ratio theorem](SLOPE_ARCS.md). Its lifts still satisfy
that strict bound and are attached at their own \(K\). Thus the
whole segment of lifts connects to a resonance at fixed \(K\).
In particular any *sequence* at fixed order tending to a point
of the graph is eventually attached, by local uniqueness.

At order one the inward mode is positive at both axes of a
C–C match. The closed portions parametrized by
\(\lambda_L\in(0,1/4]\) and \(\lambda_R\in(0,1/4]\) exhaust
the C–C space by (2). Each is connected and transversality
holds at every point. There is one component because both
portions meet the two-ended component and there are no other
points. It is a smooth line. Reflection swaps its ends, hence
has exactly one fixed point. In fact there is a coordinate on
the quotient given by
\(\lambda_{\min}=\min(\lambda_L,\lambda_R)\). To see this,
orient the line from the end with \(\lambda_L\to0\) toward the
end with \(\lambda_R\to0\). The left chart is an initial segment,
and \(\lambda_L\) increases on it. The right chart is a terminal
segment and \(\lambda_R\) decreases there. They overlap around the
fixed point, and the two values can agree only there by the
one-root assertion and reflection. Thus \(\lambda_{\min}\)
increases to the fixed point, then decreases.

## 4. The full positive order-one fiber near zero

We can now apply the proof of
[the exact small-level diagram](SMALL_K_COUNTS.md#exact-small-level-diagram)
to the missing positive sign. Here are the details of exhaustion.
Include the affine endpoints of the positive-sign locus.
If there were arbitrarily small positive levels with a singular
point of the projection on that sheet or with a point disconnected
from both resonances at its level, take a sequence of those points.
Use [compactness at zero](ADS_COMPONENTS.md).

* With a degenerating slope, the
  [large-ratio chart](SLOPE_ARCS.md#2-the-complete-set-in-the-region-of-large-ratio)
  has \(K=\Omega^2\epsilon^2(1-\rho^2)\), a regular level for
  \(\epsilon>0,\ |\rho|<1\). All these points are on paths
  between the two resonances.
* With comparable slopes the exceptional limit with interior
  \(L=0\) has negative sign at this order and so cannot occur.
  In the remaining cases at least one end is C. If the other
  end is A, use the [finite-end graph](SIMPLE_RAYS.md) oriented
  from A, which has coordinates \((P_0/g,K)\), and follow its
  collar at fixed \(K\) to the perturbed resonance. This uses the
  divided chart at the affine point. B is excluded since it has
  negative sign and reflection preserves sign at this order.
* Two C ends are covered by §§1–3 from at least one side.
  Those collars give regular projection and connection to a
  resonance at the same level.

This excludes the violating sequence. At small positive levels
the signed fiber with endpoints included is therefore a compact
regular one-manifold. Its two resonances are joined by
[fixed-level continuation](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant).
Every point connects to one of them, so it is a closed interval.
The previously proved negative interval has the same two endpoints.
Their union is a circle. The involution on each interval exchanges
the two resonances, thus has exactly one interior fixed point.

On compact substrips the projection is proper by positive-level
compactness and gives a product by lifting the unit vector in
\(K\) tangent to the resonance boundaries. This proves signed
connectivity over the small positive strip. A detached component
must stay above that strip. It also stays away from \(32/729\)
by the [order ceiling](lean/OrderCeiling.lean). Compactness then
follows as in [the preceding compact-component argument](SMALL_K_COUNTS.md#lens-quotients-and-possible-detached-components).
At fixed lens order the same count as for the negative interval
applies separately to the positive interval, by simultaneous
inversion of the unit label under reflection.

## 5. A uniform exclusion along the C edge

Use the [direction triangle](RAY_BOUNDARY.md) with coordinates
proportional to \((g,p,D)\). There is a relative neighborhood
of the closed edge segment
\[
              g=0,\quad p>0,\quad 0\le D/p\le1/2
\]
in which every positive solution of every order is attached
and projection to \(K\) is regular on the additional sheet.

Indeed for unbounded orders and at the pure \(p\) vertex this
already follows from the uniform ray-boundary results. A violating
sequence would therefore have a subsequence of one fixed order
limiting to a point with \(p,D>0\) and \(K\to0\).
Any degenerating slope is covered by the large-ratio charts.
For comparable slopes the left endpoint is C. A right endpoint
of type A or B is covered by the finite-end graphs after reflection.
For two C ends, §3 applies. This proves the neighborhood assertion.
It leaves the rest of the C edge and the positive interior to be
analyzed separately.

## 6. Arithmetic and replay

Run in the project directory with Python, SymPy and a C++20 compiler.
Use assertions and strict binary64 arithmetic. The argument of the
compiled program is the worker count, from 1 through 32.

~~~sh
python3 -B verify_face_identities.py
python3 -B verify_simple_rays.py
python3 -B verify_connected_shots.py
clang++ -std=c++20 -O3 -ffp-model=strict -fno-fast-math -ffp-contract=off -Wall -Wextra -Werror -pthread verify_connected_shots.cpp -o /tmp/pc3461-cc
/tmp/pc3461-cc 16
~~~

The [driver](verify_connected_shots.cpp) includes the original
[finite-axis verifier](verify_simple_rays.cpp) with its main
function renamed. The interval arithmetic, flow enclosure,
acceptance criteria, arithmetic error allowances and bisection
checks are unchanged from
[the earlier arithmetic proof](SIMPLE_RAYS.md#7-arithmetic-and-replay).
They assume IEEE binary64 round-to-nearest, gradual underflow,
no extra evaluation precision, no fast math and no fused contraction.
The worker checks the rounding mode and subnormal arithmetic.
A task that exhausts a subdivision or step budget without
certification cannot produce success for the run.

Each of the 232 axis tasks starts with the entire radial
interval \([0,8]\). The dyadic angular intervals cover
\([0,1/2]\) with exact endpoint assertions. The six gate tasks
cover both orientations in each of the three tests. The 129 exit
tasks check both exit faces of the vertex with reentry disabled.
Each task stores an independent success flag and the program
requires all 367 flags. The Python checks concern algebra and
auxiliary estimates. They do not replace the interval computation.

The strict replay on 12 December 2026 used arm64 and Apple Clang
21.0.0 with 16 workers. The three symbolic checks passed and the
C++ run exited with status 0. Its
[output](connected_shots_replay.txt) records 1,014,606 gate boxes,
838 accepted vertex exit boxes, 1,113,960 axis boxes visited,
556,864 propagated, 114,096 direct tangent tests, 380 vertex
entrances and 963,562,268 trial steps. The counts describe the
replay. Success depends on coverage and the interval tests.

The interval proof used the following SHA-256 source digests.

~~~text
5808efcd9f904ff79720db3e94004e6ba01153c043397bd889858fe1ab6e25fe  verify_connected_shots.cpp
00037f1f2841b9d29fe9f493c7cbc5f2f3a03eb63440d4cdfe43664998f3e33d  verify_simple_rays.cpp
cf1d497c3b6946efc0f17b41dfcac74381a6ef5e319d40f9beea1b621efa73b3  verify_tail_faces.cpp
~~~
