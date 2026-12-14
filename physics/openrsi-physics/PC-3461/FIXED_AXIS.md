# Prescribing the two values at one rotation axis

For the [negative-Λ problem](SOLUTION.md) mark the left axis and
normalize \(\Lambda=-1,\ c=1,\ Q_x(0)=1\). Prescribe just
\[
                 g=G(0),\qquad p=P(0).
\]
Vary the angular constant \(K\) only. This fixes two of the three
[shooting data](UNIFORM_SHOT.md). The [ray problem](ADS_RAY_LIMITS.md)
instead fixes \(p/g\) and \(K/(gp^2)\), allowing both axis values
to vary. Order here counts the interior zeros of \(W=G_{xxx}/G\).
A completed order includes the affine resonances of that order.

Two later refinements concern different cuts.
[The axis parity argument](AXIS_PARITY.md) proves attachment
on an explicit strip of \((g,p/g)\) and gives an exact fixed-\(g\)
diagram near \(g=1\) for each order. [The derivative calculation](ANGULAR_SECTIONS.md)
proves uniqueness in each of ten local boxes and determines
the signs of the three shooting derivatives there.

## Results

1. **Every fixed positive pair** admits only finitely many angular
   constants per completed order. The bound for fixed order is uniform
   when \(g,p\) are bounded below by a positive number. In particular,
   even allowing every order, the list at one pair is at most countable.
2. On the open set
   \[
     \mathcal W=\{g,p>0:\ g^2p>4/81,\quad 6g+p/g<4\}                 \tag{1}
   \]
   each fixed pair has **one and the same positive odd number** of
   solutions at every sufficiently high order. They are non-affine
   and simple in the angular parameter in the local matching test
   below. The list consists of a finite remainder and finitely many
   sequences with explicit exponential rates. The number per order is
   bounded uniformly over all orders on every compact subset of (1).
   The completed orders have no gaps, and §7 determines the eventual
   sign directly from the axis values.
3. Near each pair \((m,2m(1-m))\) with \(1/3<m<1/2\), there is
   **exactly one** completed solution per sufficiently high order,
   uniformly on a neighborhood. These solutions are analytic graphs
   of \(K\) over the two axis values and increase strictly in \(K\)
   with order. At the central pair their limit is
   \(8m^3(1-m)^2(1-2m)\). The order threshold here is existential.
4. There is a concrete two-dimensional range where we can start at
   **order zero**. Every pair in
   \[
     |g-7/20|\le10^{-7},\qquad 0\le p-2g(1-g)\le10^{-7}           \tag{2}
   \]
   gives a non-affine solution at **every** order. For each such pair
   the greatest allowed \(K\) at each order increases strictly with
   order. All these solutions have \(W(0)>0\). In particular for
   \(g=7/20,\ p=91/200\) the greatest constants increase to
   \(0.04347525\) and there is only one constant per order eventually.

Thus even the same two axis values can give countably infinitely many
distinct local geometries, each admitting all the compatible lens
quotients. Here we use [the geometric classification](GLOBAL_VERIFICATION.md).
Different values of \(K\) survive forgetting the marking. Fixing \(g,p\)
does not fix the entire jet, since \(G_{xx}(0)\) varies. We do not
infer uniqueness at low orders from these statements.

## 1. Finiteness down to zero

Write \(K_*=32/729\). At fixed order \(n\), restrict first to \(g,p\ge
\delta>0\). The slopes at the two ends are uniformly comparable.
Indeed otherwise, after normalizing to a fixed interval and passing to
a subsequence, a slope tends to zero and the
[degeneration alternatives](ADS_PASSAGE.md#1-the-two-sides-of-the-long-region)
apply. At the degenerating axis at most one of \(g,p,K/(2gp)\)
has a positive limit. At the opposite axis the limiting \(G\) is
zero. Neither can be our marked end.

On this comparable-slope set the
[restricted analytic description](ADS_COMPONENTS.md#3-finite-topology-all-the-way-to-zero-with-comparable-slopes)
includes the entire range \(0<K<K_*\), both jets and the completed
mode. Project to \((g,p,K)\). In every \(K\)-line the resulting
definable set is a finite union of intervals and points, with a common
bound on their number by cell decomposition.

No nontrivial interval occurs. The completed order is closed at
interior \(K\) by [fixed-order compactness](COMPACTNESS.md). Near
every point on it the exact equation on the line is the real analytic
\(I(g,p,K)=n+1\) from [the single shooting test](UNIFORM_SHOT.md),
even at a resonance. An interior endpoint of an interval would extend
by the identity theorem. But the full interval is impossible by the
[compact search](UNIFORM_SHOT.md#5-a-compact-exact-search-on-a-positive-band).
Indeed the closed representation on \(K\ge K_*/2\) is compact
and excludes \(K_*\), even without using the sharp order maxima.
This proves claim 1. The affine profiles outside the completed
orders add at most one further constant, since the affine equation is
\[
 K=K_{\rm aff}=4gp(1-g)(p-g),\qquad
 \lambda:=G_{xx}(0)=\frac{K-K_{\rm aff}}{2gp}.                   \tag{3}
\]
Each triple yields at most one ordered geometry before quotienting.

## 2. Locating the high orders

Put
\[
 k(m)=8m^3(1-m)^2(1-2m),\quad B(m)=2m^3(1-m),\qquad
 k(m(K))=K,\quad 1/3<m(K)<1/2 .
\]
Here \(k\) is strictly decreasing, \(B\) strictly increasing,
\(B(1/3)=4/81,\ B(1/2)=1/8\). Write
\(U=\log(G^2P),\ U_0(K)=\log B(m(K))\).
The [energy and convexity bounds](EFFECTIVE_BAND.md#1-one-interval-containing-almost-all-zeros)
give
\[
 U\le U_0(K),\qquad U_{xx}\le0,\qquad
 U_x(0)=6g+p/g+K/(gp^2)-4.                                    \tag{4}
\]
The last identity uses the unit slope.

On a compact subset of (1), high-order solutions all lie in a
single compact angular band strictly inside \((0,K_*)\). The upper
bound follows from \(U(0)=\log(g^2p)\le U_0(K)\). For the lower
bound, \(g^2p<g^3(4-6g)\le1/8\), with uniform strict margin.
For small \(K\), (4) gives \(U_x(0)<0\) uniformly. Then
\(U\le U(0)\) stays uniformly below \(U_0(K)\), impossible at high
order by [effective passage](EFFECTIVE_BAND.md), even if \(K\to0\).

At the first axis only a half-line tending to the positive equilibrium
\(E_+\) can occur in a limit as \(n\to\infty\). Indeed in the
[long-interval alternatives](FIXED_K_TAIL.md#one-long-side-or-two)
both a reversed long side and two long sides would give the first
axis of the affine double-end shot, with
\[
           g^2p=(1-2m)^2(1-m)^2<4/81 .
\]
In the remaining case (5) of that proof gives
\[
 \log(k_R/k_L)=(n+1)d(K)+O(1),\qquad
 d(K)=\pi\gamma/\omega,\quad
 \gamma=\sqrt{3m(K)-1},\quad \omega=\sqrt{25-35m(K)}/2 .
\]
Here \(k_L,k_R\) are the inward slopes, and the estimate uses the
actual \(K\) of the solution. It holds uniformly on compact subsets
of (1). Otherwise select a violating sequence and take a convergent
subsequence of the initial pairs and angular constants as above.

We may therefore take one sufficiently wide positive extreme in
[the band matching theorem](TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme).
In neighborhoods covering the compact set of limiting triples, for
all large \(n\) the exact tests, with \(A=(\log g,\log p)\), are
\[
  F_n(K,A)=\Phi(K,A)+e^{-(n+1)d(K)}c_n(K,A)=0,\qquad
  c_n\longrightarrow c_\infty>0\quad\text{in } C^1 .             \tag{5}
\]
Every zero in these neighborhoods gives a completed profile.
All high-order hits lie in them. The limit test \(\Phi\) measures
the signed difference of the incoming \(U_s\) from its stable
graph at a late finite time \(s_0\), where \(dx/ds=\sqrt Q\).

## 3. Isolating the limits and counting the sequences

Here are details ensuring finite multiplicity even when the pair
varies. Call a \(K\) stable at \(A\) if its regular shot tends to
\(E_+\). For a fixed pair in (1), stable values form a compact
subset of the open angular interval. They satisfy \(U_x\ge0\)
and \(U\le U_0(K)\), since \(x\to\infty,\ U\to U_0(K)\) and
\(U_{xx}\le0\). Thus (4) bounds them away from both ends.
The [cap trichotomy](ADS_REFLECTION.md#1-a-trichotomy-in-the-whole-cap-strip)
gives closedness, since escape and a simple cap are open and the
double end is excluded by (1).

Near any stable value the stable set is exactly the zero set of a
local analytic stable graph test, as in
[the half-line construction](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n).
To check the local converse, take a sufficiently late fixed cut
on the given shot. Nearby stable shots must stay inside the small
equilibrium neighborhood thereafter. Otherwise their first exits
tend to infinite times by finite-time continuity. Translate these
exits to time zero and pass to a limit on the negative half-line
in the closed small neighborhood. At each translated time, \(U\)
is squeezed between its value at any earlier fixed time on the
original limiting shot and \(U_0\). Hence \(U\equiv U_0\).
The energy equations give zero velocities and \(G=m\), leaving
\(r_s=2\gamma^2-r^2/2\) for \(r=Q_x/\sqrt Q\). Only \(r=2\gamma\)
stays near \(2\gamma\) for every negative time. This contradicts
the exit. Bounded forward solutions in the neighborhood lie on
the analytic graph by its integral construction. This proves
the converse, also for the constant upper shot.

An accumulation of stable \(K\)'s on the fixed line would force
an interval of stable points by analyticity, which would continue
by the same argument at each endpoint. Compactness forbids this.
Thus at each limiting triple some finite derivative
\(\partial_K^j\Phi\) is nonzero, \(j\ge1\), with the pair fixed.

This also bounds the number of roots uniformly on compact subsets
of (1). In (5), \(F_n\to\Phi\) in every fixed finite derivative
order on smaller boxes. To spell out the upgrade from \(C^1\),
the [band estimates](TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme)
give bounded holomorphic extensions on fixed neighborhoods for
the phase error as a function of the bounded length correction
and \(K,A\), and for the remaining integral factors. Cauchy
estimates bound all fixed derivatives on smaller neighborhoods.
The derivative of the corrected phase in the length variable
tends to 1, so implicit differentiation bounds the derivatives
of the length correction of each fixed order by induction.
This bounds the corresponding derivatives of \(c_n\).
The differentiated exponential tends uniformly to zero even
with its polynomial factors in \(n\). Shrink each product box so
\(\partial_K^j F_n\) is bounded away from zero there for large
\(n\). Each vertical line in that box has at most \(j\) hits by
Rolle's theorem. Take a finite cover of the limit set. Section 1
handles the finitely many earlier orders.

For the pointwise count, fix the pair. At each limiting \(K_0\)
of its own high-order solutions write
\(\Phi(K,A)=b(K-K_0)^j+O((K-K_0)^{j+1})\), \(b\ne0\).
Each real root \(\rho\) of \(b\rho^j=-c_\infty(K_0,A)\) contributes
exactly one solution per sufficiently large order, with
\[
 K^{(n)}=K_0+\rho e^{-(n+1)d(K_0)/j}
              +o(e^{-(n+1)d(K_0)/j}).                         \tag{6}
\]
Indeed all nearby roots first satisfy \(|K-K_0|=O(e^{-cn})\)
for some \(c>0\) by (5). Hence the exponential in (5) divided
by its value at \(K_0\) tends to 1, and the rescaled displacement
in (6) stays bounded. On bounded rescaled intervals the divided
equation converges in \(C^1\) to \(b\rho^j+c_\infty(K_0,A)=0\).
Its real roots are simple, proving completeness and simplicity.
The finitely many limiting values exhaust the high orders by
compactness. Equation (3) gives at most one possible affine
constant, and a fixed affine solution resonates at at most one
order by the divided angle. Thus all hits eventually are non-affine.

## 4. Where there is one graph

Fix \(m_0\in(1/3,1/2)\), \(g=m_0,\ p=2g(1-g)\) and
\(K_c=k(m_0)\). This pair belongs to (1). Every complete solution
there has \(K<K_c\). Indeed (4) gives the weak inequality and at
equality the unique germ is \(G=g,\ P=p,\ Q=x+\gamma^2 x^2\)
with no second axis. At \(K<K_c\),
\(U_x(0)=(K-K_c)/(gp^2)<0\). If pairs approach this central
pair and orders tend to infinity, necessarily \(K\to K_c\).
Any strictly lower limit gives \(U\le U(0)\) with a fixed gap
below \(U_0(K)\), contradicting effective passage again.

The constant upper shot is in the matching neighborhood (5).
Indeed the [positive-ratio affine resonances](TAIL_STABILIZATION.md#3-the-exact-tests-near-the-extreme)
at fixed \(K_c\) have this incoming limit. They exist at every
large order by [resonance comparison](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant).
The reversed or two-sided alternatives are excluded by the positive
ratio and by the impossibility of two inward positive affine slopes.
An affine incoming limit at \(E_+\) is bounded on an infinite
volume interval, hence constant.

At this shot use the unscaled signed test of §2. With \(q=\sqrt Q\)
and \(h=-\log P/2\), the identity
\[
  (U_s/q)_s=-(U_s^2/4+3h_s^2)/q
\]
has zero linearized right hand side. The stable graph for \(U_s\)
vanishes at zero mode for all nearby \(r,K\), with zero first
derivatives in the mode there. Indeed a nonzero first variation
of \(U_s\) on this background grows proportionally to \(q\) and
cannot be stable. Thus
\[
 d\Phi=q(s_0)\left((6g-2)\,d\log(g^2p)+\frac{dK}{gp^2}\right).  \tag{7}
\]
This is also obtained by differentiating the last expression
in (4), as in [the constant-shot calculation](ADS_SPHERE.md#5-which-side-and-how-to-cut-off-d).
In particular \(\Phi_K>0\).

Take a small product box with \(\Phi_K>0\) and opposite signs at
its two angular faces. By (5) there is one simple root
\(K^{(n)}(g,p)\) for every large order and every nearby pair.
No other roots occur after shrinking the pair neighborhood and
increasing the order threshold. Otherwise there would be roots
outside the box with pairs tending to the center and orders
tending to infinity, contrary to the forced limit above.
The graphs tend in \(C^1\) to the simple analytic root
\(K_\infty(g,p)\) of \(\Phi=0\). Both partial derivatives of the
limit in \(g,p\) are negative by (7), as are those of the graphs
after shrinking once more. Uniformly on a smaller closed neighborhood,
\[
 K_\infty-K^{(n)}
 \sim \frac{c_\infty(K_\infty,A)}{\Phi_K(K_\infty,A)}
                  e^{-(n+1)d(K_\infty)} .                     \tag{8}
\]
This follows from the mean value theorem and the uniform exponential
first bound as in §3. The ratio of consecutive gaps tends uniformly
to \(e^{-d(K_\infty)}<1\). This proves strict increase and claim 3.

## 5. Why the count is odd

The set (1) is connected. The possible \(g\)'s satisfy
\(g^3(4-6g)>4/81\), a single interval, and the vertical sections
are intervals between two continuous graphs. Join any given pair
to a central pair inside a connected open subset with compact
closure in (1). For each sufficiently high order the completed
solution surface over this open subset is smooth without boundary,
by §2 and [the band theorem](TAIL_BANDS.md). Choose the angular
band slightly larger so that its boundary misses all those hits.
Projection to the pair is proper by fixed-order compactness on
that closed band.

Both chosen pairs are regular values by §§3–4 for all sufficiently
high orders, allowing an empty inverse image provisionally.
The mod-two degree of this proper map is the same at both.
Equivalently, take a smooth joining path perturbed transversely
with endpoints fixed. Its inverse image as a fiber product is a
compact one-manifold with the two fibers as boundary, so their
cardinalities have the same parity. The central fiber has one
point. This proves claim 2, without assuming global injectivity
or regularity over the joining path.

## 6. Starting at order zero

For (2) put \(a_0=p-2g(1-g)\) and use the closed interval
\[
          K_{\rm aff}-gp/4\ \le K\le K_{\rm aff}.               \tag{9}
\]
It lies strictly inside the angular range. The
[interval certificate](SHOT_EXAMPLES.md#the-order-zero-test)
places the lower endpoint, \(\lambda=-1/8\), in the open
singular-cap set with zero interior mode zeros. It therefore
belongs to every lower alternative \(L_n\) in
[the nodal separation theorem](NODAL_DOMAINS.md#2-two-open-sets-for-each-order).
At the upper endpoint \(G=g+a_0x,\ Q=x+(3g-1)x^2+a_0x^3\).
If \(a_0>0\) this shot escapes, and for \(a_0=0\) its divided
mode has arbitrarily many zeros by the positive limiting potential.
Thus this endpoint is in every upper alternative \(H_n\).
Use the unsigned version of the open partition at the affine
endpoint. All interior shots have \(W(0)=-10\lambda/3>0\).

For each \(n\), the complement of \(L_n\cup H_n\) in (9) is
precisely the completed order-\(n\) set there. Connectedness
makes it nonempty and compactness gives a greatest root. This
root lies in \(L_{n+1}\), forcing an order-\((n+1)\) root
strictly to its right. No solution is missed above (9), since
\(g^2p\ge B(g)\) gives \(K\le k(g)\le K_{\rm aff}\) by (4)
and the affine endpoint is impossible. These are therefore
the greatest roots on the full line. This proves claim 4.

[FixedAxis.lean](lean/FixedAxis.lean) verifies the separation,
greatest-root and strict-increase deductions from the explicit
open-set hypotheses. The [symbolic checks](uniform_shot.py) verify the
central linearization in (7), the angular identities and the
sign comparison in §7. The verification of the nodal alternatives
for this ODE, the interval certificate, the band arguments and
the degree computation above remain outside Lean. These results leave the numerical
cutoff for eventual uniqueness, the general enumeration outside
(1) and the detached-component question open.

## 7. Which sign occurs and why the orders have no gaps

On \(\mathcal W\) there is a unique \(m_B\in(1/3,1/2)\) with
\(B(m_B)=g^2p\). For **every** fixed pair there, the completed
orders form a final segment of the nonnegative integers. Their
greatest angular constants strictly increase. To see this, choose
\(k(m_B)<K'<K_*\). Then \(U(0)>U_0(K')\), so the convexity
bound \(D\ge2\gamma^2(U-U_0)\) and \((QU_x)_x=D\) give
\(U_x>0\) throughout. Indeed \(Q U_x\) starts at zero and
strictly increases. A finite opposite cap is impossible since
\(U_x\) is nonincreasing and \(Q\) would tend to zero. A stable
limit or double end is also impossible by \(U>U_0\). Thus the
shot escapes and belongs to every upper alternative. Every
order-\(n\) solution belongs to \(L_{n+1}\) and lies below \(K'\)
by (4). Apply the open partition on the interval from the greatest
such root to \(K'\), using the divided mode through the affine
value. This gives a strictly larger root at order \(n+1\).
Finiteness and existence of some order follow from §§1–5.

There is also a sign rule with no limiting graph to evaluate. Put
\(a_0=p-2g(1-g)\).

* If \(a_0\ge0\), **all** complete profiles at the pair have
  \(W(0)>0\). Indeed \(g<2/3\), so \(B(g)\le B(m_B)\)
  implies \(g\le m_B\). At fixed \(B=g^2p\), the expression
  \(K_{\rm aff}=4B(1-g)(B/g^3-1)\) decreases strictly up to
  \(g=m_B\), since both factors are positive and decreasing.
  Hence \(K\le k(m_B)\le K_{\rm aff}\), with joint equality
  impossible by the constant upper shot.
* If \(a_0<0\), **all sufficiently high orders** at the fixed
  pair have \(W(0)<0\). Indeed stable limits satisfy
  \(K\ge K_L=gp^2(4-6g-p/g)\) by (4), whereas
  \(K_{\rm aff}-K_L=p(p+2g)a_0<0\). Use (3) and
  \(W(0)=-10\lambda/3\).

In particular the symmetric box \(|g-7/20|, |a_0|\le10^{-7}\)
of [the lower test](SHOT_EXAMPLES.md#the-order-zero-test) lies
inside (1) and has every **completed** order, by taking \(K'\)
as above. On its negative-\(a_0\) half at most one order per pair
can be lost on discarding affine resonances.

### A local transition curve at each high order

Near any central pair from §4, set \(p_c(g)=2g(1-g)\).
For every sufficiently high \(n\) there is one analytic curve
\(p=p_n(g)\) of affine resonances in a common neighborhood.
The completed profile has \(W(0)>0\) above it and \(W(0)<0\)
below. These curves are strictly ordered,
\(p_n(g)<p_{n+1}(g)<p_c(g)\), and
\[
 p_c(g)-p_n(g)\sim
 \frac{k(g)-K^{(n)}(g,p_c(g))}
      {\partial_p(K_{\rm aff}-K_\infty)(g,p_c(g))}.
\]
Indeed the derivative in the denominator is positive by (7)
and \(\partial_p K_{\rm aff}=4g(1-g)(2p-g)>0\) there.
The difference \(K_{\rm aff}-K_\infty\) vanishes on \(p_c\).
The uniform \(C^1\) convergence and strict increase from §4,
followed by the mean value theorem, prove all assertions.
This describes the sign changes when first-axis data are varied.
The full transition diagram at fixed angular constant is a
different problem.
