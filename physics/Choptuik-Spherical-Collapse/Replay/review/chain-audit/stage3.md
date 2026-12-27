# Stage 3 and the two local interfaces

**Audit finding.** I found no counterexample or open estimate in this
part of the argument, subject to the RT solution, the Stage 2 count
and growing-line inequalities and the stated arithmetic assumptions.
The local result is a germ in a fixed physical collar. The explicit
parameter theorem has its own induction in a fixed generator. Confusing
the two radii would leave a gap.

I read the analytic and numerical arguments in
[retention-independent](../retention-independent/README.md), compared
them to [the paper](../../paper/four_stage_audit/local.tex#L333), and
checked the input and output interfaces, including the
[early family argument](../escape-independent/window/README.md).
I also wrote the independent scalar checks below. The first uses the
Stage 3 slab coefficients, so it is a new propagation of those
coefficients. Their construction still requires the interval chart
and cell estimates. This review does not certify the remaining Stage 4
transport, trapping or global continuation.

## Scope and assumptions requiring care

* [H2 in the paper, lines 95–100](../../paper/four_stage_audit/paper.tex#L95)
  expressly includes the graph estimates for the local conclusion.
  A test of H2 taken literally would assume much of the desired result.
  The [new graph proof, lines 9–49](../retention-independent/graph.md#L9)
  supplies a separate argument. It can start with the Stage 2 count
  and line on \(H\) alone. The two gauge identities follow below
  using the background, so the mention of a previous gauge proof
  in [the spectral notes, lines 266–273](../spectral-independent/continuum.md#L266)
  creates no cycle. The physical, fixed-clock linear map is the extension
  of the smooth first variation. The nonlinear physical map uses one
  derivative of loss. No Fréchet derivative at equal \(C^2\) regularity
  or nonlinear \(H^1\) evolution is needed.
* [The rebuild driver, lines 15–20 and 36–66](../retention-independent/rebuild.py#L15)
  stages the earlier independent phase parser, high-source mesh
  implementation, spectral report, refined RT table and mode. It
  does not establish the earlier theorems in isolation. The two Stage 3
  resolutions also share code. The RT premise is linked separately by
  [the background comparison](../rt-independent/bridge.py). The test
  below rehashes the ten staged inputs and five outputs. The report
  equality checks are supplemented by the analytic comparisons here.
* The [one-turn result, lines 12–39](../retention-independent/return.md#L12)
  requires \(w_{\rm in}(0)=0\) on the core and the maximum of the sup
  norms through the stated order. The last derivative estimate requires
  a \(C^2\) input bound. The graph requires both section jets and
  an extended interval. The size of its neighborhood can depend on
  \(d\) and is existential even when \(d=10^{-50}\). Neither the
  \(4\cdot10^{-10}\) return radius nor the parameter window quantifies
  that neighborhood.

## Checks of the hand argument

**Moving labels and regularity.** In [graph.md, lines 53–139](../retention-independent/graph.md#L53),
substitution in the integral quotients cancels every power of \(1-x\)
at the axis. In particular \(Y=(1-x)\overline J\), with a positive
average in the real tube, and \(B=cG,\ K=cb,\ F=cb_y\).
Integrating the equation for \(U\) against \(J\) gives
\((\log\int e^U)'=F(0)-c+\nu\). Hence
\(\mathcal T\log J=c-\nu-F\) and \(\mathcal TY=cY-K\), including the
endpoint terms. This also checks the sign of the clock. The affine
map from the unit interval to the growing interval sends backward
feet, in unit coordinates, to a contraction fixing zero. Picard
iteration works in the continuous path norm at each fixed integer
regularity. Its neighborhood only has to persist for \(L+\epsilon\)
near the compact smooth reference. Arbitrary bounded \(C^1\) solutions
can be restarted locally with affine labels as in
[return.md, lines 41–67](../retention-independent/return.md#L41).

One subtlety in [graph.md, lines 245–253](../retention-independent/graph.md#L245)
is how to differentiate an event. Take the time derivative of the
**moving-label** solution and of its data differential in \(C^1\)
before inverting the chart. This is bounded by the equation and
the \(C^2\) data derivative of the fixed-time moving-label flow.
After a small shift of time and data the change in \(j\) is \(o(1)\)
in \(C^2\) and \(O(\|\Delta\|)\) in \(C^1\), where \(\Delta\) denotes
the combined increment. For the perturbed inverse coordinate \(X+\delta X\)
the mixed term
\(\delta j\circ(X+\delta X)-\delta j\circ X\) therefore costs
\(O(\|\delta j\|_{C^2}\|\delta X\|_{C^1})=o(\|\Delta\|)\)
in \(C^1\). The unmixed shift uses uniform continuity of the fixed
\(j''\). The same argument applies to inversion and slope scaling.
This reading avoids requiring a time derivative of the already
composed physical data differential in \(C^1\) at rough data.

**Recovering the metric.** The new graph treats waves. I checked
the additional physical reconstruction used at
[local.tex, lines 108–138](../../paper/four_stage_audit/local.tex#L108)
against [the center argument, lines 42–163](../../output/verification/reduced/continuum_proof.md#L42).
Here is a direct check of the last constraint. Write \(B=\bar g\)
in Bondi coordinates with \(u\) central proper time (called \(U\) in the global argument), \(p=\psi_r,\ l=\psi_u,\ a=(\log g)_u\),
\(D=(B_r+2rBp^2)/2\), \(E=\mathrm{Ric}-4d\psi\otimes d\psi\).
The base connection has
\(\Gamma^u_{uu}=a-D,\ \Gamma^r_{ur}=D,\ \Gamma^r_{rr}=2rp^2,\)
\(\Gamma^r_{uu}=(B_u-Ba)/2+BD\), others zero up to symmetry.
The angular equation reduces to \((rB)_r=g\), \(E_{rr}=0\),
and \(E_{ur}=D_r-a_r+2D/r-4lp=0\) by
\(a_r=4rpl_r,\ 2l_r=(Bp)_r+2(Bp-l)/r\).
The proportionality of the two-dimensional Ricci tensor to its
metric then gives
\[
 r(E_{uu}-BE_{ur})=B_u-Ba-4rl(l-Bp).
\]
After multiplication by \(r\), the radial derivative is
\(4rl[r(Bp)_r-2rl_r+2(Bp-l)]=0\). The axis limit is zero.
At \(C^1\) wave regularity, replace \(4rpl_r\) by
\((rBp^2)_r+(3B+rB_r)p^2-4pl\) to get the second metric time
derivative without taking a second time derivative of \(p\).
In the corrected time coordinate of that proof,
\(u_r=-1+r^2p(t,0)^2/3+o(r^2)\) cancels the quadratic mixed metric
term. The radial jets then give \(C^2\) Cartesian regularity at
interior axis points. The smooth initial vertex of the specific
family additionally uses the analytic majorant and parity at
[global.tex, lines 252–264](../../paper/four_stage_audit/global.tex#L252).
Its stronger hypothesis holds since the fixed analytic RT wave and
the trial with analytic gauge terms agree with the chosen data near
zero, before any cutoff.

**Spectrum, gauges and graph.** The identity
\(\mathcal T(J^2 u(Y))=(c-2\nu)J^2 u(Y)+c J^2(L_su)(Y)\)
follows by cancellation of the two occurrences of \(b_y\).
The source in [graph.md, lines 142–202](../retention-independent/graph.md#L142)
gains a derivative because \(yv_y=u-2v\), and the derivative of
\(I=\delta(b_y/y)\) only occurs with a factor \(y\). Thus the
Duhamel remainder maps \(C^i\) to \(C^{i+1}\). Starting with
\(H\hookrightarrow C^0\) and applying \((z-W)^{-1}\) along a Jordan
chain lifts the full outer subspace to both stronger levels.
No \(H\)-control of a pointwise derivative is used.

Varying the selected ray at unit radius moves its endpoint by
\(\rho^{-1}\), and keeping the new clock fixed adds the duration
correction \(\rho^{-1}-1\). This recovers the gauge eigenvectors
\(a\) and \(v_b+a\), with distinct eigenvalues \(1,\rho^{-1}\).
The gauge jet determinant \(2a(0)f'(0)>12027.68\) and the growing
coefficient \(\eta=\Lambda D\) with \(|\eta-1|<1.12\cdot10^{-15}\)
give the independent columns of the launch equation. The quotient by
\(a\) removes precisely the phase line. The kernel of the optical
quotient adds the fixed-curve tangent and endpoint-fixing relabellings.
On \(u=h'-h'(0)\) relabellings act by \(u(\rho x)\), strictly contracting
in the positive-order derivative norm. The triangular Riesz projections
at the three isolated outer values have rank one each
([graph.md, lines 266–323](../retention-independent/graph.md#L266)).

For the collar kernel, the vanishing core jets make the sup norm
of two derivatives equivalent to the full norm. Two derivatives of a
smooth Volterra integral cost \(O(\delta)\) on a strip of width
\(\delta\), because the boundary terms use at most one derivative.
Iterating [inequality (4), lines 325–382](../retention-independent/graph.md#L325)
on widths \(\Delta,\rho\Delta,\ldots\) gives spectral radius at most
\(\rho^2\), regardless of the finite prefactor. The sequence inverse
in [lines 384–424](../retention-independent/graph.md#L384) has kernel
sums \(1/(.95-.925)=40\) and \(1/(1-.95)=20\). The center tail is
therefore controlled despite its multiplier one. The expanding cone
comparison excludes escape followed by reentry under the assumption
that **every** sample remains in the tube. Restriction intertwines
the projections and is injective on the expanding plane. This gives
compatibility of the weak core and strong collar graphs as germs.
[Lines 468–595](../retention-independent/graph.md#L468) use the weak
graph to solve for generator and wave amplitude, then use the strong
one for convergence. The intermediate ray \(a_c\) is available by the
strict collar margins. Comparing on this ray avoids losing data at an
optical restriction. In the [converse, lines 597–675](../retention-independent/graph.md#L597)
the contraction of the backward feet selects one generator. Normalized
log-label derivatives remain \(O(\delta)\) since the composition
factor is bounded by \(\max(\|p_n'\|,\|p_n'\|^2+\|p_n''\|)<1\).
This handles unbounded cumulative phase shift without summing
individual arrival errors.

## Numerical boundaries and the explicit family

* [axis.py, lines 77–177](../retention-independent/axis.py#L77)
  uses the cone trace at \(+1\) and the opposite trace in the interior
  pullback. The nonconstant log-Jacobian modes use the exact derivative
  identity and the mean uses direct radial moments. The two grid endpoints
  are treated as closed, including ambiguous contacts. The signed reflection
  covers the arrival window past \(T\). [Lines 180–257](../retention-independent/axis.py#L180)
  use exact trial jets and the RT Cauchy charge before division by the
  axis slope or speed. I checked the signed trial jets independently.
* In [return_bounds.py, lines 42–178](../retention-independent/return_bounds.py#L42)
  the radial averages use the old and updated mean as a hull.
  The singular \(Q\) is skipped on the first cell. The entire lower
  triangle in that cell and its transpose lie in its first square, whose
  symmetric norm is bounded by the original row squares. The centered
  mixed term is an integral of \(L(z)(d(z)-\bar d(z))\) with the
  **running** average at \(z\). That agrees with integration by parts
  in [algebra.md, lines 247–272](../retention-independent/algebra.md#L247).
  The subtraction in [return_bounds.py, lines 252–254](../retention-independent/return_bounds.py#L252)
  is valid since the unit constant gives Rayleigh value \(b(0)-1\)
  for the symmetric part. The negative spectrum consumes at least
  its square from the Hilbert–Schmidt budget. The optional curvature
  estimate only feeds the fifth row.
* On the actual family, [positive.tex, lines 5–39](../../paper/four_stage_audit/positive.tex#L5)
  gives \(w_p=f+pZ\) throughout the whole graph collar and uses the
  prescribed generator, duration \(T\) and one reversal per step.
  The qualitative \(c^2\) smallness condition in
  [causal_proof.md, lines 79–86](../../output/verification/reduced/causal_proof.md#L79)
  cannot be imported into the quantitative proof. It is explicitly
  superseded by [window_taper.md, lines 6–20](../../output/verification/reduced/window_taper.md#L6)
  and [edge.py, lines 141–208](../escape-independent/boundary/edge.py#L141)
  using \(4\cdot10^{-86},4\cdot10^{-54}\) as value and derivative
  prices. Thus the older restriction is absent here.
* In [window/README.md, lines 269–356](../escape-independent/window/README.md#L269),
  \(Z=W_1+(c_b-c_a)a-c_b(v_b+a)\), which makes the transient estimate
  use precisely the two gauge multipliers. The inner projection power
  bound from Stage 2 is essential for this quantitative step. The
  local graph alone supplies no such bound. I checked the slope
  comparison in [close_window.py, lines 54–123](../escape-independent/window/close_window.py#L54)
  against the grouped slope identity and the full-turn gain
  \(e^T\|\phi'\|^3<3.1\). The latter follows by integrating
  \(3b_y-2=1-3(1-b_y)\) on the physical characteristic.
  The \(H\)-to-sup gain is 105 in the weighted norm, so the initial
  discrepancy price is \(105(1.85\cdot10^{-17})<1.95\cdot10^{-15}\).
  At the extreme parameters the index-43 clearances exceed
  \(1.55\cdot10^{-9}\) and \(2.93\cdot10^{-7}\) respectively.
  The lower scaled departures exceed .21966 and .23963 and the
  upper endpoints are exactly 22 and 24. Repeating the sixteen
  rational reset inequalities with the actual lower multiplier
  endpoint gives \(E_{n-5}<.007338\) subject to the stated forcing,
  response and early seed estimates.

## Alternative scalar propagation

For a nonnegative, lower triangular slab matrix \(B\) with duration
already included, use \(m=2^{22}\) and
\[
 e^B\ \le_{\rm entrywise}\ (I-B/m)^{-m}.
\]
Indeed the coefficient on \(B^j/j!\) on the right is
\(\prod_{i=0}^{j-1}(1+i/m)\ge1\). Convergence holds because every
diagonal entry of \(B/m\) is below one. Round upward on the \(2^{-160}\)
lattice, solve the triangular system by substitution and square
22 times. All entries are nonnegative. The upper solution bounds
every intermediate time. This check uses no call to the order-14
Taylor implementation of [propagate.py](../retention-independent/propagate.py).
The new results at \(4\cdot10^{-10}\) are

| Slabs, stop excluded | Wave error below | Slope above | Timing error below |
|---|---:|---:|---:|
| 1441–3490 | .001203 | 15.51149 | .000038768 |
| 1441–3595 | .001977 | 15.45100 | .000063972 |

The short timing bound is inside the .0001 extension. The long
interval covers both endpoint signs and excludes exit from the .002
wave tube. Its \(C^2\) row is below 27.030 when the initial second
derivative has the same budget. Decimal displays from this Python
check are diagnostic only. The comparisons use fractions and
integers. Run both checks with `python3 -B -S review/chain-audit/section.py` from the repository root.

[The checks](section.py) also recompute the two trial jets from the mode coefficients, the orientation allowance, the endpoint slacks and the sixteen reset inequalities.
