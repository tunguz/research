# The spacelike family on a closed parameter interval

**16 December 2026. Conditional computer-assisted proof, unrefereed.**
[Join checker](spacelike_window.py) · [Record](spacelike_window.json) ·
[Tests](../../../tests/test_reduced_spacelike_window.py) · [Reproduction](replay.md)

## Statement

There is a smooth one-parameter family of complete, one-ended,
initially untrapped, asymptotically flat spherical Einstein–massless-scalar
data with regular center on \(\mathbb R^3\). On the outgoing cone
from that center take the exact rising RT wave plus \(pZ\) through the
collar of width \(10^{-50}\), with the [specified compact continuation](window_taper.md).
In units of the initial generator radius \(R_0\), the maximal globally
hyperbolic developments have the following outcomes. The interval
includes the original target \([-10^{-90},10^{-90}]\) and extends it
to the indicated endpoints.

| Parameter | Outcome |
|---|---|
| \(-3.39\cdot10^{-90}\le p<0\) | Future causal geodesic completeness. Every point can send a signal to infinity. The scalar disperses and the Bondi mass tends to zero. |
| \(p=0\) | Unbounded central curvature at finite central proper time. Every earlier outgoing cone escapes. The Bondi time from the vertex to the limiting cut is finite. |
| \(0<p\le3.11\cdot10^{-90}\) | A strictly trapped sphere, a black-hole region with event horizon and future-complete null infinity. The final Bondi mass obeys the bounds below. |

For the entire positive interval,
\[
 \boxed{.0219\,p^\gamma<M_f/R_0<559000\,p^\gamma},
 \qquad
 .37396071601257403408<\gamma=T/\log\mu<.37396071601257412325 .
\]
Thus \(\log(M_f/R_0)/\log p\to\gamma\). These are comparison
constants. They make no assertion about a periodic prefactor or its
derivatives. Within the displayed family \(p=0\) is the unique common
boundary of dispersion and collapse. Local transversality to the
physical graph follows separately by the [section argument](section_proof.md).
There is no claim about the size of the graph chart.

## 1. A common family and an exact choice of index

Use the [normalization of the two-sided comparison](threshold_proof.md).
The parameter is the coefficient of the projected physical direction
on the **initial cone**. Transport to spacelike data does not change
it. The enlarged interval \(|p|\le 4\,10^{-90}\) is used only for the
initial data and spacelike construction. The new [taper estimate](window_taper.md)
reconstructs the polynomial direction and the two gauge coefficients.
It replaces an ineffective smallness condition at the narrow join.
On that larger interval the initial Bondi mass is below \(.1522R_0\)
and \(|r\psi|<.035R_0\) on the tail \(r\ge e^5R_0\).

Let \(\mu\) be the signed half-return's growing multiplier,
\(\eta\) the growing functional on the physical tangent, and
\(t_j=\eta p\mu^j\). Use the verified enclosures
\[
 |\mu-100.15346556405219474910905|\le5.50\,10^{-14},\qquad
 |\eta-1|\le e=2.32\,10^{-15}.
\]
For \(p\ne0\) choose the first \(n\) for which
\(|t_n|\ge U_\pm\) with \(U_+=.0003322,\ U_-=.0003624\).
This is a choice of reference index before constructing a nonlinear
orbit. With \(\mu_-,\mu_+\) the enclosing endpoints, exact rational
arithmetic gives
\[
 (1+e)10^{-90}\mu_+^{43}<.000107<U_+<U_-<.0106
 <(1-e)10^{-90}\mu_-^{44}.
\]
This proves the original symmetric window. To extend it, the same
exact calculation bounds the slack left at the preceding echo.
For \(P_+=3.11\cdot10^{-90},\ P_-=3.39\cdot10^{-90}\) it gives
\[
 U_+-(1+e)P_+\mu_+^{43}>1.55\cdot10^{-9},\qquad
 U_--(1+e)P_-\mu_+^{43}>2.93\cdot10^{-7}.
\]
The lower bounds at echo 44 only increase at these endpoints.
Thus \(n\ge44\) on the larger punctured interval and \(n=44\)
at both outer endpoints. The different endpoints come from the two
different certified launch ranges. They are sufficient bounds with
no claim of optimality. For each sign
\(U_\pm/\mu\le u=|t_{n-1}|<U_\pm\).
For \(\epsilon=.0000151\) this implies
\[
 u/\epsilon\in[7/32,22]\quad(+),\qquad
 u/\epsilon\in[15/64,24]\quad(-).
\]
At a change of \(n\), equality is included by minimality.
This argument covers all real parameters down to zero without
enumerating a finite depth or sampling phases.

## 2. Which implications become quantitative?

The [characteristic proof](threshold_proof.md) already checks the two
finite phase covers and the critical solution. Its assertion that
a sufficiently small interval exists cannot supply a numerical endpoint.
Here are the additional steps in logical order.

1. The [unit source comparison](window_exterior.md#1-a-source-estimate-for-the-early-trajectory)
   applies on the full signed ray tube. For zero initial error and
   unit forcing in both equations it bounds the two swept errors
   by 162 and 198. This estimate is independent of the actual orbit.
2. The [early trajectory proof](window_core.md) uses the optical
   resolvent on \(|z|=.9\) and a short forcing interval to bound the
   true-phase complementary powers. It separates the linear error
   of the section direction before bounding the nonlinear remainder.
   For every \(n\ge44\) it gives regularity through \(j=n-21\),
   weighted errors from RT below \(3\,10^{-43}\) at every preceding
   section including \(j\), and error below \(5\,10^{10}|t_j|^2\)
   from the exact constant and linear terms plus the quadratic template.
   All earlier returns stay inside the signed comparison tube.
3. The [finite transfer](window_exterior.md) starts with the weaker
   bounds \(10^{-20}\) and \(1.3\,10^{11}|t_j|^2\). It obtains the
   required coefficient below .015 at \(n-5\), then checks the
   individual launch budgets for all 47 positive and 14 negative
   groups. It checks every repeated prior on the negative side and
   the three physical edge errors through the positive launch
   \(i=n-4\). All changes of coordinates preserve the incoming ray
   through the initial sphere and its physical radius.
4. On the negative side the preceding trace matches the 516-strip
   input to the [dispersion comparison](negative_exterior.md).
   Apply the [signed core proof](negative_core.md) on its 112 closed
   weak-cut cells. The exterior bound .35 and inner bound .1087528
   hold on the same cut. The decay proof and [geodesic argument](causal_proof.md)
   apply with the original cone, including its tail. At \(p=0\)
   use the [critical argument](causal_proof.md#2-an-independent-check-on-the-entire-critical-edge)
   directly. No normalized remainder or index is needed there.
5. On the positive side apply the [finite wave](wave_proof.md) and
   [trapping proof](trapping_proof.md). The same 863 stopping leaves
   give the lower coefficient .0219. The [revised exterior proof](window_mass.md)
   starts at \(i=n-4\) for every \(n\ge44\). A full-period travel
   estimate and a narrower moving integration region remove the
   previous restriction \(n\ge96\). This proves complete null infinity
   and the upper mass coefficient 559000. The [older suspended
   mass floor](../audit/annulus/README.md) is unused.
6. The [spacelike realization](spacelike_proof.md) starts the
   [infinite quadrant](spacelike_end.md) at \(1024R_0\).
   The family has \(0\le M_{\rm ADM}-M_B(0)<10^{-6}R_0\) for the
   indicated choice of past trace. An embedding into the maximal
   Cauchy development and the converse radial exhaustion identify
   its entire future after the prescribed cone. The added earlier
   cones escape. The geodesic argument covers curves that stay in
   the added region. Neither the normalization nor \(M_f\) changes.

## 3. Dependencies and limits

The explicit interval here uses the [inner spectral count and gains](continuum_spectral.md)
to control the decay of the linear mismatch. The earlier qualitative
mass proof needed only separation from the growing line. This
quantitative route needs no numerical stable-manifold radius or
nonlinear Stage 3 theorem. The initial collar time used in the
spacelike construction is common but existential. Its size has no
role in the parameter bound.

The computation shares the verified RT reference, signed proposals,
kernel estimates and finite phase certificates from the reduced
proof. The new calculations reconstruct the missing estimates without
using the constants of the [historical window argument](../../../plan/centre_cone/bondi_stage4_window_audit.md)
as certified input. The checker compares the common records, clocks,
signs, reset errors, covers and mass units. The [replay](replay.md)
distinguishes renewed calculations from authenticated earlier reports.

The result is conditional on the [arithmetic model](machine_kernel.md),
the analytic proofs linked above, and smooth Einstein–scalar Cauchy
existence and geometric uniqueness with maximality as in
[Ringström, §§2 and 10](https://people.kth.se/~hansr/mghd.pdf).
The checks do not formalize those arguments. No generality in the
choice of incoming radiation, classification beyond this family,
or extension through the critical singularity follows.
