# Exact angular and slope counts from order 197

**Extension.** Both tables below also hold down to
\(K_n\exp(-10^{-5}b^2)\) by [the wider angular theorem](THRESHOLD_OVERLAP.md)
and [directional curvature at the slope extrema](OVERLAP_SLOPE.md).
The proof below retains the original smaller interval.

Use ordered axes, \(\Lambda=-1,\ c=1\). Work at **one order** \(n\ge197\)
at a time. Use \(b,K_n,\Gamma,s,Z\) from the
[phase chart](PHASE_CHART.md), setting \(l=n+3\) for either parity.
Define
\[
  K_{\rm lo}(n)=K_n\exp(-10^{-12}b^2),\qquad
  \mathfrak r=\log(k_R/k_L),\qquad
  k_L=Q_x(-1),\quad k_R=-Q_x(1).
\]
The endpoints below are for these normalized profiles before
quotienting by reflection. \(M_n\) denotes the supremum on the
non-affine locus. For even \(n\) it is \(K_n\), and for odd \(n\)
it is given by [the convergent formula](PHASE_CHART.md#7-computing-the-maximum-to-arbitrary-accuracy).

## Counts at a fixed angular constant

Over \(K\ge K_{\rm lo}(n)\) there is one closed disk with the
resonances included. There is just one critical point, a nondegenerate
maximum. Here are the non-affine fibers, with signs taken at the
first axis.

| Condition | Fiber at this order |
|---|---|
| \(K_{\rm lo}(n)\le K<K_n\) | Two open arcs, one per sign |
| \(K=K_n,\ n\) even | Empty |
| \(K=K_n,\ n\) odd | One open arc, negative |
| \(K_n<K<M_n,\ n\) odd | One circle, negative |
| \(K=M_n,\ n\) odd | One point, negative |
| \(K>M_n\) | Empty |

Every one of these non-affine profiles is in the component of its
sign whose closure meets Kerr. The proof is local in the angular
range, with global control of all profiles at those levels. It
leaves open components confined to lower angular levels.

Indeed [shifted confinement](ODD_BELOW.md) and
[the capture estimates](PHASE_BELOW.md) put every such profile,
including affine resonances, strictly inside the parameter disk
of radius \(r_*=0.000029\). The [chart construction](PHASE_CHART.md)
and strict Hessian estimate work at either parity as detailed in
the capture argument. The boundary of the parameter disk is below
\(K_{\rm lo}(n)\) by this same exhaustion. Thus each level below
the maximum in the indicated range completes to one strictly
convex oval, by radial projection about the maximizer. Below
\(K_n\) there are two distinct affine points by the
[monotonicity of the resonant family](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant).
At either the two signs are exchanged along the oval, since the
fixed-level tangent is transverse to the affine locus. Each arc
ends at both resonances. For odd orders at and above \(K_n\) use
[the global maximum argument](PHASE_CHART.md#6-global-maximum-and-topology).

## Counts when the slope ratio is also prescribed

Each nontrivial completed oval has two nondegenerate extrema of
\(\mathfrak r\), with values \(-r_{\max}\) and \(r_{\max}>0\).
At \(K<K_n\), let \(r_a\) be the positive log ratio on its affine
points. Then \(0<r_a<r_{\max}\). Put \(S=-1\) at odd orders,
and \(S=-\operatorname{sgn}\mathfrak r\) at even orders.
The following counts omit the affine points.

| Condition for \(K_{\rm lo}(n)\le K<K_n\) | Number | Signs |
|---|---:|---|
| \(\lvert\mathfrak r\rvert<r_a\) | 2 | opposite |
| \(\lvert\mathfrak r\rvert=r_a\) | 1 | \(S\) |
| \(r_a<\lvert\mathfrak r\rvert<r_{\max}\) | 2 | both \(S\) |
| \(\lvert\mathfrak r\rvert=r_{\max}\) | 1 | \(S\) |
| \(\lvert\mathfrak r\rvert>r_{\max}\) | 0 | |

At odd orders and \(K_n\le K<M_n\), there are two negative
profiles in the open ratio interval, one at each end and none
outside. Delete one at \((K,\mathfrak r)=(K_n,0)\), the seed.
At the odd maximum the only ratio is zero. The extrema in this
description are characterized intrinsically on the unique oval.

Once the extrema assertion is proved, these counts follow from
[the transverse sign formula and its counting argument](AFFINE_SIGN.md#5-exact-signed-counts-throughout-the-upper-strip).
At a nonzero affine ratio the derivative of \(K\) in the transverse
amplitude at fixed ratio is nonzero with sign \(S\). Hence the
ratio is regular there on the oval. Moving past the affine ratio
toward the extremum gives the sign \(S\) on the branch crossing
the affine point. The two branches meet at the extremum and there
are no further affine points on that side. This gives the table
including equality.

## Curvature estimate for the log ratio

We prove the missing extrema assertion. On the complex ball of
radius \(R_0=0.005\), integrate \(Q_{xx}=6G-2\) using both zeros.
Writing \(x=x(X)\), this gives
\[
 k_{R,L}/(2b)=1-(1-b)(T\pm I),\qquad
 T=\langle t E(F)\rangle,\quad I=\langle xt E(F)\rangle .
\]
The formula provides the analytic extension from real parameters.
The chart bounds give \(|T|\le6R_0^2\),
\(\|t-1\|_2\le0.74R_0\), and \(\|t\|_\infty\le1.02\).
Integrating \(t-1\) from both ends and averaging the absolute
bounds gives \(\|x-X\|_\infty\le0.74R_0\). Thus
\(\|xt-X\|_2\le1.5R_0\), and using
\(\|F\|_2\le1.2R_0\) and \(\langle XF\rangle=s/\sqrt3\),
\[
 |I-s/\sqrt3|\le1.81R_0^2 .
\]
Here the exponential remainder costs at most
\(1.03b\cdot1.0001\cdot1.2^2 R_0^2/2\).
Both normalized slopes differ from 1 by less than \(0.62R_0\).
Expanding the two logarithms consequently gives
\[
 \left|\mathfrak r+2(1-b)s/\sqrt3\right|\le4.1R_0^2 .
\]
The left side vanishes to second order since \(T\) cancels in
the difference of the linear terms and \(DI(0)=Ds/\sqrt3\).

Applying Cauchy on every unit real line through points of the
small disk yields
\[
 \|D^2\mathfrak r\|\le8.2 R_0^2/(R_0-r_*)^2<9,\qquad
 \|\nabla\mathfrak r\|\ge2(1-b)/\sqrt3-9r_*>1.15 .
\]
Here and below, real Hessian norms follow from their quadratic
forms by symmetry. In exactly the same way (2) of the chart gives
\(\|D^2\Gamma\|\le140 R_0^2/(R_0-r_*)^2<143\).
The gradient vanishes at the angular maximum inside the disk,
so \(\|\nabla\Gamma\|\le 286r_*<0.009\).

Orient the oval counterclockwise by arclength. Its outward
normal is \(-\nabla\Gamma/\|\nabla\Gamma\|\), and its curvature
is at least \(0.95/\|\nabla\Gamma\|\) by strict concavity.
The angle of the normal therefore increases faster than \(100\)
per unit arclength. The angle of \(\nabla\mathfrak r\) varies
at speed at most \(9/1.15<8\). Over one turn the outward
normal turns once by strict convexity, while the second field
has winding zero since it is nonvanishing throughout the disk.
Their angle difference increases strictly through one full turn.
Thus alignment and anti-alignment each occur once and transversely.
These give precisely the two nondegenerate critical points.
Reflection negates \(\mathfrak r\), completing the proof.

The [rational checks](verify_phase_chart.py) include these constants.
The geometric reasoning is outside Lean.
