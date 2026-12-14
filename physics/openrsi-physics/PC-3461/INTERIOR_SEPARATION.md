# A uniform test for attachment and for regularity of the angular projection

Use ordered axes, \(\Lambda=-1,\ c=1\), on \([0,1]\). Write
\[
 W=G'''/G,\qquad k_L=Q'(0),\quad k_R=-Q'(1),\qquad
       M_W=\max\{k_L^3|W(0)|, k_R^3|W(1)|\}.
\]
Both terms are invariant under positive affine coordinate changes
with the corresponding quadratic rescaling of \(Q\). Use
\(d_G=\int_0^1|G-G_{\rm aff}|\,dx\), where the affine comparison
has the same slopes. Call a non-affine solution **attached** if
its component in the ordered non-affine locus has Kerr in its
closure at positive \(K\). Call the projection **regular** at a
non-affine profile when locally the solution space is a smooth
surface on which \(K\) is a submersion.

**Fixed order.** For every \(n\) there is \(b_n^*>0\) such that
every non-affine solution of order \(n\) satisfying
\[
            \min\{|W(0)|,|W(1)|,d_G\}<b_n^*                      \tag{1}
\]
is attached and the projection is regular there. In particular
**every point** of every detached component satisfies
\[
            K/K_{\rm aff}\le(1+2(b_n^*)^2)^{-3}
\]
by [the quantitative angular inequality](INTERIOR_ENDS.md).
This covers components escaping to \(K=0\) too.

**Subsequent result.** The [all-angle theorem](FULL_PROJECTION.md#uniform-separation-at-all-orders)
now gives a single positive threshold in (1) for attachment at
every order. The proof gives no explicit value.

**All orders together.** There exists \(b>0\), independent of
\(n,K\), such that **every non-affine solution with \(M_W<b\)
is attached**. Its projection is regular, except possibly at
the unique maxima of the high odd orders. In fact for all
sufficiently large orders, every detached profile and every
non-affine critical point other than such a maximum has a
strictly smaller-slope axis, and at that axis
\[
       k_{\rm small}^3 |W_{\rm small}|\ge b,\qquad
             |W_{\rm small}|\ge c e^{c' n}                       \tag{2}
\]
for some \(c,c'>0\) independent of the order.

These are existential bounds, with no numerical values supplied
for the cutoffs. The second result uses the prior small-\(K\)
interval calculation and the high-order analytic theorems. The
first is independent of those high-order inputs. The arguments
are outside Lean. They leave open whether any detached profiles
occur outside the excluded ranges.

## 1. The two terminal affine profiles at a fixed order

The compactness argument of
[the end analysis, §§2–3](INTERIOR_ENDS.md#2-what-happens-when-an-end-slope-degenerates)
through identification of the terminal affine profile uses no
Jacobi fields. In particular if the left side of (1) tends to
zero at fixed order, neither slope can tend to zero, and a
subsequence converges smoothly in \(Q,G,W\) to an affine profile.
The normalized modes converge as well. At positive limiting
\(K\) the limit is a regular order-\(n\) resonance. At limiting
\(K=0\) the two possibilities are reflections of each other.
Place the vanishing end at zero, so \(G_*(x)=h x,\ h>0\) and
\(Q_*\) has simple ends. We show that in this last case the
nearby non-affine profiles lie in a chart with coordinates
\((K,\epsilon)\) where \(\epsilon\) is the mode amplitude.
This also gives a path to Kerr **at the same \(K\)**.

For the chart use \(s=2x-1\) and the integral construction of
[the bifurcation theorem, §§2–3](BIFURCATION.md#2-exact-integral-formulation).
The limiting affine profile is at tilt \(t_n<1\), with
\[
 G=(1-b_n(t))/3+t b_n(t)s,\qquad
 b_n(t)=10/(3E_n(t)),\qquad (1+3t_n)b_n(t_n)=1.
\]
That construction applies at the terminal point **before**
requiring positivity. All its denominators involve the end factors
of \(Q\), \(\int Q^3\), or strictly positive parameters there.
In particular the unknown normalized mode \(w\) is used with
\(G_{sss}=\epsilon G w\), with no division by \(G\).
The limiting regular eigenvalue is simple since the ends of
\(Q_*\) are simple. The kernel test in the implicit-function
argument still gives
\[
 (\mathcal H_t-E_n)\delta w
       =-10\delta b\,w/(3b^2),\qquad \delta w(-1)=0 .
\]
Testing against the mode and using simplicity gives \(\delta b=0\)
and \(\delta w=0\), hence the analytic chart in \((t,\epsilon)\).
The convergence of the normalized modes ensures coverage of
the approaching profiles by implicit uniqueness. For positive
profiles \(\epsilon=W(0)/8\) in our unit interval convention.

The value \(d=G(0)\) in unit interval coordinates can replace
\(t\). Indeed on \(\epsilon=0\) its derivative at the terminal
point is
\[
      -b_n(t_n)-(1+3t_n)b_n'(t_n)/3<0 .
\]
The nonnegative derivative of \(b_n\) follows from the
[spectral comparison](BIFURCATION.md#4-the-admissible-part-of-each-curve)
and its analyticity through this point, by the same implicit
argument on \(\epsilon=0\). In particular \(d>0\) is a full
half-neighborhood in the new chart.

To check positivity there, return to \(x\in[0,1]\). The scalar chart for \(Q,G,w\) varies smoothly in every finite
derivative norm. We reconstruct \(P\) only on the positive side,
without assuming its convergence at the vanishing axis. Thus \(Q\)
keeps its positive interior and simple ends, and \(G'>h/2\).
Use the smooth polynomial expression
\[
 \Gamma=2G^2(1-G)+Q'GG'+QGG''-Q(G')^2 .
\]
It has limit \(h^2x^2\), and the
[endpoint calculation](INTERIOR_ENDS.md#4-control-of-the-moment-at-the-vanishing-axis)
gives
\[
 \Gamma(0)=dp,\qquad \Gamma'(0)=2d(G'(0)+k_L G''(0)),
 \qquad p=k_LG'(0)+2d(1-d) .
\]
Here \(p\to k_{L,*} h>0\). On a sufficiently small chart
\(\Gamma''>h^2\) on the whole interval and \(\Gamma'(0)>0\)
for \(d>0\), so \(P=\Gamma/G>0\). The
[scalar reconstruction](SOLUTION.md#the-equations-and-conventions)
and jet formula then give
\[
      K=2dpD,\qquad D=k_L^2G''(0)+2(1-d)(p-d) .
\]
Since \(D\to2k_{L,*}h>0\), this expression extends analytically
and its derivative in \(d\) at the terminal point is strictly
positive. Therefore a rectangle
\(0<K<\delta,\ |\epsilon|<\delta\) is covered by positive profiles
after shrinking. The mode count persists by smooth convergence.
Every point of that rectangle off \(\epsilon=0\) reaches Kerr
in closure by varying \(\epsilon\) alone. The projection is regular.

## 2. Regular affine limits

At a positive limiting \(K\), the
[local classification](BIFURCATION.md#1-the-statement)
places every nearby non-affine profile on the additional smooth
sheet, with its two sides attached at \(\epsilon=0\).
Away from zero tilt the derivative of \(K\) along the resonance
curve [is nonzero](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant).
At zero tilt and odd order the
[amplitude derivative is nonzero](AFFINE_SIGN.md). At zero tilt
and even order the [negative definite Hessian](EVEN_ORDERS.md)
makes the homogeneous critical point isolated on the sheet.
Thus every sufficiently near non-affine point is regular for
the projection. This contradicts any sequence violating the
fixed-order claim.

For later use the same proof excludes a sequence of detached
or nonregular solutions at bounded orders with \(M_W\to0\).
Indeed at least one slope stays bounded below by
[the end classification](ADS_COMPONENTS.md#2-the-possible-limits)
and [positive-strip compactness](COMPACTNESS.md).
The corresponding unscaled mode tends to zero, so (1) applies
after fixing an order and axis on a subsequence.

## 3. Uniformity for unbounded orders

We specify which high-order results are needed. Choose a closed
band \(J=[K_1,K_2]\subset(0,32/729)\) with \(K_1\) in the
[uniform small positive strip](TAIL_FACES.md) and \(K_2\) in the
[upper disk strip](NEAR_EXTREMAL.md), both strictly inside.
For all sufficiently large orders, below this band every
profile belongs to the single circle with the two affine
resonances included, and projection is regular. Above the band
all profiles are attached and the only critical point of
the order surface is its unique maximum, affine for even orders.
On the band use the
[decomposition into two extremes and two rectangles](TAIL_BANDS.md#3-total-smoothness-and-topology).
On the rectangles \(K\) and the log slope ratio are coordinates.
Each rectangle reaches an end level, hence consists of attached
profiles. Consequently any sequence relevant to (2) must, after
reflection if necessary, lie in the positive extreme, where
\[
 \log(k_R/k_L)=(n+1)d(K)+O(1),\qquad \min_J d>0 .
\]
Each solution has simple axes. As the smaller slope tends to
zero we use the initial data in unit-slope normalization there.

Here are the precise local inputs of the
[uniform analytic test](TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme).
The left initial log pairs \(A=(\log g,\log p)\) are in common
compact boxes, with \(g=G(0),\ p=P(0)\). Their limiting data
give regular left half-lines tending to \(E_+\) in the
unit-slope normalization. In the common open matching charts
the exact profiles, including affine resonances, are the roots
\[
       \Phi(K,A)+e^{-(n+1)d(K)} c_n(K,A)=0 ,
\]
with \(c_n\) bounded in \(C^1\). These charts apply on neighborhoods
of the compact limit set, also slightly across the artificial
cuts. Every root there gives a true order-\(n\) profile.
The jet equation for the inward unit-slope mode is
\[
 \lambda(K,A)=k_L^3 W(0)
 =-\frac{10}{3}\left[\frac{K}{2gp}-2(1-g)(p-g)\right].
\]
Its \(p\)-derivative is positive. This \(\lambda\) is \(-10/3\)
times the unit-slope second derivative used in the band test.

Suppose \(\lambda\to0\) on a sequence under consideration with
\(n\to\infty\). At a limiting pair \((K,A)\) the left
half-line must be affine by endpoint uniqueness. Since its
volume coordinate goes to infinity and \(G\) is bounded,
it must be the constant upper solution. At that solution the
[affine intersection calculation](TAIL_STABILIZATION.md#counting-components-and-reassembling-the-fiber)
gives independence of \(d_A\Phi,d_A\lambda\) at fixed \(K\).
In brief, on \(\lambda=0\) the stable graph correction in
\(\Phi\) vanishes. Writing \(G=g+c x\) in unit slope, \(c\) is
a coordinate there because \(K_{\rm hom}'(g)\ne0\) on the upper
root. The derivative of \((\log(G^2P))_x\) in \(c\) at the
constant solution is \((2-g)/(g(1-g))>0\). Thus the finite
section used for \(\Phi\) gives a nonzero derivative as well.

By \(C^1\) convergence the exact root surfaces near this limit
are graphs in \((K,\lambda)\) on a common smaller rectangle
around \((K_{\rm lim},0)\), for all large orders. This follows
by applying the implicit function theorem with the small
\(C^1\) perturbation as parameter, or by uniform monotonicity
in the remaining local coordinate. In particular every profile
of the sequence is regular for the projection and attached by
varying \(\lambda\) to zero at its own \(K\). The contradiction
proves a common positive lower bound for \(|\lambda|\).
As \(k_R<1\) in the unit interval normalization, the slope ratio
estimate now gives the exponential bound in (2). Combining with
the bounded-order conclusion proves the uniform assertion.

No collapse criterion or classification of the singular limiting
sections is required. The proof uses the prior charts and their
uniform first-derivative bounds. The elementary jet and positivity
identities are replayed in [interior_ends.py](interior_ends.py).
