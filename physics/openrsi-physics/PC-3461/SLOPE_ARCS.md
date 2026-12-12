# Exact counts at very unequal slopes, at every order

Use ordered axes and fix a nonnegative nodal order \(n\).
Write \(K\) for the angular constant, \(k_L,k_R\) for the inward
slopes of \(Q\), and \(r=\log(k_R/k_L)\). The sign is that of
\(W=G'''/G\) at the left axis. Set
\[
    A_n=\{0,\ldots,\min(2,n)\},\qquad
    \Omega_0=\Omega_2=1/2,\quad\Omega_1=1 .
\]
The constants \(\beta_j\) are the right slopes of the
[unique exteriors](EXTERIOR_COUNT.md), in the normalization
\(L(x)/x\to\sqrt2\). In particular \(\beta_{j+1}>2\beta_j\).

## 1. Branches and transitions

For each \(n\) there is \(R_n>0\) such that the complete
solution set of order \(n\) at **each prescribed \(r>R_n\)**,
allowing all \(0<K<32/729\), consists of exactly
\(\min(3,n+1)\) disjoint open arcs. They are non-affine.
Each arc has two ends at \(K\downarrow0\) and one nondegenerate
maximum of \(K\). The following table specifies the arcs and
the jet faces at the two ends, using the names in
[ADS_ARCS, (2)](ADS_ARCS.md#2-what-every-link-must-visit).

| Arc \(\alpha\) | Present | Sign | Faces at the first axis | Exterior order |
|---:|---|:---:|---|---:|
| 0 | All \(n\) | − | A and B | \(n\) |
| 1 | \(n\ge1\) | + | A and C | \(n-1\) |
| 2 | \(n\ge2\) | − | B and C | \(n-2\) |

For each present arc its maximum \(K_{\alpha,n}(r)\) is real
analytic and strictly decreasing in \(r\), with
\[
        K_{\alpha,n}(r)
         =\Omega_\alpha^2\beta_{n-\alpha}^2 e^{-2r}(1+o(1)),
         \qquad \frac{d\log K_{\alpha,n}}{dr}\to-2.                 \tag{1}
\]
The exact values are specified by the unique critical points
of the scalar graphs in §2. They decrease strictly in \(\alpha\)
at the given \(n,r\). Thus the exact signed counts at prescribed
\(K,r\) are obtained by adding the following contributions of
the indicated signs.
\[
   N_\alpha(K,r)=
   \begin{cases}
      2 & 0<K<K_{\alpha,n}(r),\\
      1 & K=K_{\alpha,n}(r),\\
      0 & K>K_{\alpha,n}(r).
   \end{cases}                                                   \tag{2}
\]
For example the total counts as \(K\) increases through the
transition values are \(2,1,0\) at order zero, \(4,3,2,1,0\)
at order one, and \(6,5,4,3,2,1,0\) at every higher order.
For \(r<-R_n\) use \(-r\) and multiply all signs by
\((-1)^{n+1}\).

Every profile counted in (2) is on **every** path of its sign
between the two Kerr attachments at that \(K\), allowing the
attachments at the path ends. Consequently an additional
component whose closure misses Kerr can never have unbounded
\(|r|\) at a fixed order. This includes components potentially
extending down to \(K=0\).

There is also one small-\(K\) range valid for all orders. For
all sufficiently small \(K>0\) the possible non-affine log
ratios at order \(n\) form one interval
\([-r_{0,n}(K),r_{0,n}(K)]\). These intervals are **strictly
nested starting at order zero**, and tend to the whole line.
At every prescribed ratio the feasible non-affine orders then
form a nonempty integer tail. Section 4 gives the uniform
boundaries for the count (2). The thresholds for the onset
of these descriptions are existential.

## 2. The complete set in the region of large ratio

We use the jet and flow construction in
[ADS_PASSAGE](ADS_PASSAGE.md), including its proof of
[coverage](ADS_PASSAGE.md#coverage-of-the-local-description).
The only limits as \(r\to+\infty\) at this fixed order have
\(K\to0\), a degenerate first slope and a simple second end.
Indeed the fixed-order space is compact above each positive
cutoff, and the larger slope stays bounded above and away
from zero by [ADS_COMPONENTS](ADS_COMPONENTS.md). The
[transfer of zeros](ADS_ARCS.md#1-the-three-types-and-their-counts)
gives exactly the possibilities listed in the table. For each
\(\alpha\) the limiting pair of half-line and exterior is unique
by [the half-line comparison](ADS_COMPONENTS.md#9-uniqueness-on-the-half-line)
and [the exterior theorem](EXTERIOR_COUNT.md). Neither end
of the affine resonance curve degenerates at this fixed order.

On the outgoing cut use the implicit equation
\(F(v,j,h,K)=0\) of [the arc construction](ADS_ARCS.md#3-the-local-nonconstant-arcs).
Here \(v\) is displacement from the exterior root on the unstable
curve. Simplicity in [EXTERIOR_COUNT, §2](EXTERIOR_COUNT.md#2-the-terminal-test-and-its-orientation)
gives \(F_v(0)\ne0\). To see the identification of the parameter,
the outgoing unstable curve is parametrized by the two amplitudes
modulo the time flow. Its tangent in the direction of changing
\(\mu\) is nonzero, since the other amplitude is nonzero and
fixed in (3) there. Passage to a transverse section preserves
this fact. The nearby opposite-end germs at \(K=0\) on the
positive-\(L\) branch have the simple zeros used there, and the
reconstructed \(x=Q_x-3Q(\log(GP))_x/2\) places the right
slope at \(T/2\). Thus a tangent to the fixed-\(K=0\) opposite
germ image would annihilate the exterior residual, which has
nonzero derivative.

Use the incoming parameters \(\epsilon,\rho\), so
\[
 K=\Omega_\alpha^2\epsilon^2(1-\rho^2),\qquad
           0<\epsilon<\epsilon_0,\quad -1<\rho<1.                 \tag{3}
\]
The incoming map at prescribed \(v\) has \(j=O(\epsilon)\)
and \(h=O(\epsilon^\kappa)\), with \(\kappa>1\), uniformly
through two derivatives in \(v,\rho,\epsilon\partial_\epsilon\).
The same holds up to \(\rho=\pm1\) by the complex estimates in
[the local passage](ADS_PASSAGE.md#4-the-passage-estimate).
Consequently the equation
\[
 F\big(v,j(v,\epsilon,\rho),h(v,\epsilon,\rho),
               \Omega_\alpha^2\epsilon^2(1-\rho^2)\big)=0
\]
has exactly one small root \(v(\epsilon,\rho)\) throughout (3),
with \(v=o(1)\) including the first two weighted derivatives.
Indeed the \(v\) derivative stays bounded away from zero, the
two sides of a sufficiently small fixed \(v\)-interval retain
their opposite signs, and implicit differentiation gives the
estimates. These are regular coordinates on the positive
solution surface by the incoming inverse. In particular each
local fixed-\(K\) curve is a **single switching arc**. At
\(\rho=\pm1\), exactly one small jet vanishes. Its identity
follows from [the two linear factors](ADS_PASSAGE.md#the-regular-shooting-variables)
and gives the faces in the table. For \(\alpha=0\) the small
factors are \(p,D\), for \(\alpha=1\) they are \(g,D\), and
for \(\alpha=2\) they are \(g,p\). The other factors stay
positive at fixed small \(\epsilon>0\).

In the unit first-slope normalization the outgoing length
factor satisfies \(\epsilon\sqrt{Q_{\rm sec}}\to q_*(v)\)
with weighted derivatives, by
[the incoming-scale calculation](TAIL_EXTERIORS.md#the-incoming-scale).
That proof uses only the two cuts and their limiting orbits.
At each fixed order it applies with this exterior as reference.
In the opposite germ the right slope divided by
\(\sqrt{Q_{\rm sec}}\) is a positive analytic function of the
section parameters on the match. At the limit its product
with \(q_*(0)\) is exactly \(\beta_{n-\alpha}\). Hence
\[
          r=-\log\epsilon+\log\beta_{n-\alpha}+E,\qquad
                   E=o(1)                                       \tag{4}
\]
including derivatives through order two by
\(\partial_\rho,\epsilon\partial_\epsilon\), uniformly up to
the two closed sides. The dependence is real analytic at each
positive interior point by the regular germs and finite flow.

Choose disjoint charts for the allowed \(\alpha\). Outside
them \(r\) is bounded above, since otherwise the coverage
argument would give one of the charts with \(\epsilon\to0\).
The ratios on the truncation boundaries \(\epsilon=\epsilon_0\)
are bounded as well. Increasing \(R_n\) beyond these bounds,
(4) gives exactly one \(\epsilon(r,\rho)\) for every
\(-1\le\rho\le1\) and \(r>R_n\), with
\[
 \log\epsilon(r,\rho)=-r+\log\beta_{n-\alpha}+\eta(r,\rho),
 \qquad \eta=o(1)
\]
through two ordinary derivatives by the implicit equation.
In particular the **exact transition value** at fixed \(r\)
is obtained by inserting in (3) the unique \(\rho\) satisfying
\[
         \frac{\rho}{1-\rho^2}=\partial_\rho\eta(r,\rho).        \tag{5}
\]
This is the derivative condition for \(K\) along the fixed
ratio. The left side has derivative at least one and diverges
with opposite signs at the two sides. Hence the critical point
is unique, a nondegenerate maximum, and tends to zero. Equations
(1) and (2) follow, including the derivative by differentiating
at the maximum. The strict ordering follows from
\(\beta_{j+1}>2\beta_j\). At each prescribed \(r\) the three
charts when present are disjoint and individually open and closed
relative to the slice. This proves the connected-component count.

## 3. Connection to Kerr

For the order and sign listed in the table every path from one
affine attachment to the other must visit the indicated chart.
Use the crossing \(D=\sqrt{K/2}\) for row 0 and
\(g=\sqrt{K/2}\) for rows 1 and 2. The
[fixed-order crossing argument](ADS_ARCS.md#2-what-every-link-must-visit)
forces the corresponding vertex at the first axis. Simplicity
and uniqueness of the exterior leave only the one chart in
each case. In that chart the factor being tested is
\[
      C_0\epsilon(1\pm\rho)(1+o(1)),\qquad C_0>0 ,
\]
with the same uniform first derivative control after extracting
\(1\pm\rho\), by the exact jet normalization in (3)–(4) of
[ADS_PASSAGE](ADS_PASSAGE.md#the-regular-shooting-variables).
For this factor \(H\), at fixed \(K\),
\[
       (1-\rho^2)\frac{d}{d\rho}\log(H/\sqrt K)=\pm1+o(1).
\]
Thus even the crossing point itself is unique.

Deleting the crossing separates the two attachments on that sign
graph. Every interior point of the same open regular arc has the
same separation property by moving the crossing with a
homeomorphism supported inside the arc. Thus every path of the
stated kind contains the whole arc. Such paths exist by
[the fixed-level graph theorem](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant).
Increasing \(R_n\) once more ensures that every profile considered
in (2) has \(K\) small enough for this argument, by (1).
Reflection handles the other orientation.

In particular every such profile belongs to the unique component
at this order and sign whose closure meets the regular affine family
when \(K\) varies, by [the local attachment theorem](BRANCH_TOPOLOGY.md#components-when-k-varies).
At a fixed order **all** other components have end slopes comparable
with a common constant. Moreover a sequence on them approaching
\(K=0\) can only have the two-simple-end limits with \(L>0\)
from [ADS_COMPONENTS, (9)](ADS_COMPONENTS.md#2-the-possible-limits).
Indeed the other two exceptional sectors are already attached by
[the separate simple-end argument](ADS_COMPONENTS.md#6-which-components-contain-these-two-sectors).
This reduces the problem at \(K=0\) to ordinary two-axis
analytic matching for any additional component. It does not
exclude such a component in that remaining region.

## 4. A single small-\(K\) range for all orders

Set \(d(K)=\pi\gamma/\omega\) in the notation of
[TAIL_EXTERIORS](TAIL_EXTERIORS.md), \(d(0)=2\pi/\sqrt{15}\),
and \(a_n(K)=(n+1)d(K)\). At a given small \(K>0\) let
\(r_{\alpha,n}(K)\) denote the maximum on the corresponding
arc in the large-positive-ratio region. For fixed \(n\)
this is exactly the inverse of \(K_{\alpha,n}(r)\) by (1),
(2) and the strict derivative. The maximum is nondegenerate
by (5) and \(K_r\ne0\) on the fixed-\(\rho\) path.

There are constants \(K_1>0,C>0\), independent of order,
such that for \(0<K<K_1\) all maxima in the table exist,
in strictly decreasing order of height as \(\alpha\) increases.
In the entire region \(r\ge a_n(K)+C\) they are the only
ratio critical points and the exact counts are given by
the rule
\[
 \sum_{\substack{\alpha\in A_n\\\text{given sign}}}
   \left(2\,{\bf1}_{r<r_{\alpha,n}(K)}
              +{\bf1}_{r=r_{\alpha,n}(K)}\right).
\]
All these profiles are on the Kerr links. Uniformly in \(n\),
as \(K\downarrow0\),
\[
 r_{\alpha,n}(K)=(n+1)(d(K)-d(0))+\tfrac12\log(1/K)
                     +\log(\Omega_\alpha\beta_{n-\alpha})+o(1).  \tag{6}
\]

To prove this, use [the joint high-order and small-\(K\)
theorem](TAIL_EXTERIORS.md) above its common order cutoff.
It gives the asserted description there, and its (1)–(2)
give (6) in every joint limit \(n\to\infty,\ K\to0\).
At each fixed \(n\) use (1) of this note and
\(d(K)-d(0)\to0\). These alternatives give uniformity by the
sequential criterion. Increase \(C\) if needed to include the
finitely many low-order cutoffs and then decrease \(K_1\)
so that all maxima remain above \(a_n(K)+C\). This last
choice is uniform by (6) and the finite positive limit of
\(\beta_j e^{-(j+1)d(0)}\). The separation of the heights
is uniform since \(\inf_j\beta_{j+1}/\beta_j>2\), by the strict
inequality at each index and the limit \(e^{d(0)}>2\).

The global positive maximum \(r_{0,n}(K)\) is unique and
belongs to the negative sign. It exceeds the larger affine
ratio, since all affine ratios are below the cut. By §3 and
the corresponding high-order argument, a path between
attachments runs through that maximum. The reflected path
runs through its negative. These paths realize the entire
closed interval of ratios even if the attachments are deleted.
For the larger affine ratio, use the interior of the part
from the smaller attachment to the positive maximum, and
reverse for the smaller one. Finally (6) gives
\[
     r_{0,n+1}(K)-r_{0,n}(K)=
                \log(\beta_{n+1}/\beta_n)+o(1)
\]
uniformly. This proves nesting and divergence.

For high orders the [face theorem](TAIL_FACES.md) also gives
a single smooth circle with the two affine attachments in this
strip, after a further common decrease of \(K_1\) if needed.
For the remaining orders these ratio arguments determine the
large-ratio part and the projection interval. They leave the
number of components in the comparable-slope region undecided.
