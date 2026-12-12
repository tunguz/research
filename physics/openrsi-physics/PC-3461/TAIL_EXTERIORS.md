# Unique high-order exterior and exact counts at very unequal slopes

Use the ordering of the axes in
[TAIL_ZERO.md](TAIL_ZERO.md), \(\mathfrak r=\log(k_R/k_L)\),
the positive rotation frequency \(\omega\), and
\[
      d(K)=\pi\gamma/\omega,\qquad
      a_n(K)=(n+1)d(K),\qquad d(0)=2\pi/\sqrt{15}.
\]
The proof here uses the [certified connection theorem](TAIL_CONNECTION.md)
including its [integer computation](verify_tail_connection.py).
The finite-topology conclusions of [TAIL_ZERO.md](TAIL_ZERO.md)
are independent of this calculation.

**Exterior theorem.** For every sufficiently large integer \(k\)
there is exactly one exterior of order \(k\), modulo scale,
and its matching root is simple. Here an exterior has \(K=0\),
a left degenerate end tending to \(A_+\), and a right simple
end of type \((1,1)\), as in
[the exterior problem](ADS_COMPONENTS.md#10-finite-possibilities-at-the-degenerate-end).
The order counts the interior zeros of \(W=G'''/G\).
Normalize the left end at zero with \(L(x)/x\to\sqrt2\)
where \(L=P/G\). The right slope \(\beta_k>0\) satisfies
\[
                   \beta_k e^{-a_k(0)}\longrightarrow B_*>0 . \tag{1}
\]
Section 1 defines \(B_*\) by scale and phase transport on the
unique limiting connection.

**Ratio theorem.** There are \(N,C>0,\ K_1>0\) such that for
every \(n\ge N,\ 0<K\le K_1\) the following hold.

* The possible log ratios form a closed interval \([-r_0,r_0]\).
  The maximum at \(r_0\) is unique, non-affine, and belongs
  to every negative-sign path from one affine resonance to
  the other.
* Above \(a_n(K)+C\) there are exactly **three** local maxima
  of \(\mathfrak r\), all nondegenerate, at
  \(r_0>r_1>r_2>a_n(K)+C\), and no other ratio critical
  points. The subscripts are the three vertex types of
  [the end analysis](TAIL_ZERO.md#2-limiting-caps-and-decomposition-of-long-profiles).
  With \(\Omega_0=\Omega_2=1/2,\ \Omega_1=1\) we have
  \[
       \boxed{\displaystyle
       r_\alpha=a_n(K)+\tfrac12\log(1/K)+
             \log(\Omega_\alpha B_*)-\alpha d(0)+o(1) .}       \tag{2}
  \]
  The errors tend to zero as \(n\to\infty,\ K\to0\), with
  no restriction on the relative rates.
* The **exact** number of profiles with the given ratio
  \(\mathfrak r\ge a_n(K)+C\) is as follows, with sign given
  by \(W\) at the left axis. There are no affine points
  in this table.

  | \(\mathfrak r\) | positive | negative | total |
  |---|---:|---:|---:|
  | \(a_n+C\le\mathfrak r<r_2\) | 2 | 4 | 6 |
  | \(r_2\) | 2 | 3 | 5 |
  | \(r_2<\mathfrak r<r_1\) | 2 | 2 | 4 |
  | \(r_1\) | 1 | 2 | 3 |
  | \(r_1<\mathfrak r<r_0\) | 0 | 2 | 2 |
  | \(r_0\) | 0 | 1 | 1 |
  | \(r_0<\mathfrak r\) | 0 | 0 | 0 |

  Every listed profile lies on **every** fixed-sign link
  between the affine attachments on its sign side. Reflecting
  gives the negative ratios, multiplying signs by
  \((-1)^{n+1}\).

One can take the same \(C\) large enough that
\(|\mathfrak r|\le a_n-C\) gives exactly one point of each
sign, by [the uniform interior range](TAIL_ZERO.md#6-the-uniform-cut-and-the-end-chart-domain).
Thus all unresolved counts for small \(K\) and high order
are confined to \(||\mathfrak r|-a_n|\le C\), **uniformly**
as \(K\downarrow0\). These assertions do not resolve the
additional circle counts in those bounded-width regions.

## 1. Matching from the limiting connection

We first justify working directly with the enlarged exterior
class of [ADS_COMPONENTS.md, §10](ADS_COMPONENTS.md#10-finite-possibilities-at-the-degenerate-end).
Use the interior state of [TAIL_ZERO.md, §1](TAIL_ZERO.md#1-complete-limiting-trajectories).
Each exterior has \(J=0\), \(G,L>0\), \(G\le1\),
\(X=R-3d_{\rm flux}/2=x\) with
\(R=Q_x,\ d_{\rm flux}=Q(\log(GP))_x\).
At the left end \(s\to-\infty\) and the state tends to
\(A_+\). Take the first exit from a small ball around
\(A_+\), setting \(s=0\) there. Before this exit the
potential of the transformed mode equation
[(4) of TAIL_ZERO](TAIL_ZERO.md#1-complete-limiting-trajectories)
is strictly negative. Thus there is at most one zero
there. If \(k\to\infty\), the distance to the simple
right end tends to infinity by zero separation on the
remaining interval. On compact times from the exit the
states are bounded by the same scalar and energy estimates
as in the classification of full-line limits, using
infinite time on the left.

Any subsequential limit at the exit is a nonconstant
full-line orbit starting at \(A_+\), by the small ball
and that classification. Hence it is the
[unique \(A_+\to E_+\) connection](TAIL_CONNECTION.md).
Convergence to \(A_+\) before the exit is uniform in
the sense proved there for full-line limits. Indeed
any translated limit entirely within the closed ball
must be \(A_+\). The argument for a sink in
[TAIL_ZERO, §2](TAIL_ZERO.md#how-many-transitions-can-occur)
shows that all times far past the exit and still
far from the right axis are close to \(E_+\).
The unit-slope axis bounds and convergence in that
same section apply from the right. In particular the
mode estimate uses only \(G\le1,\ Q/x\) bounded above
and away from zero near the unit-slope axis in inward
distance and the regular axis mode. The limiting
inward cap tends to \(E_-\) by a diagonal sequence
in the long part. Hence it is exactly
[the affine double end](TAIL_ZERO.md#2-limiting-caps-and-decomposition-of-long-profiles).
These conclusions also give coverage by the incoming
and terminal sections below, without a bounded nodal
count assumption.

Take the analytic section \(L=s_0\) from
[the vertex construction](TAIL_ZERO.md#4-a-one-sided-test-at-each-vertex-and-connection)
near \(A_+\), with \(s_0>0\) sufficiently small.
Its coordinates are \((z,j,h,K)\). The exterior
initial curve there is \(j=h=K=0\), with \(z\) close
to the unique connection coordinate \(z_0\). Indeed the
compact convergence before the exit puts the trajectory
on the local unstable plane, with \(L\) increasing.
Use the normalization \(L(x)/x\to\sqrt2\), possible
by the positive second amplitude in
[the exterior germs](ADS_COMPONENTS.md#two-analytic-amplitudes).
Write \(q_*(z)\) for \(q=\sqrt Q\) at the section in
this normalization. This is positive and analytic by
the germ construction and the transverse section.

The angle of \(\Gamma=(q^2G_{xx}/G,q^3W)\) will be
\(\arg(\Gamma_1-i\Gamma_2)\), as in the tail proof.
The initial angle at this section is taken in
\((0,\pi/2)\). In fact the exterior has
\(G=1+A x^\nu+O(x)\) with \(A<0,\ 0<\nu<1\)
there near its degenerate end, so \(G_{xx}>0,\ W<0\)
up to the section for all such nearby \(z\).
The differentiated estimates follow by the analytic
germ equations, as in the exterior proof.
The right angle at a match of order \(k\) is
\((k+1)\pi\), approached from below. This is the
[terminal sign and lift rule](TAIL_ZERO.md#regular-end-surface-near-the-double-end),
valid through the type \((1,1)\) axis. Every
intermediate multiple of \(\pi\) is crossed positively
by the mode system. Consequently the outgoing analytic
test, using this undivided unit direction and target,
takes the form
\[
 \begin{aligned}
       &\Phi(z,j,h,K)+e^{-a_k(K)}c_k(z,j,h,K)=0,\\
       &k_R=q_{\rm sec}\,e^{a_k(K)} B_k(z,j,h,K).               \tag{3}
 \end{aligned}
\]
Here \(k_R\) is the positive right slope in the
normalization giving \(q_{\rm sec}\) at \(L=s_0\).
Both units \(c_k,B_k\) are strictly positive and
converge to positive analytic functions \(c_\infty,B_\infty\)
in every fixed derivative on a smaller neighborhood.
This is precisely [the section-based test](TAIL_ZERO.md#the-outgoing-analytic-equation)
and its scale calculation, with the bounded finite
propagation from \(L=s_0\) included in the units.
Derivative convergence follows from the uniform
holomorphic bounds on the smaller neighborhoods.
The first equation is independent of the volume
scale.

For exteriors put \(j=h=K=0,\ q_{\rm sec}=q_*(z)\).
By the certified transversality \(\Phi_z(z_0,0,0,0)\ne0\).
Thus for every large \(k\) there is exactly one nearby
root \(z_k\), it is simple, and
\[
 z_k=z_0-e^{-a_k(0)}
       \left(\frac{c_\infty(z_0,0,0,0)}{\Phi_z(z_0,0,0,0)}
                            +o(1)\right).
\]
The actual root reconstructs an exterior. Positivity
on the finite pieces is preserved by the germs and
the positive interior chart, and the right end near
the double-end jets at \(K=0\) has \(g=0,\ P_0,D_0>0\),
giving the required simple zeros. The maximum principle
gives \(G<1\) at positive interior points. The terminal
phase test gives the stated count and the compactness
above excludes any other exteriors at these orders.
The root is also simple as a match to the opposite-end
hypersurface used in [the small-\(K\) arcs](ADS_ARCS.md).
Indeed (3) in the free section variables gives that
hypersurface locally, with nonzero \(z\) derivative
at the match. Nearby trajectories from the opposite
germ use the same small long passage and integer at
fixed \(k\) by continuity. The converse follows by
reconstruction. Thus the defining differential tests
the same transversality. This proves (1) with
\[
                 B_*=q_*(z_0)\, B_\infty(z_0,0,0,0).
\]


## 2. Restoring a regular first axis

Take the incoming graph of
[TAIL_ZERO, §4](TAIL_ZERO.md#the-incoming-graph) for each
of the three vertex types \(\alpha=0,1,2\). Use the
[passage parameters](ADS_PASSAGE.md#the-regular-shooting-variables)
\[
      0<\epsilon\ll1,\qquad -1<\rho<1,\qquad
      K=\Omega_\alpha^2\epsilon^2(1-\rho^2),\qquad
      \Omega_\alpha=\tfrac12\sqrt{1+6\alpha-3\alpha^2}.
\]
For prescribed outgoing \(z\) near \(z_0\) the other two
section coordinates satisfy
\[
          j=O(\epsilon),\qquad h=O(\epsilon^{\beta}),
             \qquad \beta>1.                                 \tag{4}
\]
These bounds hold uniformly up to \(|\rho|=1\) with
any fixed number of derivatives by
\(\partial_z,\partial_\rho,\epsilon\partial_\epsilon\).
Indeed the [passage estimate](ADS_PASSAGE.md#4-the-passage-estimate)
uses holomorphic bounds on uniform neighborhoods of
\(z,\rho\) and the bounded additive change in
\(-\log\epsilon\). The same Cauchy estimates give
higher derivative bounds on smaller neighborhoods.

The number of zeros before \(L=s_0\) is exactly \(\alpha\)
and the first-axis sign is negative, positive, negative,
respectively. Use [the transfer of zeros](ADS_ARCS.md#1-the-three-types-and-their-counts)
with the same two cuts, since the proof up to the outgoing
cut uses only the half-line and the negative coefficient of
\(x^\nu\) on the unstable orbit. More explicitly, in type
zero \(1-g\) is positive of order \(\epsilon^\nu\) by
the incoming inversion with \(z<0\). The two small factors
are \(O(\epsilon)\). Thus \(G_{xx}(0)>0\), and the mode
is negative through the incoming cut by convergence to the
normalized regular mode on \(G=1,\ Q=x+2x^2\). For types
one and two, the regular half-lines have respectively
zero and one interior zeros and a positive mode at the
late incoming cut by
[the half-line argument](ADS_COMPONENTS.md#8-the-node-count-at-a-degenerating-end).
The outgoing mode is negative for all three by the
connection sign at \(L=s_0\). The strictly negative
potential between the two cuts permits at most one
zero and gives the stated counts. The uniformity in
\(\rho\) of the choice of cuts is exactly that of the
passage estimates.

Therefore the rest of the matching uses (3) with
\[
                            k=n-\alpha ,                      \tag{5}
\]
with that same initial quadrant, irrespective of the
first-axis sign. Substitute (4) and \(K\) in the first
equation (3). At all sufficiently large \(n\) and small
\(\epsilon\) there is exactly one \(z\) near \(z_0\);
the derivative stays bounded away from zero. In fact
the left side converges to \(\Phi(z,0,0,0)\) in the
joint limit with the indicated derivatives. For terms
differentiating the small exponential use
\(n^i e^{-a_{n-\alpha}(K)}\to0\) uniformly for every
fixed \(i\), since \(d(K)\) stays positive near zero.
Thus \(z=z_0+o(1)\), including the first two derivatives
in \(\rho,\log\epsilon\) of this difference. Every
solution so constructed is regular and reconstructs an
order-\(n\) profile. Conversely all sequences with
\(n\to\infty,\ K\to0,\ \mathfrak r-a_n\to+\infty\)
use these three charts eventually by
[the alternatives and scale tests](TAIL_ZERO.md#3-matching-away-from-the-vertices).
In particular no other branch can contribute at unbounded
positive offset.

### The incoming scale

In the unit first-slope gauge we claim
\[
                  \epsilon q_{\rm sec}=q_*(z)+o(1).           \tag{6}
\]
We give details as the scale is essential for comparing
the three maxima. The error tends to zero also after
any fixed number of \(\partial_z,\partial_\rho,
\epsilon\partial_\epsilon\) derivatives on smaller
neighborhoods.

In the [intrinsic section variables](ADS_PASSAGE.md#intrinsic-section-and-flow)
write \(r_1=R/X,\ u=a/X,\ v_{\rm flux}=d_{\rm flux}/X,\quad
\ell=v_{\rm flux}-2u\), with \(a=Q(\log G)_x\).
Between the cuts \(L=M\epsilon,\ s_0\) use time
\(\log L\) translated to \([0,T]\). Then
\[
      \frac{d\log(\epsilon q/L)}{d\log L}
                         =\frac{r_1}{2\ell}-1 .              \tag{7}
\]
The right side vanishes at \(A_+\), where \(r_1=4,\ell=2\).
In the passage bounds it is dominated by
\(C(e^{-\eta t}+e^{-\eta(T-t)})\) for some \(\eta>0\).
Indeed the stable coordinates are \(O(e^{-t})\)
and the unstable ones are \(O(e^{-\nu(T-t)})\)
by the bounded weighted functions of
[the mixed boundary problem](ADS_PASSAGE.md#mixed-boundary-problem-and-bounds).
At fixed distance from the first cut the limit is
the incoming stable orbit with the same \(\rho\);
at fixed distance back from the second cut it is
the unstable orbit labelled by \(z\). Integrating (7)
therefore splits into the two limiting half-line
integrals, uniformly by the dominance or by sequences
in the compact parameter ranges. The same bounds
hold on the complex neighborhoods of the passage
proof with time linearly rescaled, so the integrals
are locally bounded there. This gives convergence
with the indicated derivatives by Cauchy estimates
and real differences. The endpoint scale at the
first cut is analytic by the incoming germ construction.

On the first limiting orbit, put \(S=L/\epsilon\)
using the extended function
[(8) of the passage analysis](ADS_PASSAGE.md#3-the-incoming-data).
The ratio \(q/S\) at the first cut is the limiting
\(\epsilon q/L\). As \(S\to\infty\) on that orbit,
\(S(y)/y\to\sqrt2\) and \(q(y)/y\to\sqrt2\).
Thus the initial scale times the exponential of
the first integral is **one**, for every vertex
and every \(\rho\). On the unstable orbit the
normalization \(L(x)/x\to\sqrt2\) gives \(q/L\to1\).
Its exponential integral is \(q_*(z)/s_0\).
Since \(L=s_0\) at the outgoing cut, (6) follows.

Combining (3), (5), (6), after solving for \(z\),
gives the uniform formula
\[
         \boxed{\displaystyle
           \mathfrak r=a_{n-\alpha}(K)-\log\epsilon
                               +\log B_* + E_\alpha ,}         \tag{8}
\]
where \(E_\alpha=o(1)\) as \(n\to\infty,\epsilon\to0\)
uniformly for \(-1<\rho<1\), including derivatives
through order two in \(\rho,\log\epsilon\). Here the
full \(a_{n-\alpha}(K)\) has been left explicit.
One cannot generally replace \(K\) there by zero.

## 3. The three extrema and the exact ratio test

Take a common \(\epsilon_0>0\) sufficiently small
and \(n\) sufficiently large. At fixed
\(0<K<\min_\alpha(\Omega_\alpha^2\epsilon_0^2)\)
the portion \(0<\epsilon<\epsilon_0\) in each chart
is one smooth open arc, parametrized by
\[
   \epsilon=\frac{\sqrt K}{\Omega_\alpha\sqrt{1-\rho^2}},
       \qquad |\rho|<\sqrt{1-K/(\Omega_\alpha^2\epsilon_0^2)}.
\]
The incoming inverse and the nonzero \(z\) derivative
make \(\rho\) a regular parameter with the prescribed
\(K\). Differentiating (8) at fixed \(K\) gives
\[
       (1-\rho^2)\frac{d\mathfrak r}{d\rho}
             =-\rho+\left((1-\rho^2)\partial_\rho+
                             \rho\epsilon\partial_\epsilon
                       \right) E_\alpha .
\]
For \(|\rho|\ge1/2\) this has the sign of \(-\rho\).
On \(|\rho|\le1/2\) its \(\rho\) derivative at fixed
\(K\) is \(-1+o(1)\) as \(n\to\infty,\ K\to0\).
Thus for all sufficiently small \(K>0\) there is a
unique nondegenerate maximum on this arc. It occurs
at \(\rho=o(1)\) in the joint limit. Formula (2)
follows by substitution. In particular
\[
           r_0-r_1\to d(0)-\log2>0,\qquad
           r_1-r_2\to d(0)+\log2 .
\]

All ratios at the two endpoints of these truncated
arcs have \(\mathfrak r-a_n\) bounded above by (8),
using the construction on slightly larger charts.
There is a uniform upper bound on this offset for
profiles outside the three arcs as well, after shrinking
the range of \(K\) and increasing the minimum \(n\).
Otherwise take \(n\to\infty,\ K\to0\) and unbounded
positive offset, forcing one of the charts with
\(\epsilon\to0\) by §2. Take \(C\) strictly above
these bounds. Shrink the range once more so that
\(r_2>a_n+C\). Each arc now contributes exactly two
points below its maximum in the table range, one
at equality and none above it. With the signs of
§2, this proves the table, the nondegeneracy and
uniqueness statements at the three maxima, and
the upper bound on the whole log ratio range.


## 4. Membership in the links and absence of gaps

Retain the jet notation \((g,P_0,D_0)\) of
[(6) of TAIL_ZERO](TAIL_ZERO.md#2-limiting-caps-and-decomposition-of-long-profiles).
At the two affine resonances the first axis tends to
one of the two opposite jets
\[
        (1/2,1/2,0),\qquad (0,1/4,1/2)
\]
as \(n\to\infty,\ K\to0\). Indeed the two-long-side
case is impossible for an affine solution, as is the
vertex case by the nonzero section mode. In the face
case the \(E_+\) incoming cap must be the constant
affine solution and the terminal cap is the reflected
double end. The resonances are interchanged by
reflection. In particular the vanishing factor at
either jet is of order \(K\), by \(K=2gP_0D_0\).

Use the [two crossing levels](ADS_ARCS.md#2-what-every-link-must-visit)
at the left axis,
\[
            g=\sqrt{K/2},\qquad D_0=\sqrt{K/2}.                \tag{9}
\]
Every path on either sign between the affine points
crosses each level. At any such crossing the
corresponding factor equals the product of the
other two by (6) of TAIL_ZERO. Thus two factors
must tend to zero in the joint limit. The only
possibility in the complete decomposition is a
vertex at the first axis. In particular the first
axis then has smaller slope. The first equality
in (9) selects type 1 on the positive side and
type 2 on the negative side by the positive-factor
list and signs of §2. The second equality on the
negative side selects type 0. These statements
are uniform for large \(n\) and small \(K>0\)
by contradiction along sequences.

Each of these three specified crossings is globally
unique on its sign side. Indeed it belongs to the
single arc of that vertex, and there the small
factor \(F_0\) being tested has the form
\[
      F_0=C_0\epsilon(1\pm\rho)\,(1+o(1)),\qquad C_0>0 .
\]
This is the exact linear factor normalization
[(3)–(4) of the passage proof](ADS_PASSAGE.md#the-regular-shooting-variables)
with the factor from the active jet restored.
That jet tends to the positive vertex value
with the weighted derivatives of §2, by analytic
inversion of the incoming chart and the passage
bounds. Hence the relative error after removing
\(1\pm\rho\) is uniform with those derivatives.
It follows that
\[
       (1-\rho^2)\frac{d}{d\rho}\log(F_0/\sqrt K)
                       =\pm1+o(1)
\]
at fixed \(K\). The sign here corresponds to the
sign in \(1\pm\rho\). This gives strict monotonicity
on the whole truncated arc. Existence follows from
the [fixed-level paths](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant).

Removing the unique crossing from its sign graph,
with the two affine points adjoined, separates those
two points. The same is true for every point of the
regular open arc containing the crossing. Indeed a
homeomorphism supported on a compact subinterval of
that arc can move the crossing to any given point
of the arc while fixing both affine points. The
arc is open in the sign graph by the local matching
inverse with \(K\) fixed. Thus every link on that
sign contains the entire arc. This also proves the
claim about the global maximum \(r_0\), which is of
type 0. Reflection supplies its negative and
interchanges the affine points. The two maxima
of opposite orientation are connected through
these points, so the intermediate value theorem
gives every log ratio in \([-r_0,r_0]\).

For example at fixed positive \(\mathfrak r\) in
the six-profile range there are four negative-sign
points even on **one simple path** from one affine
profile to the other. Thus multiplicity of the
prescribed-ratio problem in this regime does not
require any additional components.

## 5. Two consequences

First, for \(K>0\) sufficiently small and \(n\)
sufficiently large, the non-affine feasible ratio
intervals are strictly nested in increasing order.
The affine crossings occur at ratios bounded by
\(a_n+O(1)\) in the joint limit, so their deletion
does not create a hole at those ratios. To see
the last point directly, a path through the
positive maximum reaches beyond both affine
ratio values on the right, and its reflected
path reaches below both on the left. At the
larger affine ratio, the part from the smaller
affine point to the positive maximum must cross
the indicated level in its non-affine interior.
Use the reflected argument at the smaller ratio.
At all other ratios the deletion is immaterial.
The strict nesting now follows from
\[
          r_{0,n+1}(K)-r_{0,n}(K)=d(0)+o(1)
\]
by (2), with the order displayed after the
vertex subscript. In this small-\(K\) region,
for any prescribed ratio the feasible orders
**above the common order cutoff** therefore
form a nonempty tail.

Second, the fixed-\(K\) limiting maximal offset of
[TAIL_OFFSETS.md](TAIL_OFFSETS.md) satisfies
\[
     \lim_{K\downarrow0}\left[
       \lim_{n\to\infty}(r_{0,n}(K)-a_n(K))
                         -\tfrac12\log(1/K)\right]=\log(B_*/2).
\]
This follows from (2) by the uniform joint-limit
interpretation of the error, using existence of
the inner limit at every fixed positive \(K\).
