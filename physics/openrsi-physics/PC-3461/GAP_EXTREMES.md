# Counting a prescribed angular gap at the extreme slope ratios

Fix \(0<K<32/729\) and let \(m\in(1/3,1/2)\) solve
\(K=8m^3(1-m)^2(1-2m)\). Write
\[
 \gamma=\sqrt{3m-1},\qquad \omega=\sqrt{25-35m}/2,\qquad
 d=\pi\gamma/\omega,\qquad N=n+1,\qquad \varepsilon=e^{-Nd}.
\]
Keep the axes ordered on \([0,1]\), with positive inward slopes
\(k_L,k_R\). With \(K_0\) the angular constant of the affine
profile with those slopes, as in [the small-gap theorem](SMALL_ANGULAR_GAP.md),
put
\[
 r=\log(k_R/k_L),\qquad \delta=1-K/K_0,\qquad
 F_n=\frac{\delta}{N\varepsilon}.
\]

**Theorem.** For every sufficiently large fixed \(H\), there is a
finite set \(B_{K,H}\subset[0,\infty)\) such that for each
\(F_*>0\) outside this set the numbers of order-\(n\) profiles with
\[
                r\ge Nd-H,\qquad F_n=F_*                         \tag{1}
\]
of each sign of \(W(0)=G'''(0)/G(0)\) are eventually constant and
finite. All such profiles are regular for the gap on the fiber
and lie strictly above the ratio cut. The same conclusion holds
uniformly on each compact interval of positive targets avoiding
\(B_{K,H}\), with counts constant on that interval. Section 4
gives the counts by a finite test on the limiting half-line data.
This includes possible additional components.

Reflection gives the contribution from \(r\le -Nd+H\) by multiplying
the sign by \((-1)^{n+1}\). Thus either extreme contributes only
\(O(1)\) profiles at each allowed fixed target. The theorem does
not give numerical values of the test or decide the count at
exceptional targets.

## 1. The accessible limit and the cut

Use the [analytic tests](TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme)
at fixed \(K\), taking width \(H+1\) in their construction. In the
logarithms \(A=(\log G(0),\log P(0))\) of the left axis data in
unit inward slope, the tests read
\[
        \Phi(A)+\varepsilon c_n(A)=0,\qquad r-Nd=R_n(A).         \tag{2}
\]
The finite union of open boxes \(\mathcal O\) covers the compact
set of all possible limits in the enlarged extreme. The tests
apply on a neighborhood of its closure. There
\(c_n\to c_\infty>0,\ R_n\to R\) in \(C^1\) on compact subsets.
The bounded phase length correction and \(c_n,R_n\) have uniformly
bounded second derivatives on slightly smaller neighborhoods by
the holomorphic estimates of the cited proof and implicit
differentiation of the phase equation. The length derivative
in that equation tends to \(\omega>0\) in proper distance.

Put \(w_0=-H\) and take the compact set
\[
 \mathcal Z=\{A\in\overline{\mathcal O}:\ \Phi(A)=0,\quad
     A\in\overline{\{\Phi<0\}},\quad R(A)\ge w_0\}.                \tag{3}
\]
The negative side is always taken at this **fixed** \(K\).
Every sequence of solutions of (2) with \(r\ge Nd-H\) and
\(n\to\infty\) has a subsequence converging in these data to
a point of \(\mathcal Z\). Conversely each \(A_*\in\mathcal Z\)
is approached by solutions of (2) in the enlarged region for
all large orders. Indeed the first test is positive at \(A_*\)
and eventually negative at any sufficiently close fixed point
of \(\{\Phi<0\}\). Interpolate on the segment and use successively
smaller neighborhoods of \(A_*\). The strict width margin and
\(R_n\to R\) keep the roots in the enlarged region. This also
proves \(\mathcal Z\subset\mathcal O\), as in
[the offset count](TAIL_OFFSETS.md#2-the-finite-offset-test).

There are at most two points of \(\mathcal Z\) with \(R=w_0\).
For each such point the approximating shots have
\(r=Nd-H+o(1)\). By the [overlap estimates](TAIL_BANDS.md#2-a-fixed-analytic-cut)
there is one profile per sign at each ratio in this window and
\(dA/dr\) is bounded on each graph. Moving the approximating
shots to exactly \(r=Nd-H\) changes \(A\) by \(o(1)\).
Three distinct limiting points would force three distinct
profiles at that ratio at every sufficiently large order. This
argument requires no transversality assumption at the limiting cut.

## 2. The analytic observable and exceptional values

Let \(I=q_\infty\rho^2\) denote the stable half-line amplitude
of [the coefficient formula](GAP_COEFFICIENT.md#3-interpretation-on-the-limiting-stable-section).
Define on \(\mathcal Z\)
\[
                  F(A)=\frac{15\pi\gamma^2}{2\omega}
                            I(A)e^{-R(A)} .                       \tag{4}
\]
For every sequence of exact shots as above with \(A_n\to A\)
one has \(F_n\to F(A)\) by that formula. In particular there
is no assumption of regular limiting data in this assertion.
Here \(I\) vanishes only at the constant upper shot, the only
stable input with zero left mode. Indeed a zero left mode forces
an affine half-line and boundedness forces the constant.
At all other limiting points the sign is
\(-\operatorname{sgn}G_{xx}(0)\) in unit left slope, since
\(3Q_x W+10G_{xx}=0\) there.

For later use, \(I\) extends real analytically to neighborhoods
of \(\mathcal Z\) in the axis plane. Take the fixed initial
cut in (2) and use proper distance \(t\) from that cut. Put
\(q=\sqrt Q,\ x_t=q,\ r_f=Q_x/q\) and
\(\Gamma=(q^2G_{xx}/G,q^3 W)^{\mathsf T}\).
Off the stable set, retain the cut values of \(q,r_f,\Gamma\)
in unit left slope and use the
[stable graph](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n)
for the remaining state coordinate. On this half-line
\[
  r_f-2\gamma=O(e^{-\gamma t/2}),\qquad
  \Gamma=O(e^{-\gamma t/2}),\qquad
  \Gamma_t=(M+O(e^{-\gamma t/2}))\Gamma,\qquad
  M=\begin{pmatrix}2\gamma&1\\-10m&-3\gamma\end{pmatrix}
\]
on small complex neighborhoods as well. Thus \(q e^{-\gamma t}\)
and \(Z(t)=e^{-Mt}\Gamma(t)\) have normally convergent limits.
For the former integrate \((\log q)_t=r_f/2\), and for the latter
use \(\|e^{-Mt}\|=O(e^{\gamma t/2})\) to get
\(Z_t=O(e^{-\gamma t/2})\). With \(C\) as in
[the rotation identity](GAP_COEFFICIENT.md#2-local-evaluation-of-the-coefficient),
\(C(M+\gamma\,{\rm Id}/2)C^{-1}\) is skew-symmetric. On real
stable shots this gives
\[
 I=\lim_{t\to\infty}q\,|C\Gamma|^2
   =\lim_{t\to\infty}q e^{-\gamma t}|CZ(t)|^2 .
\]
Taking the bilinear square in the last expression for complex
data gives the asserted analytic extension. In particular (4)
uses restricted analytic functions on finitely many compact
boxes surrounding \(\mathcal Z\).

By the [planar factorization argument](TAIL_OFFSETS.md#2-the-finite-offset-test),
except at finitely many centers in \(\mathcal Z\) there is a
local analytic representation
\[
           \Phi=u g^j,\qquad u\ne0,\quad dg\ne0,\quad j\ge1 .    \tag{5}
\]
Call these remaining points ordinary, including when \(j>1\).
The support arc there is \(g=0\). Take \(B_{K,H}\) to include
zero, the values of \(F\) at the finitely many centers and at
the cut points, and all critical values of \(F\) on ordinary
support arcs in \(\mathcal Z\). A constant arc contributes its
single value.

For clarity, the last set of values is finite. It is at most
countable by a countable cover by analytic arc charts and
one-variable analyticity. It is also globally subanalytic by
the compact-box argument in the cited offset count. In detail,
the orders of vanishing of \(\Phi\) on \(\mathcal Z\) are bounded
by compactness, since at each point some derivative is nonzero
by accessibility. At an ordinary point of order \(j\), detected
by derivatives through order \(j\), some derivative
\(\partial^\alpha\Phi\) of order \(j-1\) has nonzero differential.
Every such nonzero differential is parallel to \(dg\) by (5).
The finite tests
\(dF\wedge d(\partial^\alpha\Phi)=0\) with these qualifications
therefore detect the critical points after removing the finite
centers. The image is definable and countable, hence finite.

## 3. Convergence along the exact graphs

Consider an ordinary point of \(\mathcal Z\) with \(R>w_0\)
and \(F>0\). Take analytic coordinates \((s,g)\) there, where
\(s\) parametrizes the support arc. Shrink to a compact coordinate
rectangle in a larger such chart. All roots of (2) in the chart
have \(|g|\asymp\varepsilon^{1/j}\). Set \(g=\varepsilon^{1/j}v\)
and divide the equation by \(\varepsilon\), obtaining
\[
 u(s,\varepsilon^{1/j}v)v^j+c_n(s,\varepsilon^{1/j}v)=0 .
\]
The limit equation has one simple real root for each side on
which \(u g^j<0\). These roots are separated from zero with
bounded size. Convergence in \(C^1\) and the uniform second
derivative bounds of §1 give exactly one graph per such side,
with bounded first and second derivatives of \(v\) in \(s\).
Indeed the derivative of the limit equation in \(v\) is nonzero
on the roots and compactness excludes all further roots. In
the original coordinates these exact graphs \(A_n(s)\) tend in
\(C^1\) to the limiting \(A(s)\) at \(g=0\), with bounded second
derivatives. Here each graph is considered separately.

On each such graph,
\[
               F_n(A_n(s))\longrightarrow F(A(s))
                     \quad\text{in } C^1                         \tag{6}
\]
on smaller compact intervals. Value convergence is uniform by
§2 and compactness. We justify a uniform second derivative bound
for the left side, which together with value convergence implies
(6) by first differences. Merely differentiating the formula
for \(K_0\) in the slopes would lose the scale \(N\varepsilon\).

Use the [differentiated comparison](SMALL_ANGULAR_GAP.md#3-uniform-bounds-after-differentiating)
with the graph coordinate \(s\) in place of the small initial
mode. Here are details of its applicability beyond the affine
chart. Write \(O_2\) for bounds through two \(s\)-derivatives,
taken at fixed rescaled piece coordinates after forming volume
derivatives. The finite initial cut depends analytically on
\(A\), so its data on each graph have bounded derivatives through
order two. The proper length \(T\) of the middle is
\(N\pi/\omega+O_2(1)\) by §1. At fixed \(t/T\), the passage
estimates on complex neighborhoods, followed by the chain rule
along \(A_n(s)\), give
\[
 \Gamma=O_2(e^{-\gamma t/2}),\qquad
 r_f-2\gamma=O_2(e^{-\gamma t/2}+e^{-\gamma(T-t)}).
\]
The terminal regular chart has bounded derivatives and its
mode is \(O_2(e^{-\gamma T/2})\), since a component of
\(\Gamma(T)\) has nonzero derivative in the mode coordinate
at zero and the chart is affine there. No smallness of the
initial mode is needed.

In left unit slope, integration of \(q_t=r_f q/2\) bounds
\(\log q-\gamma t\) through two derivatives in the middle.
The total volume length is comparable to \(\varepsilon^{-1}\)
with both derivatives \(O(\varepsilon^{-1})\), by integrating
\(q\) and appending the regular terminal piece at its cut scale.
Restoring unit volume gives, for \(\kappa=k_L,\ y=x+\kappa\),
\[
 \kappa\asymp\varepsilon,\qquad \kappa=O_2(\varepsilon),\qquad
 x=O_2(y),\qquad q\asymp y\asymp\varepsilon e^{\gamma t}
                              \quad\text{in the middle}.
\]
The volume measure has bounded relative derivatives on all
pieces using normalized volume fractions on the two ends and
\(t/T\) in the middle. This also gives \(x=O_2(y)\) on the ends.

Consequently \(G_{xx}=O_2(\sqrt\kappa\, y^{-5/2})\) by the
definition of \(\Gamma\) in the middle, the regular germ bound
on the left, and the small terminal mode on the right. With
\(\Delta\) denoting difference from the same-slope affine
comparison at equal \(x\), two integrations from the right and
affine projection as in the differentiated comparison give
\[
 \begin{aligned}
 \Delta G&=O_2(\sqrt{\kappa/y}),&
 \Delta G_x&=O_2(\sqrt\kappa\,y^{-3/2}),\\
 \Delta Q&=O_2(\sqrt\kappa\,y^{3/2}),&
 \Delta Q_x&=O_2(\sqrt{\kappa y}),&
 \Delta P&=O_2(\sqrt{\kappa/y}).
 \end{aligned}
\]
Indeed the tangent remainder has kernel \(z-x=O_2(z+\kappa)\)
for \(z\ge x\), and its projected affine coefficients are
\(O_2(\sqrt\kappa)\). Integrate the \(Q_{xx}\) difference from
the common left data and use
\(P=2G(1-G)+Q_xG_x+QG_{xx}-QG_x^2/G\) for the last bound.

For \(L=P/G\), use the common coordinate \(v=\int_0^x L\) and
densities \(f=6G/L,\ j_1=K/P^3\). The reference coordinate
differs by \(O_2(\sqrt\kappa)\) at equal \(x\), and its inverse
has uniformly bounded derivatives. The integral formula
\(K=(2-4m_0)/\int_0^1 (GP^2)^{-1}dx\), with
\(m_0=(2-k_L-k_R)/6\), gives \(K-K_0=O_2(\sqrt\kappa)\).
Thus both density differences at equal \(v\) are
\(O_2(\sqrt{\kappa/y})\) along the actual path and \(dv=L\,dx\)
has bounded relative derivatives. The Taylor remainder for
\(\int(f^3 j_1/216)^{1/6}dv=K^{1/6}\) is \(O_2(N\kappa)\)
since the two difference factors cost
\(\int_0^1\kappa/y\,dx=O(N\kappa)\). The integrated linear term
is \(O_2(\kappa)\) by the
[exact bilinear cancellation](ANGULAR_GAP.md#1-two-comparisons-for-the-angular-gap).
Each difference has integrated bound \(O_2(\sqrt\kappa)\)
and the nested integral uses fixed piece parameters. All these
comparisons use the same uniform positive bounds for \(G,P\)
and their affine references as in the one-sided estimate.
Taking the sixth power gives \(\delta=O_2(N\varepsilon)\), as
required for (6). No derivative bound in this argument is
asserted as an ordinary arc approaches an exceptional center.

## 4. The signed count

For \(F_*>0\) outside \(B_{K,H}\) find
\[
                  A\in\mathcal Z,\qquad F(A)=F_* .                \tag{7}
\]
The set is compact and finite since every point is ordinary,
strictly above the cut, with \(dF,dg\) independent. For each
point count **one profile for each side where \(u g^j<0\)**,
with sign \(-\operatorname{sgn}G_{xx}(0)\) at the limiting shot
in unit left slope. This counts both sides when \(j\) is even
and \(u<0\).

Indeed (6) makes each corresponding graph strictly monotone
in the gap on a small interval, with values straddling the
target. It contributes once, regularly, in the required
extreme, with the sign persisting by continuity. Extra solutions
along a subsequence would converge in their data to a point
of (7) by §§1–2 and are excluded by these same charts. The
argument works on a neighborhood of the target since the
limiting solutions persist there and the compact complement
of their neighborhoods stays away from that value. A finite
cover gives uniformity and constancy on compact target intervals
avoiding the exceptional set. The proof is analytic and is
outside Lean.
