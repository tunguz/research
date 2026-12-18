# A one-sided curvature test in a single tangent direction

Use the [stable half-line problem](slope_contact.md), with \(0<K<32/729\),
and measure the stable surface in \(y=(2\log g,P,D)\) as in the
[short geodesic argument](band_contact.md). Here
\(K=2gPD,\ S=2(1-g)(P-g)-D\). Write
\[
 w=2(1-g),\quad X=(0,1,w),\quad a=(1+w^2)^{-1/2},\quad
 c=wa,\quad e=aX,\quad n=\nabla F/|\nabla F|.
\]
The orientation is the one for which \(XF>0\) is the desired sign.
Put
\[
 \mu=n\cdot e,\quad d=\sqrt{1-\mu^2},\qquad
 W=-X+(n\cdot X)n,\qquad T=\frac{W}{|W|}=\frac{-e+\mu n}{d}.
\]
We only use \(T\) where \(|\mu|<1\). For a unit-speed surface curve
with velocity \(T\), set \(k=\mathrm{II}(T,T)=n\cdot dT/ds\).
These quantities refer to the initial data.

**Theorem.** If \(XF\le0\) anywhere on a regular stable half-line,
then **each row** below has a witness on a positively oriented stable
half-line. At that witness \(u<\mu<v\) and \(\mathrm{II}(V,V)>M\).
Every row is a separate sufficient test for strict positivity by
contraposition. The witnesses can be different.

| \(V\) | \(u\) | \(v\) | \(M\) |
|---|---:|---:|---:|
| \(T\) | 0 | .74 | 425 |
| \(T\) | \(1/16\) | \(11/16\) | 360 |
| \(T\) | \(1/8\) | \(5/8\) | 290 |
| \(T\) | \(1/5\) | .55 | 200 |
| \(T\) | \(1/4\) | .535 | 164 |
| \(T\) | \(1/5\) | \(2/5\) | 120 |
| \(T\) | 0 | \(1/4\) | 165 |
| \(T\) | \(1/16\) | .245 | 120 |
| \(W\) | 0 | .84 | 1024 |
| \(W\) | \(1/16\) | \(11/16\) | 840 |

All witnesses can be required to satisfy
\[
\begin{gathered}
 .0312<g<.3335,\qquad .248<P<1/2,\qquad .134<D<1/2,\\
 P-g>.029,\qquad .365<g+D<.532,\qquad g+P+D>.746,\\
 1/140<K<K_e,\qquad g^2P<7/128,\qquad -.205<S<.268,\\
             -5/8192<D-f_{ij}(g,P)<1/1024.                    \tag{1}
\end{gathered}
\]
The last bound holds on every closed [tile](core_graph.md#1-locating-the-candidate-set)
containing the point. \(K_e\) is the [upper threshold](contact_upper.md).
In the row with \(v=.245\), \(|T+e|^2=2(1-d)<1/16\).
Thus the earlier bound 120 can be tested on just one tangent per
point, with orientation bounded away from zero and only **positive**
normal curvature at issue.

There is also a signed integral obstruction. A nonpositive shot forces
a short arc from some shot with \(\mu=0\) to \(\mu=2/5\), with
\(0<\mu<2/5\) in between, such that
\[
       \operatorname{length}<.00225,\qquad \int k\,ds>.41 .      \tag{2}
\]
The arc has tangent \(T\) throughout and obeys (1).

In the [first-variation representation](contact_integral.md#5-a-common-integral-formula-for-the-curvature-tests)
use derivatives on straight lines in \(y\), as justified in
[the change of coordinates](band_contact.md#4-a-test-with-only-first-variations).
Then
\[
 n=\mathfrak n/|\mathfrak n|,\quad
 \mu=\mathfrak n(e)/|\mathfrak n|,\quad
 \mathrm{II}(V,V)=-\mathfrak b(V,V)/|\mathfrak n|.
\]
Consequently any one row can be used by proving the **lower** bound
\(\mathfrak b(V,V)\ge-M|\mathfrak n|\) on its stated subset of (1).
The [four-direction angle test](finite_angle.md) and
[direct bounds on 40 rectangles](finite_transport.md) exclude
parts of the search for the row with \(v=.245\). The [full angle cover](scale_upper.md)
excludes this entire row, and the larger [negative](scale_blocks.md)
and [positive](scale_shear.md) blocks give direct curvature bounds.
The argument uses computer-assisted results outside Lean.

## 1. Starting at the bottom of the exceptional set

Assume that the [compact set of nonpositive shots](slope_contact.md#1-compactness-and-a-uniform-finite-bound)
is nonempty on one sign of \(S\). Take a minimum of \(K\) on this
set, with subscript 0 denoting this starting point. It has \(\mu=0\).
Indeed a strictly negative value would persist under a small decrease
of \(K\), a free local coordinate on the signed stable graph.
The [candidate bounds](slope_contact.md#7-inside-the-polynomial-band)
in particular give
\[
\begin{gathered}
 1/32<g_0<1/3,\quad 1/4<P_0<1/2,\quad 35/256<D_0<1/2,\quad
 P_0-g_0>1/32,\\
 47/128<g_0+D_0<17/32,\qquad g_0+P_0+D_0>3/4,\\
 15/2048<K_0<K_e,\quad g_0^2P_0<7/128,\quad
 -13/64<S_0<17/64,\quad |D_0-f_{ij}(g_0,P_0)|<1/2048.          \tag{3}
\end{gathered}
\]

Follow the smooth surface field \(T\), starting at this point. Its
initial direction is \(-e\), so \(K<K_0\) for a short positive
interval. On any interval with \(K<K_0\) the minimality gives
\(\mu>0\). This is the source of the one-sided test.

Use a new parameter \(r\) with \(dr/ds=d\) and initial value zero.
Let \(\eta=\mu/d\) and write
\[
 n=\mu e+d\,p,\qquad p=(p_1,-c p_2,a p_2),\qquad p_1^2+p_2^2=1.
\]
Since \(T=-d e+\mu p\), the exact equations along the curve are
\[
 \frac{dy}{dr}=-e+\eta p,\qquad
       \frac{d\mu}{dr}=k-ga^2\mu p_1p_2 .                      \tag{4}
\]
Indeed \(e=\mu n-dT\) gives \(n_s\cdot e=d k\), while
\(e_g=-2a^2(0,-c,a)\) and \(g_s=g\mu p_1/2\).
This identity uses only normal curvature in the specified direction
even though the curve need not be a geodesic.

## 2. A bound on cumulative drift

Work for now while
\[
 0\le\mu\le .84,\qquad
 r\le H=.00177,\qquad
 \int_0^r\eta(\rho)\,d\rho\le\lambda r,\quad \lambda=.445.     \tag{5}
\]
All inequalities here apply to every prefix of the interval being
considered. Initially work with \(31/1024<g<171/512\). Then
\[
 .457<a<.601,\quad .799<c<.89,\quad
 |ga^2\mu p_1p_2|\le .061\mu.
\]
The first coordinate equation gives
\(|\log(g/g_0)|\le\lambda r/2\). Thus \(.0312<g<.3335\),
preserving the starting warp bounds strictly. Both \(P,D\) have
strictly decreased from their initial values at every \(r>0\),
with losses bounded by
\[
      P_0-P\le(.601+.89\lambda)r,\qquad
      D_0-D\le(.89+.601\lambda)r .
\]
Indeed the lower bounds for the losses have coefficients
\(.457-.89\lambda>0\) and \(.799-.601\lambda>0\).
For the volume use \(\log(P/P_0)\le(P-P_0)/P_0\). It gives
\[
 \begin{aligned}
 P_0\log\frac{g^2P}{g_0^2P_0}
 &\le \int_0^r[-a+\eta(P_0 p_1-c p_2)]\,d\rho\\
 &\le r[-.457+\lambda\sqrt{.25+.89^2}]<0 .
 \end{aligned}
\]
Consequently \(K/K_0=\sqrt{g^2P/(g_0^2P_0)}\sqrt{P/P_0}\,D/D_0<1\).
These are cumulative estimates. None requires monotone \(P\) along
the entire curve.

The remaining bounds before the polynomial strip in (1) follow
from (3) and the loss estimates. For \(S\), (4) cancels the
contribution from \(-e\), leaving
\[
 S_r=-\eta\,[g(1+P-2g)p_1+\sqrt{1+w^2}\,p_2].
\]
Thus \(|S-S_0|\le 2.24\lambda H<.0018\). The arclength is at most
\((1+.55\lambda)H<.00225\) by \(1/d=1+\eta\mu/(1+d)\).

**No missing end.** Under (5) a finite positive endpoint of a curve
segment has a limit in the jet variables, since (4) bounds \(dy/dr\).
The estimates put \(K\) in a compact subinterval of \((0,32/729)\).
By [stable compactness](slope_double.md) the only additional limit
besides regular shots is the affine double end. We give a quantitative
check of the two possible limits at \(S=0\). The
[limiting normal formulas](limit_sign.md#6-reduction-at-extreme-slopes-to-a-stable-section-derivative)
from the earlier proof give, up to scale, the following covectors in
\(y\).
\[
\begin{array}{ll}
 (2g,\ 4/(1+g),\ 4/(1-g)^2)
    &\text{at the double end},\\
 (4g-1,\ 1/(1-g),\ 1/(g(1-g)))
    &\text{at a constant shot}.
\end{array}
\]
For the first use \(g=1-2m,\ P=(1+g)^2/4,\ D=(1-g)^3/2\)
in \(-d\log(g^2P)+(1+\alpha)d\log K\), with
\(\alpha=(1-m)/(3m-1)\). For the second use
\(g=m,\ P=2g(1-g),\ D=P(1-2g)\) in
\((6m-2)d\log(g^2P)+dK/(gP^2)\).
Dividing each displayed covector by its last component gives
\((q,t,1)\) with \(|q|\le1/6,\ 1/3\le t\le1\). Therefore at
either limit
\[
      |\mu|\ge\frac{.457t+.799}{\sqrt{1+t^2+1/36}}>.84.
\]
The minimum on the interval occurs at an endpoint since any
interior critical point is a maximum. This contradicts (5).
At a regular nonconstant limit the smooth field continues the
curve. For \(r>0\) the strict \(K<K_0\) bound prevents return
to \(\mu=0\) under (5).

## 3. A displacement budget

Set \(A=.966,\ B=.417,\ J=.00038\) and
\[
                  C_*=\frac{1}{1024}+J .
\]
We claim that (5) forces (1) and
\[
                  A r-B\int_0^r\eta\,d\rho<C_* .                \tag{6}
\]

For any terminal tile compare its quadratic to one through the
initial point, first changing \(g\) at fixed \(P_0\), then changing
\(P\) at the final \(g\). The total displacements are less than
one mesh width in each coordinate. Use the
[earlier bounds on jumps and derivatives](band_contact.md#3-crossing-the-strip).
Writing
\(L=(D_0-f(g_0,P_0))-(D-f(g,P))\), the loss in the lower estimate
due to both jumps is at most \(J\), since \(P\le P_0\).
Thus
\[
 \begin{aligned}
 L&\ge D_0-D+.28(P_0-P)-1.01|g-g_0|-J\\
  &\ge A r-B\int_0^r\eta\,d\rho-J .
 \end{aligned}
\]
In fact the main coefficient is \(c+.28a>A\), and the error
coefficient is bounded by
\(\sqrt{(a-.28c)^2+(1.01g/2)^2}<B\) by (4).
The loss in the upper estimate is bounded in absolute value using
\[
              L\le D_0-D+2.52(P_0-P)+1.01|g-g_0|+.00191.
\]
These comparisons and (3) give \(-1/32<D-f<1/1024\).
The [two lower strips for all stable shots](band_contact.md#1-a-lower-bound-for-stable-shots-regardless-of-orientation)
therefore imply \(D-f>-1/2048\) except in tile \((0,3)\), where
they give \(D-f>-5/8192\). In particular (1) holds.

Outside that exceptional tile \(L<1/1024\), proving (6).
For a terminal point in \((0,3)\) the initial tile must be
\((1,4)\) by (3) and the displacement bounds. On the \(g\) seam
of these warp rows at \(j=4\) the absolute jump is below .00015
by the exact coefficient test. Adding at most .00001 for the
pressure seam and \(9/8192\) for the two strip widths still gives
less than \(C_*\). This proves (6) in all cases.

For (2) maintain \(0<\mu<2/5\) after departure. Then
\(\eta<.445\), giving (5) automatically up to \(H\).
The continuation argument and \((A-B\lambda)H>C_*\) force a first
hit of \(2/5\) before \(H\). Integration of (4) in arclength gives
\[
 \int k\,ds\ge \arcsin(2/5)-.061(2/5)(.00225)>.41,
\]
using \(\arcsin x\ge x+x^3/6\) for \(0\le x<1\).

## 4. The one-sided comparison

For a row with \(V=T\) set \(q(x)=1,\ R=M+.061\). For \(V=W\)
set \(q(x)=1-x^2\) and
\[
       R=M/[1+(2(1-171/512))^2]+.061 .
\]
Indeed \(\mathrm{II}(W,W)=(1+w^2)d^2 k\).
Until the row has a witness, wherever \(u<\mu<v\) in the region
of (1) the one-sided estimate in (4) gives
\[
                        q(\mu)\mu_r\le R .
\]
Define \(h=J_0/R\), where
\[
 J_0=\int_u^v q(x)\,dx,\qquad
 J_1=\int_u^v q(x)\frac{x\,dx}{\sqrt{1-x^2}} .
\]
For every row the [rational check](bend_normal.py) gives
\[
 h<H,\qquad J_1<\lambda J_0,\qquad
               (A J_0-B J_1)/R>C_* .                           \tag{7}
\]
For \(q=1\), \(J_1=d(u)-d(v)\), and for \(q=1-x^2\),
\(J_1=(d(u)^3-d(v)^3)/3\), where \(d(x)=\sqrt{1-x^2}\).

For precision about continuation, first suppose there is no witness
in the larger open jet region of §2, omitting the polynomial strip.
For \(0\le r\le h\) define \(\psi(r)\) by
\(\int_u^{\psi(r)}q(x)\,dx=Rr\). Integration from the last hit
of \(u\) when \(\mu>u\) gives \(\mu(r)\le\psi(r)\) up to a first
hit of \(v\), which cannot occur before \(h\). This reasoning
allows arbitrary oscillation below \(u\). The increasing function
\(\eta(\psi(r))\) has mean \(J_1/J_0\) over \([0,h]\), so its
mean on every prefix is at most that number. This proves (5).
The strict margins in §2 and continuation there keep the argument
valid through \(h\). But (6) now contradicts the last inequality
in (7). This proves the row without the strip condition.

Finally, use the infimum of the times of strict violations with
\(u<\mu<v\) in that larger region. Up to this infimum the same
estimates hold by continuity. In particular the two strict strip
bounds in (1) hold on every closed tile through that point by §3,
or by (3) if the time is zero. They persist in a neighborhood since
the tiles are finite and closed. Thus there is a strict violation
with all the required conditions, as asserted.

## 5. Bounds for the scalar moment formula

For every unit tangent \(\xi\) on (1), the explicit axis term of
[the scalar moment formula](bend_energy.md#1-notation-and-the-axis-cancellation)
obeys
\[
 \left|n\cdot(0,\xi_P^2/P,\xi_D^2/D)\right|
         \le\tfrac12\sqrt{P^{-2}+D^{-2}}<3.91.                 \tag{8}
\]
Indeed write the vector as \(\operatorname{diag}(0,\xi_P/P,\xi_D/D)\xi\).
Subtract the midpoint of the extreme diagonal entries times the identity
using \(n\cdot\xi=0\). The remaining norm is at most half the spectral
spread, bounded as indicated by Cauchy–Schwarz. This allows opposite
signs for the pressure and radial components.

For the numerical bound use \(P\ge\max(.248,j/16)\) on each
tile. With \(q=1/32\) and the [six coefficients](core_graph.md#1-locating-the-candidate-set)
\((a_0,b_0,c_0,h_0,k_0,l_0)\) of its fit, (1) implies
\[
 D>\max\big(.134,\ a_0+c_0q+l_0q^2
             -|b_0+k_0q|q/2-|h_0|q^2/4-5/8192\big).
\]
This evaluates the lower bound at the high pressure endpoint by
\(f_P<0\). The checker verifies (8) on all 55 tiles.

Every unit-direction row of the theorem also has
\[
                   d(\log K)(T)<-.13 .                       \tag{9}
\]
To see this put \(x=D/P\). On
\(.134/.5\le x\le .5/.248\) and the warp range of §2 we have
\[
 (x+w)^2>1.2^2\big[(1-wx)^2+(1+w^2)/16\big].
\]
The difference is concave in \(x\). At each endpoint of \(x\)
it is either concave in \(w\) or increasing there, since the
linear coefficient is positive. Thus the four corners suffice.
Now \(D\le .5\) gives
\[
 \sqrt{1/4+(a/D-c/P)^2}<(a/P+c/D)/1.2 .
\]
Hence \(d(\log K)(T)\le-(d-\mu/1.2)(a/P+c/D)<-.13\)
by \(0\le\mu\le .74,\ d>.672\). This estimate need not be
imposed on the unnormalized row with \(v=.84\).

## Replay

Run from the problem directory in the same Python environment
as the [lower strip checks](band_contact.py).

~~~sh
python3 -B research/detached/general/bend_normal.py
~~~

The checker uses exact fractions and integer-square-root enclosures.
It imports the earlier polynomial coefficient checks. It relies on
the completed interval runs from the cited proofs for the starting
bounds and the two lower strips.
