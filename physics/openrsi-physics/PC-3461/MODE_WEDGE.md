# A wedge around the affine double end

Use the unit inward volume coordinate and the notation of
[the small mode estimates](SMALL_MODE.md). Fix
\(447/1024\le m\le449/1024\) and put \(a=3m-1\),
\(K=8m^3(1-m)^2(1-2m)\), \(g_D=1-2m\),
\(d=G(0)-g_D\), \(\lambda=G_{xx}(0)\).
On a nonconstant regular stable shot with axis volume ratio
\(0<t\le1/2\) one has
\[
 \begin{aligned}
 |\lambda|\le .0012
   &\ \Longrightarrow\quad |d|<\max(2^{-16},|\lambda|/4),\\
 0<|c|\le1/3000
   &\ \Longrightarrow\quad |\lambda|<5.25\,|c| .
 \end{aligned}                                                   \tag{1}
\]
These are computer-assisted bounds outside Lean. In particular,
given an exclusion of stationary points at fixed \(m,c\) in
\[
 |d|\le d_*,\quad |\lambda|\le\lambda_*,\qquad d_*\ge 2^{-16},
\]
there is exactly one simple regular stable shot in the entire
axis plane at each prescribed signed direction
\[
             0<|c|\le\frac4{21}\min(4d_*,\lambda_*,.0012).
                                                                  \tag{2}
\]
Indeed (1) places every possible shot with \(t\le1/2\) inside the
exclusion. For \(t\ge1/2\) use [the interior count](MIDDLE_FLOW.md).
The [properness argument](SMALL_DIRECTION.md#4-counting-the-whole-direction)
applies unchanged. The count near zero direction is one, and the projection
is locally invertible at every shot throughout (2). This excludes
extra components over this range of directions.

## From the direction to the initial mode

By [the lower bound on the axis volume](FLOOR.md),
\(t>51/1024>e^{-3}\) (use the degree 11 Taylor lower bound for \(e^3\)).
Write \((\bar g,\bar P)\) for the affine jet at the same volume,
so \(g^2P=\bar g^2\bar P=t m^3 L_0\), \(L_0=2-2m\), \(g=G(0)\).
Then
\[
 \bar P=\tfrac12\big(\bar g+\sqrt{\bar g^2+K/(\bar g(1-\bar g))}\big),
 \quad .12<\bar g<.35.
\]
For the lower bound, affine volume is increasing, with value at
\(.12\) less than \(.0492\cdot.0937\) since \(K<.027\).
Use \(m^3L_0>.0937\). For the upper bound use
\(\bar g\le mt^{1/3}\) from [the affine volume derivative](MIDDLE_FLOW.md).

Put \(T=(6-4g)P-2g^2\). At the affine jet,
\(\bar P<.43\) and \(0<\bar T<1.74\).
For either \(B=.43\) or \(B=(1.74+2g^2)/(6-4g)\), one has
\(4g(1-g)B(B-g)>.027\) on \([.12,.35]\).
To check, substitute \(g=(.12+.35x)/(1+x)\) in the difference.
Multiply by \((1+x)^3\) for the first choice, and by
\((6-4g)^2(1+x)^6\) for the second. Each coefficient exceeds
\(.003\). Positivity of \(\bar T\) follows from \(\bar P>\bar g\).

Vary \(h_i=-\tfrac12\log P\) from its affine value at fixed volume.
The segment length is \(\ell=|c|(-\log t)<.001\) in (1).
At signed displacement \(s\), one has \(g=\bar g e^s\),
\(P=\bar P e^{-2s}\), so
\[
  |T'|=|-12P+4gP-4g^2|<6.3 .
\]
Equation (7) in [the small mode proof](SMALL_MODE.md) gives
\(\lambda'-\lambda=T\), starting from zero. Hence
\[
 |\lambda|\le e^\ell\ell(1.74+.0063)<1.75\ell<5.25|c|.
\]

## The center of the linearized problem

This computation explains the parameter choice for the
[axis transfer](D_NEXT_AXIS.md). It is independent of the interval proof.
Use \(w=ax,\ z=1-w,\ D=aQ,\ \mu=(G_x(0)-a^2+3ad)/a^2\).
At the exact double end, \(G=m-az,\ D=wz^2\).
Write \(Y,W,H_j\) for the normalized mode and its integrals in
(3) of [the small mode proof](SMALL_MODE.md) at \(d=\lambda=0\).
For a first variation of the regular axis jet at fixed \(m\),
\[
 \lim_{w\uparrow1}\delta D(w)
   =\delta\mu+\frac{6H_4(1)}{a^3}\delta\lambda
   =-\frac{m(1-m)}{a(2-m)}\delta\log(g^2P).                    \tag{3}
\]
Here the limit refers only to the linearized equations on \(w<1\).

To see this, use the energy \(E_b\) of
[the small mode proof](SMALL_MODE.md#2-controlling-the-oscillation-without-following-the-phase)
with \(b=5/(2\sqrt{10m/a})<1\). As \(w\uparrow1\),
\(\sigma=5/z+O(1)\), \(\omega=\sqrt{10m/a}/z+O(1)\), so
\((\log E_b)_w\le5/z+O(1)\). This gives \(Y=O(z^{-5/2})\),
\(H_1=O(z^{-3/2})\), \(H_2=O(z^{-1/2})\), and both \(H_3,H_4\)
have finite limits. The first equality of (3) follows by differentiating
the recentered formula at any fixed \(w<1\) and then passing to the
limit. Also \(\delta G=O(z^{-1/2})\), \(\delta G_x=O(z^{-3/2})\).
In the variables \(U=\log(G^2P)\), \(h=\log G-U/2\) on the profile,
linearizing \(U_{xx}=-U_x^2/4-3h_x^2\) gives a first order equation
for \(\delta U_x\) with bounded coefficients and \(O(z^{-3/2})\)
forcing. Thus \(\delta U_x=O(z^{-1/2})\), \(\delta U=O(1)\).
In [the pointwise flux](ADS_VARIATION.md#pointwise-first-variation),
only \(U_x\delta Q\) survives at the double end.
There \(U_x=a^2(2-m)/(m(1-m))\), by differentiating
\(L=2-2G+Q_xG_x/G-Q(G_x/G)^2\) on the affine solution.
The flux at the axis is \(-\delta\log(g^2P)\), giving (3).

The kernel of (3) has
\[
   \delta d=\frac{g_D}{(6-4g_D)(1-m)^2-2g_D^2}\,\delta\lambda
\]
by the fixed-volume derivative above. In the coordinates
\((\mu,\lambda)\) it has slope
\(-6H_4(1)/a^3\) for \(\mu\) versus \(\lambda\), approximately
\(-4.21\) at \(m=7/16\) by the jet formula.
These statements alone give no nonlinear error estimate along
the stable locus.

## Finite exclusion away from the center

By the first exclusion of [the small mode estimates](SMALL_MODE.md),
\(|\lambda|\le .0012\) already implies \(|d|<.005\).
[The checker](mode_wedge.cpp) covers both signs over
\(2^i\le |d|\le\min(2^{i+1},.00501)\), \(-16\le i\le-8\),
starting with \(|\lambda|\le.001201\).
Each box intersects the mode interval with
\(|\lambda|\le4\max_{\rm box}|d|\), retaining the entire wedge
\(|\lambda|\le4|d|\). A nonempty box is accepted only by a
finite contradiction. This proves the first implication of (1).

The propagation uses (3) of [the small mode estimates](SMALL_MODE.md),
computing \(\mu\) and \(\nu=\mu+4\lambda\) directly by the secant
formula there. As in [the enlarged transfer](D_ENLARGED.md#6-from-the-axis-to-the-earlier-cut),
the last two polynomial terms of \(D\) are grouped as
\(\nu w^3+\lambda(6H_4/a^3-4w^3)\), and likewise for \(D_w\).
The checker verifies \(|\mu|\le.12\). Up to \(w=1/1024\) continue
while \(.997\le Y\le1,\ -3.37\le W\le-3.28\).
Then \(0\le H_j\le w^j/j!\), giving \(.11<G<.14\) and
\(.9979w\le D\le1.001w\).
The integral \(-W=10 D^{-3}\int_0^w D^2Y\) yields
\[
 3.28<\frac{10\cdot.9979^2\cdot.997}{3\cdot1.001^3}
 \le-W\le\frac{10\cdot1.001^2}{3\cdot.9979^3}<3.37 .
\]
Integration of \(Y_w=GW/a\) closes the initial bounds.

Use the [weighted transfer](D_TRANSFER.md#interval-propagation-and-replay)
without variations. In each step of length \(s\) a proposed tube
for the four integrals gives a positive enclosure of \(G,D\)
and an enclosure of the scaled equation matrix times \(s\)
in the coordinates \((Y,eW)\), with \(e>0\) fixed on that step.
Require its maximum absolute row sum \(L<.2\).
The sup norm of the scaled mode on the step is bounded by
its initial upper bound divided by \(1-L\).
Integrate the first row and then the four integral equations,
requiring strict containment in the proposed tube and storing
their endpoint enclosures. The first two terms after the identity
in the iterated integral series are enclosed by the matrix interval
and half its interval square. The remaining entrywise error is at most
\(L^3/(6(1-L/4))<L^3/5\).
The floating basis is chosen only for conditioning. The interval
inverse is used in each coordinate change.

The stopping tests in the checker use
\[
   R_0=D_w/(2\sqrt D),\quad u=\sqrt D\,G_x/(aG),\quad
   p=\frac{d\log(G^3 L)}{dT}\Big/\sqrt{a/2},
   \qquad T=\sqrt2\,s_{\rm proper}.
\]
They check the necessary conditions in
[§3 of the small mode estimates](SMALL_MODE.md#3-contradictions-on-a-finite-segment).
The bound \(R_0\le2\) suffices for \(r=\sqrt{a/2}R_0\le1\).
The final test also uses the radial condition from
[the enlarged transfer](D_ENLARGED.md#6-from-the-axis-to-the-earlier-cut)
with its \(p\) replaced by \(2p/a\).
Steps or thresholds that fail to certify a decision trigger
refinement. Exhaustion of the subdivision or integration budget
is a failure.

## Replay

Use IEEE binary64 round-to-nearest, gradual underflow, correctly
rounded square root and enabled assertions as in
[the axis transfer](D_TRANSFER.md#interval-propagation-and-replay).
The interval padding here is \(2^{-50}\) times the larger absolute
rounded endpoint plus \(10^{-100}\), covering the operation and
padding errors. Dyadic time steps are exact. Subintervals share
their split point. Approximate weights, basis choices and subdivision
preferences need no certified accuracy.

~~~sh
clang++ -std=c++20 -O3 -Wall -Wextra -Werror -ffp-contract=off -fno-fast-math -frounding-math mode_wedge.cpp -o /tmp/pc3461-mode-wedge
/tmp/pc3461-mode-wedge
~~~

The replay passed all nine magnitude intervals in 5,762 cells
and 107,969,385 accepted time steps, including attempts that
later required subdivision.
