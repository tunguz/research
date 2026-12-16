# Testing both orientations from one integration

The [order-eight reversal](reversal.md) is a strict **success** for
the larger-slope rule. At the very same match, the two moment
obstruction also excludes a supporting point from either end. There
is a separate all-order check at the equal-slope odd maxima below.

The numerical search farther down this page found no selected-axis
reversal. It has incomplete coverage and cannot establish a sign
for every solution. None of these arguments requires continuing a
singular shot past its cap. They are outside Lean.

## A change of tangent coordinates

Use the [variation identities](variation.md), writing
\[
 U_i=\log(G_i^2P_i),\qquad h_i=-\tfrac12\log P_i,\qquad T=\log K.
\]
Set \(k_L=1\), \(k_R=k\), and let \(\ell\) be the volume length.
Write \(E\) for a scalar left-to-right residual with
\(dE=c\,d\tau_R\), \(c\ne0\), at a regular non-affine match.
Assume \(E_h=\partial_{h_L}E\ne0\), holding \(U_L,T\) fixed.
This condition will be checked for the witness. On the matched
surface use \(U_L,T\) as coordinates. For \(f=U_R,h_R\) put
\[
 f_{|j}=f_j-f_h E_j/E_h,\qquad j=U_L,T.
\]
Any differentiable extension of the right data off this surface works.
The [first variation](../../../ADS_VARIATION.md) gives
\[
 U_{R|U_L}=-1/k,\qquad
 U_{R|T}=\frac{2}{3k}(\ell+1+k).
\]
These recover both the slope and the length. Write
\[
 a=\frac{h_{R|U_L}}{U_{R|U_L}},\qquad
 b=h_{R|T}-aU_{R|T}.
\]
The same matched surface is a graph in right coordinates with
\(dh_R=a\,dU_R+b\,dT\). Indeed \(U_{R|U_L}\ne0\), and the
right-to-left shooting angle vanishes on the graph. Identity (3)
of the [Jacobi calculation](variation.md#derivation) then gives
\[
 d\tau_L=k(E_h/c)(dh_R-a\,dU_R-b\,dT),
\]
because \(k\partial_{h_L}\tau_R=\partial_{h_R}\tau_L\).
This determines the orientation of the normal as well as its line.

Let \(N^{(i)}\) be the normal in [the support calculation](support.md#a-supporting-plane-in-the-initial-jets)
for the integral variation **starting at** end \(i\), in its
own unit-slope normalization. Its components are the log-jet
partials for shooting from the **other** end. Applying the chain
rule to these coordinates gives
\[
\begin{aligned}
 N^{(L)}&=\frac{2\sqrt3}{c}k E_h
       (-2a-b,-a-b-\tfrac12,-b),\\
 N^{(R)}&=\frac{2\sqrt3}{c}
       (2E_U+E_T,E_U-E_h/2+E_T,E_T).
\end{aligned}
\]
In either case for \(N=(x,y,z)\) put
\[
 \dot I_L=y+z,\quad \dot I_J=z,\quad
 A=(z-x)/2,\quad B=(y+2z-A)/2.
\]
The subscript on \(I_L\) labels the density \(P/G\).
For the far end warp \(g_*\), its inward slope \(k_*\) and total
length \(d_*\) in the same normalization, the moments are
\[
 M_0=(-A-(6g_*-2)B)/6,\qquad M_1=d_*M_0-k_* B/6 .
\]
In particular a simultaneous cancellation from the left in this
chart requires exactly \(a=0,\ b=-1/6\).

## Certified values at the order-eight reversal

Use exactly the crossing in [the original certificate](reversal.md).
For \(G_L=1/500,\ D_L/P_L=1.94672598\) and
\(P_L=0.25385238051082804820538\ldots\) the new bounds are
\[
 .00202735<k<.00202736,\qquad
 2.016225<\ell<2.016226,\qquad
 -54.557<a<-54.556,\quad 109.554<b<109.556 .
\]

| Variation from | \(\dot I_L\) | \(\dot I_J\) | \(M_0\) | \(M_1\) |
|---|---:|---:|---:|---:|
| Larger slope, left | (−1144, −1142) | (−760, −758) | (−190, −188) | (−384, −380) |
| Smaller slope, right | (−466300, −466000) | (−310000, −308000) | (−78000, −76000) | (−52000000, −50000000) |

The two modes have opposite signs, \(W_L>0,\ W_R<0\). Thus the
selected side satisfies both \(W_L\dot I_L<0\) and
\(0<\dot I_J/\dot I_L<1\). The unselected side has the reversed
product. The moment bounds are strict on both sides. All these
inequalities persist on an open neighborhood of this profile.

### Enclosures

The [script](adaptive_probe.py) extends the original verifier and
uses its fixed volume cut, degree-112 real tube, terminal germ and
positive multiplier \(2\sqrt3/c=3t^3d\exp(A_{\rm cap})\), where
\(|A_{\rm cap}|<7t\). In particular \(E=RW/G_{xx}-h_{\rm reg}\).
Extend \(U_R,h_R\) by the regular inverse germ of \((G,a,d)\)
at the cut, ignoring its fourth component. This extension agrees
with the actual endpoint on matches.

* Use degree 110 for a complex polydisk of radius \(r=10^{-44}\)
  about the three central jets. The cut satisfies \(|t|<1/80000\),
  \(|RW/G_{xx}|<4,\ |G-.00227|<10^{-5},\ |a-.19|<.01,\ |d|<1\).
  The [axis contraction](../../../UNIFORM_SHOT.md#2-one-regular-equation-at-both-axes)
  applies. Integrating its first two rows to zero changes the first
  two entries by at most \(10,220\) respectively times
  \((1-28/1024)^{-1}/80000\). Hence the reconstructed
  \(|G_R-.00227|<.0002\) and \(|P_R-.19|<.02\).
  Principal logs are holomorphic and each of \(U_R,h_R,E\) is
  bounded by 32 in modulus.
* For point evaluations use Acb steps of degree 176. For the inverse
  germ take a trial axis triple, propagate its series through degree
  58 and add the geometric tail from the original bounds, less than
  \(10^{-105}\). Residuals of the three forward components are
  below \(10^{-98}\) in modulus. The weighted contraction with
  factor \(1/8\) permits errors of \(10^{-96}\) on each initial
  component and \(4\cdot10^{-98}\) on the terminal regular ratio.
  These estimates also hold for complex data by integration on the
  straight radial segment. At the central decimal \(p_*\) the bound
  \(|E|<2\cdot10^{-79}\) and the original strict derivative enclosure
  put the true root within \(10^{-100}\).
* For each \((U_L,h_L,T)\) coordinate the respective log-jet vectors
  are \((1/2,0,-1/2),(1,-2,1),(0,0,1)\). Starting with the jets at
  \(p_*+\delta\) on the same ray, multiply each component by
  \(1+\eta v_j\) for the selected vector \(v\). On
  \(|\delta|,|\eta|\le\rho=r/4\) these jets remain in the polydisk.
  Use the imaginary part at \(\delta=0,\ \eta=i\epsilon\),
  \(\epsilon=10^{-75}\), divided by \(\epsilon\).
  Taylor coefficients are real and bounded by
  \(32/\rho^{i+j}\) for bidegree \((i,j)\). The displacement to
  the true root and the odd terms of order at least three therefore
  give total error at most
  \[
   64(10^{-100}/\rho^2+\epsilon^2/\rho^3)<10^{-8}.
  \]
  The verifier adds this absolute error to all nine entries before
  the tangent operations. It checks \(E_h>0\) and \(U_{R|U_L}<0\).

These steps avoid integrating the very sensitive reflected initial
data all the way back across the profile.

## Equal slopes at every odd global maximum

At the [odd maxima](../../../FINITE_PROGRESS.md), including orders
above 195, both ends satisfy the strict sign, the exact ratio
\(\dot I_J/\dot I_L=1/2\), and \(A=0,\ B\ne0\).
Consequently neither end permits the double moment cancellation.
The tangent coordinates used for the witness are singular at these
maxima, so a separate argument is needed.

First the derivative of the angular **matching residual** \(d\tau_R\)
is nonzero in the three initial jets here. To see this, its kernel
consists of the variations regular to first order at the far cap,
with the slope and terminal location allowed to move. This follows
from the submersive exponent coordinate on the outgoing section.
On that kernel rescale to a fixed interval. This gives an injection
into the space of regular solutions of the linearized two-end
equations, since rescaling back to unit inward slope recovers the
three initial jets.

* For odd orders through 25 the [two-half rank computation](../../../ODD_PEAKS.md#2-certifying-a-maximum-in-both-directions)
  gives a two-dimensional kernel of the six linearized gluing
  equations on eight half-data. The linearized regular germs are
  parametrized by those half-data, so this bounds the dimension by two.
* For larger orders use the [finite phase chart](../../../ODD_EXTEND.md#4-analytic-chart-on-a-larger-ball)
  or [high-order chart](../../../PHASE_CHART.md#1-variables-and-projected-equations).
  Every regular linearized variation obeys the differentiated
  projected fixed point equations. Indeed the changes to phase
  coordinates are regular on both ends after extracting the simple
  zeros of \(Q\). The projected equations come from the field
  equations by linear projections and algebra. The eigenvalue
  equation also differentiates, since the varied nonzero mode
  solves the linearized eigenfunction equation with regular boundary
  data and the reference eigenvalue is simple. Equivalently,
  pairing this equation with the reference eigenfunction gives the
  derivative of that simple eigenvalue. These implications only
  use necessary equations for the variation. If both parameter
  variations \(ds,dZ\) vanish, the remaining linearized variables
  are fixed by the derivative of the fixed point map. At its fixed
  point that derivative has norm strictly below one in the
  [infinitesimal disk metric](../../../PHASE_CHART.md#existence-uniqueness-and-analytic-dependence).
  Thus all variables vanish. Reconstruction on the fixed interval
  then gives the zero variation. The dimension is again at most two.

At a maximum the differential of \(T\) on this regular matching
surface vanishes. Therefore the nonzero normal \(N\) is
\(\lambda(1,1,1)\) in log jets. Increasing \(K\) with \(g,p\)
fixed enters the high side of the
[open partition](../../../NODAL_DOMAINS.md#2-two-open-sets-for-each-order).
Indeed above the maximum there are no completed matches of this
order, since its affine resonances have \(K\le K_n<M_n\).
The unsigned strip there is connected and contains escaping shots
by taking \(g\) close to 1 and \(p=1\), using positive initial
\(G_x\). Thus the high side is the whole upper strip. Its local
sign is \(\tau_R W_R<0\) by the
[cap orientation](README.md#proof-of-the-equivalence), so
\(\lambda W_R<0\). It follows that
\(\dot I_L=2\lambda,\ \dot I_J=\lambda,\ A=0,\ B=3\lambda/2\).
Reflection gives the result at both ends. By continuity these
strict signs and noncancellations hold near each maximum too, with
the ratio then close to \(1/2\). No uniform neighborhood is claimed.

## Numerical test away from the upper region

The optional scan in [adaptive_probe.py](adaptive_probe.py) uses the
two-double integrator and differentiated divided residual of
[rays.cpp](../rays.cpp), with the derivative of the opposite regular
jet retained. The tangent formulas above then give the normal on the
other side without a second full crossing. Each normal is separately
normalized to Euclidean length one with positive direction toward
the high nodal side. In this convention positive \(y+z\) means the
desired strict sign. Indeed the terminal divided phase is a positive
multiple to first order of \(RW/G_{xx}-h_{\rm reg}\), whose
differential is a multiple of the cap angle differential with sign
\(-\operatorname{sgn}W_{\rm far}\) by the cap asymptotics. Thus the
conversion of the two normalized directions includes the relative sign
\((-1)^{n+1}\).

The rays include a grid close to the limiting affine double end,
scaled with \(\exp(-\pi(n+1)/(2k_{\rm osc}))\) as in the
[high-order calculation](limit_sign.md#1-the-two-independent-jet-coordinates),
and a second grid including near-boundary jets. One root is sought by
radial bisection per order and ray. This can bias the directly tested
normal toward a positive radial derivative. When the larger slope is
on the left the selected normal comes from the **opposite** jet
space to that used for bisection. Neither procedure samples every root.

| Order | Retained | Larger slope on left |
|---:|---:|---:|
| 4 | 118 | 50 |
| 5 | 118 | 50 |
| 6 | 112 | 43 |
| 7 | 100 | 32 |
| 8 | 94 | 26 |
| 9 | 85 | 21 |
| 10 | 79 | 16 |
| 12 | 70 | 15 |
| 14 | 49 | 11 |
| 16 | 30 | 10 |
| 18 | 24 | 8 |
| 20 | 19 | 8 |

Of 1,416 attempts, 261 did not yield a polished candidate, 257 more
missed the numerical checks and 898 were retained. The checks include
the phase, relative angular error and midpoint agreement, plus
agreement at degrees 28 and 26 on cuts 12 and 10 of both unit normals,
the logs of the length and slope ratio, and the opposite jets. The
threshold was \(10^{-7}\), with 750 retained under \(10^{-9}\).
An initial \(|3W_L/10|>10^{-14}\) was also required. These are
diagnostics and failures are inconclusive.

* The retained log slope ratios range from about −11.58 to 23.71.
  The smallest absolute value is 0.0222. Exact ties are handled
  separately at the maxima above.
* All three components of the selected normal were positive in every
  retained trial. The ratio \(z/(y+z)\) ranged from about
  \(0.00001983\) to \(0.9998993\). The smaller-slope choice gave
  negative \(y+z\) at \(n=12,14,\ g=.002,\ q=.66667\).
* The simultaneous-moment obstruction requires \(x=z,\ y+2z=0\).
  The minimum observed \(\sqrt{(x-z)^2+(y+2z)^2}\) was about
  0.874 on the selected side and 1.753 on the other side.
* Selecting the **initial jets** by maximal \(g_i|W_i|\) picked
  the left jets 609 times. This agrees with taking the normal in
  the smaller-slope jets except at \(n=8,\ g=.29,\ q=.45\).
  The quantity \(2(1-g_i)p_i z+D_i y\) on those jets remained
  positive. Its minimum divided by \(2(1-g_i)p_i+D_i\) was about
  \(3.53\cdot10^{-6}\). The code checks the recovered mode signs
  against parity. At the certified crossing earlier in this note,
  \(g_R|W_R|>g_L|W_L|\), and the two relevant components of the
  **undivided** right-jet normal \(N^{(L)}\) are strictly negative,
  so this weighted sum cannot vanish there either.
* In 569 trials the smaller-slope end had \(W_i<0\) and always had
  the larger warp. In the remaining 329 it had \(W_i>0\) and
  always had the larger pressure. These are sample observations only.

The numerical failures and the single-root selection preclude a
global inference. In particular the numerical lower bounds in this
section are not certified constants.

## Replay

From the project root, with python-flint and assertions enabled,
first check the witness and then the additional enclosures.

~~~sh
python3 -B research/detached/general/reversal.py
python3 -B research/detached/general/adaptive_probe.py
~~~

The optional numerical scan also uses Clang C++17 and NumPy.

~~~sh
python3 -B research/detached/general/adaptive_probe.py --scan
~~~
