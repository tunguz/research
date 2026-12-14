# An explicit full-fiber bound in the long near-extremal regime

Use ordered axes in the [negative-Λ problem](MATCHING.md).
The upper root \(m\) is specified by
\[
  K=8m^3(1-m)^2(1-2m),\quad 1/3<m<1/2,\quad
  \gamma=\sqrt{3m-1},\quad \omega=\tfrac12\sqrt{25-35m}.
\]

**Theorem.** Suppose
\[
      0<\gamma\le e^{-10^{16}},\qquad n\gamma\ge10^{15}.            \tag{1}
\]
The entire completed order-\(n\) fiber at \(K\) is a single smooth
circle. Projection to \(K\) is regular everywhere on it. The two
affine resonances cut it into two open arcs, one of each sign. Thus
there is no detached point in this region. The assertion covers
**arbitrary slope ratios**, even at the extremes where the
[explicit interior bound](EFFECTIVE_STRIP.md) does not apply.

The constants are deliberately large. This makes the long case
of [the near-extremal proof](NEAR_EXTREMAL.md) effective. The
[midpoint argument](BOUNDED_CAP.md) handles bounded \(n\gamma\)
and combines with this theorem to give the complete angular
diagram at **all** orders for \(0<\gamma\le e^{-10^{30}}\).
The numerical order threshold over the entire angular range
remains open.

The main new steps are derivative control of the two regular
axis surfaces at fixed scaled times and removing the losses in
\(1/\gamma\) from the central matching. Use the
[effective axis estimates](EFFECTIVE_AXIS.md),
[axis transfer](AXIS_TRANSFER.md) and
[uniform interior transfer](EFFECTIVE_TRANSFER.md). The
[companion](long_cap.py) checks algebra and scalar margins.
The analysis and topology are written proofs outside Lean.

## 1. Two fixed times and the axis data

At each end separately choose inward \(Q_x(0)=1\) and write
\[
 \begin{gathered}
 U=\log(G^2P_{\rm warp}),\quad U_0=\log(2m^3(1-m)),\quad
 X=\log(G/m),\quad h=U_0-U,\qquad ds=dx/\sqrt Q,\quad t=\gamma s,\\
 u=h/\gamma^2,\quad f=X/\gamma^2,\quad P=-u',\quad V=\gamma f',
 \quad q=\gamma\sqrt Q,\quad R=2q'/q,\quad
 d=u(0),\quad \nu=X(0)/\gamma^{3/2}.
 \end{gathered}                                                     \tag{2}
\]
Primes denote \(t\)-derivatives. Our \(u\) has the **opposite**
sign to that in the interior transfer, while \(P\) is unchanged.
Set \(\Omega^2=10/3\). The regular mode coordinates are
\[
 \Gamma=(g,w)=\gamma^{-2}(QG_{xx}/G,Q^{3/2}G_{xxx}/G),\qquad
 \xi=S^{-1}\Gamma,\qquad
 S=\begin{pmatrix}1&-5\gamma/(2\omega)\\0&10m/\omega\end{pmatrix}.
\]
Use the divided direction where \(\Gamma=0\).
On reversal \(R,P,w\) change sign.

Let \(C_0\in(1,12]\) be the oscillator constant in
[the initial velocity calculation](EFFECTIVE_AXIS.md#5-identifying-the-initial-velocity).
Use the oval and the end \(D\)
\[
  0\le d\le7.5,\qquad b=\sqrt{1-2d/15},\qquad
  C_0\nu^2=db,\qquad D=(7.5,0).                                    \tag{3}
\]
For cuts and comparisons take
\[
 B=200,\quad I=10^9,\quad H=10^7,\quad b_*=e^{-10^8}.
\]

Every actual axis pair is within \(e^{-10^{12}}\) in maximum
norm of a point on (3). To see this, the total scaled time
\(\mathcal T\) exceeds \(10^{15}\) by
[the length estimate](AXIS_TRANSFER.md). As in §3 of that proof,
\(u\le4\) on \([6,\mathcal T-6]\). At the midpoint choose the
orientation with \(-P_b\ge0\) in the corrected system there.
Run its comparison with \(v''=.16v\) for \(10^{14}\) units in
place of 800. This gives
\[
  \min u\le4/\cosh(4\cdot10^{13})+3\cdot10^{26}\sqrt\gamma
                  <e^{-3\cdot10^{13}} .
\]
Apply [the squared axis estimate](EFFECTIVE_AXIS.md), truncate
\(d\) at \(7.5\), and choose the nearest sign for \(\nu\).
The fourth power error is below \(e^{-10^{13}}\), allowing the
fourth root even at the ends. In using \(b\) for an actual pair
below, always take it at this truncated height.

## 2. An effective axis map with derivatives

The limiting initial-value equations are
\[
 \begin{array}{lll}
 D_0''=D_0-D_0^2/5,&D_0(0)=d,&D_0'(0)=-C_0\nu^2,\\
 y''=(1-.4D_0)y,&y(0)=0,&y'(0)=1/2 .
 \end{array}                                                        \tag{4}
\]
On the oval,
\(D_0=7.5\operatorname{sech}^2((t+t_d)/2)\) with
\(\tanh(t_d/2)=b\), allowing \(D_0=0\). Write
\(y_D=\tanh(t/2)\operatorname{sech}^2(t/2)\).
Wronskian comparison gives
\[
 y_D\le y\le\tfrac12\sinh t,\qquad
 |y'|\le e^t,\qquad D_0\le30e^{-t}.                               \tag{5}
\]
Indeed the two comparison solutions have the same initial data,
and the lower one stays positive at positive times.

**Axis estimate.** Fix \(200\le L\le I\). At time \(L\), for
initial values within \(e^{-60L}\) of any point of (3), we have
\[
  R=2y'/y+\mathrm{err},\qquad
  P=-D_0'+\mathrm{err},\qquad
  \xi/a=c_L/\sqrt y+\mathrm{err},                                \tag{6}
\]
where \(a=\nu-\nu_{\rm aff}(d)\) and \(a=0\) is the affine
initial locus. The errors and their first two derivatives in
\(d,\nu\) are bounded by \(e^{-1000L}\). In fact the proof gives
\(e^{-10^{13}}\). The real vector \(c_L\) is independent of
the axis data and \(1/2<|c_L|<20\). In the outward orientation
negate \(R,P\) and reflect the second entry of \(c_L\).
Only derivatives in the two initial data are taken. The fast
phase in \(c_L\) can depend on \(\gamma,L\).

Here are details of quantitative holomorphic bounds proving (6).
Center a complex polydisk of radius \(e^{-50L}\) at each
individual real point \((d,\nu)\) of the oval.
On the real oval, \(|D_0'|^2=D_0^2(1-2D_0/15)\le25/3\).
For (4) the initial change in \(D_0,D_0'\) is at most
\(200 e^{-50L}\) on these polydisks, since \(C_0\le12\)
and \(|\nu|<4\). The coefficient in the difference equation
has modulus at most 3 while the height difference is below 1.
Integration of the first-order system and then of the forced
equation for \(y\) shows that the changes in
\(D_0,D_0',y',y/t\) are below \(e^{-35L}\) up to \(L\).
For the last two use (5) in the source for the difference.
In particular \(|D_0|<8,\ |D_0'|<3\) also on the complex disks,
so the later bootstrap bound \(|P|\le30\) has strict margin.
Also \(|y|\ge t e^{-2L}\) by the elementary lower
bound \(y_D\ge t e^{-t}/40\) for \(0\le t\le L\)
when \(t\le20\), and \(y_D\ge e^{-t}\) for \(t\ge20\).

### The inner segment

Write \(v=X_s,\ p=-h_s,\ r=2q_s/q\). Use the regular analytic
germs and flux identities from [the axis proof](EFFECTIVE_AXIS.md).
In the formulas below
\[
 \begin{gathered}
 L_1=2(1-m)e^{-3X-h},\quad J=2(1-2m)e^{3X+2h},\\
 H_1=2G+L_1-2,\quad D_1=6G+L_1+J-4,\qquad
 rp=p^2-3pv+3v^2+D_1 .
 \end{gathered}
\]
Through \(s_0=\gamma^{-1/2}\) impose
\[
 |X+.4h|,\ |v|\le100\gamma^{3/2},\quad |h|\le20\gamma^2,\quad
 |p|\le10^8\gamma^3 .
\]
These hold strictly at zero. Since
\((q/\gamma)_{ss}=(3G-1)(q/\gamma)\) with coefficient of
modulus below \(200\gamma^{3/2}\), integration from slope \(1/2\)
gives (in the respective variables)
\[
  |q/t-1/2|,\ |q'-1/2|\le500\sqrt\gamma,\qquad
  |r/2-1/s|\le10^3\gamma^{3/2}s .
\]
For the last estimate integrate \((s q_s-q)_s=sq_{ss}\).
With \(Y\) the regular reference from the cited oscillator
calculation, \(Z=(X+.4h)/\gamma^{3/2}-\nu Y\) has initial size
at most \(8\sqrt\gamma\), initially zero derivative and satisfies
\[
 Z_{ss}+Z_s/s+\Omega^2 Z
  =\frac{H_1-.4D_1+\Omega^2(X+.4h)
        -(r/2-1/s)(v-.4p)}{\gamma^{3/2}} .
\]
The numerator is bounded by \(10^8\gamma^3(1+s)\) by Taylor's
inequality \(|e^z-1-z|\le|z|^2\) for \(|z|\le1\).
The oscillator norm of \((Z_s,\Omega Z)\) thus stays below
\(10^9\sqrt\gamma\), also for complex parameters by the Hermitian
norm. This improves the first two bounds. In particular
\[
 |X+.4h|,\ |v|\le 50\gamma^{3/2}/\sqrt{\max(1,s)}
\]
by the bounds on \(Y,\sqrt{s/2}Y\) and their velocities in the
cited calculation. The shell gives \(|p|<10^6\gamma^3\):
the right side differs from \(10(X+.4h)^2+3v^2\) by at most
\(10^{10}\gamma^4\) by second-order expansion and the imposed
bounds, and \(|r|\ge1/s\). Integrating \(p\) improves the
height bound. This closes the estimates by continuation.

At \(t_0=\sqrt\gamma\), using that same shell, the estimate for
\(Z\) and the reference energy gives
\[
 |P-C_0\nu^2|\le10^{15}\gamma^{1/4}.
\]
Indeed after multiplication by \(\sqrt{s_0}\) the two scaled
oscillator vectors differ by at most \(10^9\gamma^{1/4}\),
their norms are below 100, and \(r s_0/2=1+O(10^3\sqrt\gamma)\).
The reference energy error in the normalization \(3s_0/2\)
is at most \(100/s_0\).

### The rest of the fixed segment

On \([t_0,L]\) impose
\[
 \begin{gathered}
 t e^{-3L}\le |q|,\quad |q'|\le e^{3L},\quad |u|\le9,\quad
 |P|\le30,\quad |f|,|V|\le e^{4L}/\sqrt t .
 \end{gathered}
\]
The data at \(t_0\) satisfy all these strictly. Set
\(j=f+.4u,\ k=q'/(2q),\ A=\sqrt q\,j\), continuing the square
root from the initial segment. The oscillator equation
[(7) of the inward limit](NEAR_EXTREMAL_LIMIT.md#the-limit-and-its-regularity-in-the-axis-parameters)
gives
\[
 A''+\Omega^2 A/\gamma^2
  =(k'+k^2)A+\sqrt q\,[N-.4(P'+2kP)],
 \qquad N=(H_1+\gamma^2\Omega^2 j)/\gamma^4 .
\]
On the imposed bounds
\[
 |N|+|P'|\le e^{15L}/t,\quad
 |k|\le e^{6L}/t,\quad |k'|\le e^{15L}/t^2 .
\]
Use \(P'=RP/2-(3V^2-3\gamma PV+\gamma^2P^2)\),
\(q''=(3G-1)q/\gamma^2\) and Taylor's inequality.
Since \(|A|\le e^{7L}\), the right side of the oscillator
equation has modulus at most \(e^{30L}/t^2\). Hence in the free
rotation frame \((A,\gamma A'/\Omega)\) changes by at most
\(e^{30L}\sqrt\gamma\). At \(t_0\) this pair differs from
\(\nu(Y_1,Y_{1,s}/\Omega)(s_0)\) by at most
\(10^{12}\gamma^{1/4}\), where \(Y_1=\sqrt{s/2}Y\).
This follows from the inner estimates and
\(\gamma A'=\sqrt q(V-.4\gamma P)+\gamma k A\).
The reference pair rotates freely up to an integrable perturbation
\(1/(4\Omega s^2)\), so its limiting amplitude is
\(\sqrt{C_0/(3\Omega^2)}\), with error below \(10/s_0\).
This proves the improved bounds \(|A|,|\gamma A'|<100\)
and thus also those on \(f,V\).

For the slow variables use the two corrections
\[
 P_b=P+\tfrac32\gamma jV,\qquad q_b=q'+.3\gamma Vq.
\]
Then
\[
 \begin{aligned}
 |u'+P_b|+|q'-q_b|&\le e^{30L}\gamma(1+t^{-1}),\\
 |P_b'+u-u^2/5|+
 |q_b'-(1-.4u)q| &\le e^{50L}\gamma/t^2 .                      \tag{7}
 \end{aligned}
\]
To check the cancellations, use
\[
 \begin{gathered}
 P'=(D_1/\gamma^4-3V^2+3\gamma PV-\gamma^2P^2)/2,\quad
 \gamma V'=-\Omega^2j+\gamma^2 N-\gamma RV/2,\\
 D_1/\gamma^4=-2u+10j^2+.4u^2+\Delta,\qquad
 |\Delta|\le 10^4\gamma^2(1+|f|+|u|)^3 .
 \end{gathered}
\]
The \(j^2,V^2\) terms cancel in \(P_b'\) and the \(f\) term in
\(q_b'\). The remaining errors in the latter are bounded by
\(\gamma^2 |q|(10(1+|f|)^2+|N|)\).
These give (7) directly, using \(t\le L,\ \gamma\le t^2\).

Comparison first in \(u,P_b\), then in \(q,q_b\), with (4) gives
errors below \(e^{80L}\gamma^{1/4}\) also for \(P,q'\).
Indeed the initial errors at \(t_0\) are below
\(10^{17}\gamma^{1/4}\). The two homogeneous difference
propagators cost at most \(e^{5L}\) each by the row sums,
the forcing from the first to the second costs at most \(e^{3L}\),
and the integrated errors in (7) are at most \(e^{52L}\sqrt\gamma\).
This strictly improves the remaining bounds, including that on
\(q\) since \(q'=y'+O(e^{80L}\gamma^{1/4})\) and one uses the
initial relative bound on \(q/t\). The resulting real trajectories
are positive in the log chart, and the complex solutions are
holomorphic in the parameters by regular dependence.

### Dividing through the affine curve

At \(L\) the [shell formulas](EFFECTIVE_TRANSFER.md#2-uniform-coordinates-on-the-energy-shell)
and the oscillator estimate give
\[
 \Big|\xi-\frac{\nu c_L}{\sqrt y}\Big|\le e^{120L}\gamma^{1/4}.
\]
Indeed the two leading terms are \((-\Omega^2 j,-\Omega V)\),
and \(c_L\) is \(-\Omega^2\) times the reference rotating pair
at \(s=L/\gamma\) in its limiting free frame, returned to the
original phase. Its norm is \(\Omega\sqrt{C_0/3}\).
The same bound holds on reversal with the reflected leading vector,
since \(S\) differs from \(\operatorname{diag}(1,\Omega)\)
by at most \(10\gamma\).
At the axis with \(g_0=m e^{\gamma^{3/2}\nu}\) and
\(p_0=2m(1-m)e^{-2\gamma^{3/2}\nu-\gamma^2 d}\),
\[
 \lambda=G_{xx}(0)=K/(2g_0p_0)-2(1-g_0)(p_0-g_0),\qquad
 \big|\lambda/\gamma^{3/2}-(50/27)\nu\big|
                          \le10^5\sqrt\gamma .
\]
This follows by Taylor on \(|d|,|\nu|\le 12\), including complex
arguments. On \(|d|,|\nu|\le10\) the \(\nu\)-derivative of
the error has the same bound by Cauchy. Thus there is one
simple affine root \(|\nu_{\rm aff}|\le10^5\sqrt\gamma\)
depending holomorphically on \(d\), and for real inputs
\(\operatorname{sgn}\lambda=\operatorname{sgn}a\).
Replace \(\nu\) by \(a\) in the mode comparison at the cost of
increasing the error bound to \(e^{130L}\gamma^{1/4}\).
The resulting error vanishes when \(a=0\) in the polydisk
by uniqueness of the affine germ. For a point in the half polydisk
write \(\rho=e^{-50L}\). If \(|a|\le\rho/4\), the entire segment
in the \(\nu\)-variable from this point to the affine root at
the same \(d\) stays in the three-quarter disk. The derivative
of the error there is bounded by \(4/\rho\) times the full-disk
bound by Cauchy. Integrate along that segment before division by
\(a\). For \(|a|>\rho/4\), direct division costs at most \(4/\rho\).
Two further Cauchy derivatives on the quarter polydisk cost
at most \(100 e^{100L}\). For \(R\), first use
\[
 \left|R-2y'/y\right|
 \le 2|q'-y'|/|q|+2|y'||q-y|/(|q||y|)
 \le e^{90L}\gamma^{1/4}
\]
at \(L\), by the estimates on \(q,q'\) and \(|y|\ge L e^{-2L}\).
Now apply Cauchy directly to this difference and to \(P+D_0'\).
These bounds prove (6) with room to spare.

## 3. The middle and the two possibilities

The height at \(B=200\) inward from each end is below
\(10^{-84}\) by (5), (6) and the slow bounds proving (6).
At 198 the same proof gives the value bound, since
\(30 e^{-198}<4\cdot10^{-85}\) and the proof of (6) with
\(L=B\) estimates the slow variables up to the cut. The
height stays below \(10^{-84}\)
between the two earlier cuts by convexity in volume. On the
middle interval, from \(B\) to \(\mathcal T-B\), this implies
\[
 |P|<10^{-81},\qquad
 |f|,|V|<10^{-36},\qquad |R'-2+R^2/2|<10^{-35}.                  \tag{8}
\]
For detail, on the interval trimmed by 198 the corrected logarithmic
slope of [the radial comparison](SCALED_CORE.md#1-a-radial-comparison-independent-of-the-order)
obeys \(z_\tau\le2\gamma^2 e^{-B_0}-z^2/2\).
Here \(|B_0|<.01\) by [the central bounds](EFFECTIVE_AXIS.md#3-estimates-between-the-two-initial-segments).
Comparison from either end, allowing infinite starting values,
gives \(|\widehat r|<6\gamma\) after one more scaled unit
(use \(3\gamma\coth(3\gamma\Delta\tau/2)\)).
Integrate the monotone volume derivative of \(U\) on a quarter
unit as in [(3) of that comparison](SCALED_CORE.md#2-uniform-control-of-the-scaled-height)
to get \(|P|\le20\cdot10^{-84}\). Absorb the mixed term with
\(v\) as there to obtain
\(X^2/2+3v^2/8\le(7|P|+2u)\gamma^4\).
The final assertion follows from \(R'=2-R^2/2+6m(e^X-1)/\gamma^2\).
We shall use the shell and mode bounds of the
[interior transfer](EFFECTIVE_TRANSFER.md) with (8). In particular
where \(|R|\le3\) we have \(\|\xi\|<10^{-32}\).

Call an end **incoming** if \(b\ge b_*\). Otherwise call it
**terminal**. For the former we use (6) at \(I\), and for the
latter at \(B\). Here and below deviations from the oval point
itself cost less than \(e^{-10^{11}}\) at any of these cuts,
including first derivatives. Indeed Cauchy on the polydisks of §2
bounds second derivatives by \(e^{120L}\) on quarter disks.
For (6) the leading terms have sizes below \(e^{6L}\) on
the full disks, so the same bound holds for the divided mode.
The initial distance is below \(e^{-10^{12}}\).

* At an incoming end, in its inward orientation,
  \(|R(I)-2|< e^{-.8I}\).
  To see this put \(J(t)=e^{-t}(y+y')/2\).
  The [pulse calculation](AXIS_TRANSFER.md#4-exclusion-and-the-larger-slope-axis)
  gives \(J(t)\ge J(\infty)=b(1+b)^2/16\).
  Integration of \((y'-y)'+(y'-y)=-.4D_0y\) gives
  \(|y'-y|\le4\) by (5). Thus \(y(I),y'(I)> b e^I/32\).
* At a terminal end, \(R\) in the inward orientation is less
  than \(-1\) from \(B\) to \(B+2H\). Indeed the initial pair
  differs from \(D\) by at most \(10 e^{-5\cdot10^7}\), and
  \(D_0\) on the oval is just the \(D\) pulse translated by
  \(t_d=2\operatorname{arctanh}b\le3 b_*\).
  Thus its difference from that pulse is below \(30b_*\).
  For the equation of \(y\) the propagator on any
  subinterval has norm at most \(e^{\Delta t+12}\) by
  \(|1-.4D_0|\le1+12e^{-t}\). Hence
  \(|y-y_D|+|y'-y_D'|<e^{2t+50}b_*\) there.
  Since \(y_D\ge e^{-t},\ y_D'/y_D=-1+O(10e^{-t})\),
  (6) proves the claim. The approximation here is at the
  actual oval point, so no estimate on a complex disk extending
  from \(D\) to that point is needed.

By (8) any crossing of \(R=0\) in the middle is strictly upwards.
Starting at an incoming cut, comparison with the two nearby
positive roots of \(2-R^2/2=\pm10^{-35}\) gives
\(|R-2|<10^{-30}\) up to the terminal cut. In particular there
cannot be two incoming ends. With two terminal ends there is
a unique crossing in the middle, at distance greater than \(2H\)
from each terminal cut. In either outward direction from that
crossing, comparison as in [the central trajectory proof](SCALED_CORE.md#4-the-radial-trajectory-and-the-order-count)
gives \(|R-2\tanh t_{\rm out}|<10^{-30}\).
Thus one uses either one long transfer with reference 2 or two
with reference \(2\tanh t_{\rm out}\), each of length \(T>H\).
All data are strictly within the contraction and uniqueness
bounds of [the interior theorem](EFFECTIVE_TRANSFER.md#3-contraction-with-explicit-kernels).

## 4. The terminal graph at fixed scaled time

Orient towards the axis. Use the exact affine double-end shot
\(Q=x(1-\gamma^2 x)^2,\ G=1-2m+\gamma^4 x\) in inward unit
slope. Its initial \(P_{\rm warp}=(1-m)^2\) gives
\(|d-7.5|,|\nu|<100\sqrt\gamma\) by Taylor.
At the cut \(B\) it is the [outgoing affine reference](EFFECTIVE_TRANSFER.md#5-the-outgoing-affine-comparison)
with \(b_{\rm out}=-\operatorname{sech}^2(B/2)\), since
\(\gamma\sqrt x=\tanh(t/2)\).
Write its data as \(R_*=R_a(\pi_*), P=\pi_*\). Then
\[
       e^{-B}<-\pi_*< e^{5-B} .
\]

Use the signed radius \(z_e=a|\xi/a|\) with the outward vector
in (6). Let \(\theta_e\) be a local real clockwise angle of
\(\xi/a\). The map \((d,\nu)\mapsto(R,z_e)\) has an inverse
at the affine center giving, on
\(|R-R_*|,|z_e|\le e^{-400000}\), a graph
\[
  P=P_e(R,z_e),\qquad \xi=z_e e_{\theta_e(R,z_e)},\quad
  e_\theta=(\cos\theta,-\sin\theta).
\]
It satisfies
\[
  P_e(R_*,0)=\pi_*,\quad |P_{e,R}|<.01,\qquad
   |P_{e,z_e}|,\ \|D\theta_e\|\le e^{100000}.                   \tag{9}
\]
Every actual terminal axis lies in this graph with deviations
in \(R,P,z_e\) below \(e^{-10^7}\).

Here are details for the inverse. At \(D\) in (4) put
\(\eta=\partial_d D_0\), so \(\eta''=(1-.4D_0)\eta\),
\(\eta(0)=1,\ \eta'(0)=0\), and \(|\eta|,|\eta'|\le e^{B+12}\).
In the outward direction
\[
 \partial_d(-2y'/y)
   =\frac{.8}{y_D(B)^2}\int_0^B\eta y_D^2\,dt .
\]
Since \(D_0'=-7.5 y_D\),
\(y_D'''-(1-.4D_0)y_D'=3y_D^2\).
The integral is \((\eta y_D''-\eta' y_D')(B)/3\), since
\(y_D''(0)=\eta'(0)=0\).
The Wronskian \(\eta y_D'-\eta' y_D=1/2\) shows that its
numerator differs from \(-1/2\) by less than .001:
\(|y_D'+y_D|+|y_D''+y_D'|\le200e^{-2B}\).
Thus the radial derivative has modulus \(>e^{2B}/200\), whereas
the derivative of the outward \(P\) has modulus at most \(e^{B+12}\).
The \(\nu\)-derivatives of (4) vanish at \(D\).
The limiting \(z_e\)-derivative in \(\nu\) is
\(|c_B|/\sqrt{y_D(B)}>1\), the derivative in \(d\) zero.

By (6) these central derivatives change by less than
\(e^{-100000}\) on passing to the actual affine center.
On the ball of radius \(e^{-200000}\) about that center the
first and second derivatives of \(R,P,z_e,\theta_e\) are
bounded by \(e^{80000}\). Indeed the raw bounds for \(R,P,\xi/a\)
and derivatives through order two are \(e^{120B}\) by
§2 and Cauchy, and \(|\xi/a|>1\) throughout by the central
bound. Differentiation of the norm and local angle gives the
stated looser estimate. The central inverse differential has
norm below 2. Applying it to the residual yields a fixed point
map of Lipschitz constant \(<e^{-100000}\) on that ball for
the specified output box, with initial correction at most
\(5e^{-400000}\). The change in the forward differential
is \(<e^{-110000}\) and that of the inverse \(<e^{-100000}\).
This proves (9), including the small \(R\)-derivative by the
central quotient estimate. Actual terminal data are within
\(10 e^{-5\cdot10^7}\) of \(D\), giving the final inclusion
by the same derivative bounds.

## 5. Matching without a loss in the frequency

We record the estimates used after the two end charts are
joined. This is a scaled version of
[the terminal elimination](EFFECTIVE_ENDS.md#5-solving-the-terminal-equations).
Use the transfer data
\[
  (Y_i,z,\theta,\pi),\qquad Y_i=R(0)-R_c(0),\
  \xi(0)=z e_\theta,\quad \pi=P(T).
\]
Here time 0 is the beginning of the transfer and
\(|Y_i|,|z|,|\pi|\le10^{-25}\).
Write \(E=e^{-T/2}\), \(k=\omega/\gamma\), and use
\(\ell=kT\) as length variable. Put \(X_T=\xi(T)/z\)
by linear continuation. The interior estimates give
\[
 \begin{gathered}
 |R_T-R_a(\pi)|<2\cdot10^{-16}E,\qquad
 |\partial_\pi R_T|<.44,\qquad E/40\le |X_T|\le40E,\\
 |\partial_j R_T|,\ \|\partial_j X_T\|\le10^{100} E
       \quad(j=\ell,Y_i,z,\theta),\qquad
 \|\partial_\pi X_T\|\le10^{100} E .                            \tag{10}
 \end{gathered}
\]
For fixed length use Cauchy on the complex domain of the
[transfer proof](EFFECTIVE_TRANSFER.md) of twice the input
radius, applied to the comparison error and to the normalized
mode propagator. For the moving endpoint use
\[
   \partial_\ell R_T=k^{-1}(R'(T)-P'(T)\partial_\pi R_T)
\]
and the corresponding formula for \(X_T\). In the radial
equation subtract the affine value, where the two terms
cancel exactly. The fixed-length Cauchy bound on
\(\partial_\pi(R_T-R_a)\) is \(10^{11}E\). The radial and
\(P\) rows have derivatives below \(10^{40}\) in the state box
by the shell inverse in the transfer proof (Cauchy with radius
\(10^{-10}\) in the small variables and \(1/4\) in \(R\)
near the exit). In the mode row divide its matrix by \(k\)
before taking norms, giving norm below 10. This proves (10)
without any factor \(1/\gamma\).

For fixed lift integer \(j_0\), solve
\[
 z_e=(-1)^{j_0}z|X_T|,\qquad
 \pi=P_e(R_T,z_e),\qquad
 \varphi(T)-\theta_e(R_T,z_e)=j_0\pi_{\rm circ} .               \tag{11}
\]
Here \(\varphi\) is the clockwise angle of \(X_T\) lifted
from \(\theta\), and \(\pi_{\rm circ}\) the circle constant.
The first two equations determine \(\pi\) uniquely on
\(|\pi-\pi_*|\le e^{-500000}\). In fact the inputs of (9) are
inside its domain by (10) and
\(|R_a'|<.43\). The right side has derivative in \(\pi\)
of modulus \(<.01\) and initial correction \(<e^{101000}E\).
Derivatives of the resulting \(\pi\) in \(\ell,Y_i,z,\theta\)
are \(< e^{102000}E\) by (9)–(10). The actual value lies in
this domain by §4.

The length derivative in \(\ell\) of the last left side in
(11) is \(>1/2\), and the derivatives in \(Y_i,z,\theta\)
have modulus below \(10^{110}\). Indeed use
\(|\varphi_T-k|<10^{-9}\) at fixed inputs from
[the angular derivative bound](EFFECTIVE_TRANSFER.md#4-differentiating-the-matching-equations).
For the other derivatives use (10) and \(|X_T|\ge E/40\).
The corrections from \(\pi,\theta_e\) are below \(e^{210000}E\).
Thus locally at any match, including at zero radius with the
divided line condition, (11) gives a smooth length with partial
derivatives in \(Y_i,z,\theta\) bounded by \(10^{111}\) in the
\(\ell\) variable.

Finally let \(S_0(Y_i,\xi(0))\) be the stable value of \(P(0)\)
on the half-line for this reference \(R_c\), and put
\(\Delta=S_0-P(0)\) after (11). Then
\[
 e^{-210}E^2<\Delta<e^{-180}E^2,\qquad
 |\partial_j\Delta|< e^{300000} E^2\quad(j=Y_i,z,\theta).       \tag{12}
\]
Indeed restrict the stable solution to time \(T\). Its terminal
value has modulus below \(10^{-22} E\). Integrate
\(\partial_\pi P(0)\) from the matched \(\pi\) to this value,
using relative error \(10^{-13}\) about a kernel in
\([E^2,2E^2]\), and the size of \(\pi_*\) in §4.
At fixed length and fixed \(\pi\) the absolute difference is
bounded by \(10^{-24}E^2\) also on the larger complex incoming
data domain by the transfer proof. Apply Cauchy there.
For the length derivative use
\(\partial_\ell P(0)=-P'(T)\partial_\pi P(0)/k\)
at frozen inputs. The chain rule now gives (12).

These are local equations at actual solutions. The inverse
coordinate formulas give the full state because the energy
is zero. The volume scale can be fixed by matching \(q\) at
a cut. Ordinary uniqueness then gives a smooth profile, with
the sign and order fixed locally away from the divided mode.
At the divided mode one uses the angular condition itself to
retain the order. Conversely nearby profiles of that order
satisfy the same lifted equations by transversality of the
central crossing when used, and by continuous dependence at
fixed inward times. The maps vary smoothly in \(K\) near each
positive \(K\) here.

## 6. Transversality when one end is incoming

At the incoming cut at \(I\), write \(R_i,P_i,\xi_i\) for the
data, \(Y_i=R_i-2,\ z=a|\xi_i/a|\), and take \(\theta\) the
clockwise angle of \(\xi_i/a\). The remaining scalar equation is
\[
         F=P_i-S_0(Y_i,\xi_i)+\Delta=0 .                        \tag{13}
\]
The issue is to compare its derivatives with those of \(P_i\).

Every actual incoming pair satisfies
\[
 \begin{gathered}
 |\xi_i|<e^{-.44I},\qquad \|D\xi_i\|<e^{.7I},\qquad
 \|DR_i\|<e^{1.12I},\qquad \|D(z,\theta)\|<e^{300I},\\
 d\ge .01\ \Longrightarrow\ |\partial_\nu P_i|>e^{.8I},\qquad
 d\le .1\ \Longrightarrow\
         |\partial_d P_i|_{\ a\ {\rm fixed}}>e^{.8I}.             \tag{14}
 \end{gathered}
\]
We may work at the corresponding oval point by §3. In (4)
any first derivative of \(D_0,D_0'\) is bounded by \(e^{t+30}\)
using the pulse propagator from §3. The derivatives of \(y,y'\)
are then bounded by \(e^{2t+60}\), using the same propagator on
the forced equation. At \(I\), \(y,y'>e^{.9I}/32\).
Thus \(2y'/y\) and \(\nu c_I/\sqrt y\) have derivatives bounded
as stated by (5) and \(|y'-y|\le4\). The estimates for \(z,\theta\)
also follow directly by division in (6) since
\(|\xi_i/a|>e^{-I}\).

At fixed \(d\), the variation \(\partial_\nu D_0\) solves
the same equation as \(y\), with initial slope \(-2C_0\nu\).
Thus \(\partial_\nu(-D_0')=4C_0\nu y'\).
When \(d\ge.01\), \(|\nu|\ge\sqrt{.01 b_*/12}\) on the
corresponding oval, which gives the first lower bound.
For \(d\le.1\), the coefficient \(1-.4D_0\) stays at least
.96. The variation \(\partial_d D_0\) at fixed \(\nu\) starts
with value 1 and derivative zero. Its derivative at \(I\) is
at least \(\sqrt{.96}\sinh(\sqrt{.96} I)\) by comparison.
Holding \(a\) fixed adds at most
\(10^6\sqrt\gamma e^{I+30}\) to the error by the affine root
estimate in §2. This proves (14).

The half-line contraction gives a holomorphic \(S_0\) on the
complex data box of radius \(2\cdot10^{-25}\), bounded by
\(10^{-22}\). It vanishes to second order in \(\xi_i\) for
every \(Y_i\): \(P=0,\xi=0\) is invariant and the first
variation of \(P\) at zero satisfies \(P'=RP/2\), so must
vanish for a bounded variation on the positive half-line.
Thus Cauchy's estimate on smaller disks gives
\[
 |\partial_{Y_i} S_0|\le 10^{90}|\xi_i|^2,\qquad
 \|D_{\xi_i}S_0\|\le 10^{90}|\xi_i|
\]
at our data. By (14) the resulting axis derivatives are
below \(e^{.4I}\). The transfer here has \(T>10^{14}\),
so by (12) the contribution from \(\Delta\) has derivatives
below 1. Consequently neither lower bound in (14) can be
cancelled in (13).

This proves regularity of projection to \(K\). At fixed \(K\),
\(d\) is a local coordinate wherever \(d\ge.01\) on this part,
and \(a\) is one wherever \(d\le.1\). These local conclusions
remain valid at a point with \(b=b_*\), since all estimates
needed at the cuts are strict. In particular a change of which
cuts one uses on other parts of the circle has no effect on
the implicit functions here.

## 7. Two terminal ends

At the central crossing set \(Y_i=0\) for the two outward
transfers. Strengthen the [stable quadratic estimate](EFFECTIVE_ENDS.md#6-two-terminal-matches-from-a-crossing)
at these small \(\gamma\) to
\[
 10^{-8} z^2\le S_0(0,z e_\theta)\le10^{11}z^2,\qquad
                   |z|\le10^{-25}.                             \tag{15}
\]
For the upper bound, including the absolute bound for complex
\(z\), use the weighted contraction there. In detail the norm
\(j=\max(|R-2\tanh t|/10^6,|P|,\|\xi\|)\) on the stable
half-line is at most \(10^3|z|e^{-t/2}\) by the
[weighted iteration](EFFECTIVE_TRANSFER.md#3-contraction-with-explicit-kernels).
The identity
\[
 P(0)=\int_0^\infty
   \exp\left(-\int_0^t R/2\right)(3V^2-3\gamma PV+\gamma^2P^2)\,dt
\]
then gives the upper bound, since the kernel is bounded by 2 and
the quadratic by \(10^4j^2\).

For the lower bound work on \(0\le t\le .001\), with real \(z\).
The matrix of \(\xi\) differs from the clockwise rotation generator
at speed \(k\) by norm at most 6. This follows from the formula
for \(A_c+D\) in the same transfer argument using \(\gamma<.001\).
Variation of constants bounds the deviation from free rotation
by \(.01|z|\). Thus \(\|\xi_2\|_{L^2}>.02 |z|\) for \(z\ne0\),
since \(\int_0^{.001}\sin^2(kt+\theta)\,dt\ge.0005-1/(2k)\).
The shell gives
\[
 |V+w/(4-2G)|<.001|z|,\qquad
 |w/(4-2G)|\ge|\xi_2|/4
\]
when \(z\ne0\). Indeed \(w=10m\xi_2/\omega\),
\(|P|,|\Gamma|,|V|\le10^5|z|\), and the other terms in
the last line of (3) of the transfer proof contain a factor
\(\gamma\). Hence \(\int_0^{.001}V^2>10^{-5}z^2\).
The kernel there exceeds \(1/2\) and the quadratic is at least
\(3V^2/4\). This gives (15), including zero by continuity.
Integration over a fixed scaled interval removes the loss from
integrating over only a fraction of a fast period.

Write the right-oriented central \(\Gamma\) as
\(\rho e_\eta\), \(\rho\ge0\). In the two outward orientations
the radii and directions in transfer coordinates are
\(z_i=\alpha_i(\eta)\rho,\ \theta_i=\theta_i(\eta)\), with
\(1/5\le\alpha_i\le2\) by the bounds on \(S,S^{-1}\).
Choose the actual terminal lifts. The remaining match is
\[
   \sum_i S_0(0,z_i e_{\theta_i})=\sum_i\Delta_i .              \tag{16}
\]
Indeed reversal negates the two \(P\)'s and the second mode
coordinate, determining the entire state by the shell inverse.
In the affine case the stable terms would
vanish, but each terminal contribution in (12) is strictly
positive, also for a divided solution. This rules out the affine case. With
\(E_*=\max_i e^{-T_i/2}\) we get
\[
      e^{-150} E_* <\rho< E_* .
\]
Use (12), (15) and the bounds on \(\alpha_i\). On the half
radius disk the derivative of the holomorphic quotient
\(S_0(0,z e_\theta)/z^2\) has modulus below \(10^{38}\).
Since \(E_*<e^{-H/2}\), the derivative in \(z\) of this
stable value is at least \(10^{-8} z\) at the positive
radii in question, by (15). Thus the left derivative in
\(\rho\) exceeds \(10^{-10}\rho\), whereas the right derivative
has modulus at most \(4e^{300000}E_*^2\) after the lengths are
solved. This is strictly smaller. The angle \(\eta\) therefore
gives a local coordinate at fixed \(K\), and \(K\) is regular
in the surface of completed profiles.

## 8. Connectedness

By [fixed-order compactness](COMPACTNESS.md) the completed fiber
is compact. Sections 6 and 7 prove it is a smooth one-manifold.
The local invertibility estimates have strict margins. Smooth
dependence on \(K\) and the implicit function theorem therefore
give local submersion charts even at equality in (1).
Under (1), \(K<K_n\). Indeed with \(x=3m-1\) the relative
deficit \(1-729K/32\) is between \(3x^2\) and \(5x^2\) for
\(|x|\le.01\) by expansion. Here \(x=\gamma^2\), and the
order-\(n\) homogeneous resonance has
\(x=-10/(3(n+3)(n+4)-8)\) of modulus below \(4/n^2\).
Thus exactly two affine resonances exist, in one connected
component by [the fixed-level paths](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant).

Suppose another compact component contains an incoming end
on some profile. Mark that same end throughout the component
and minimize its \(d\). A minimum is still incoming because
smaller \(d\) gives larger \(b\). The first coordinate assertion
of §6 forces the minimum below .01. Restrict now to the compact
subset with \(d\le .1\), entirely incoming at this end.
At the previous minimum \(|a|<.11/\sqrt{C_0}\), whereas at
\(d=.1\) one has \(|a|>.3/\sqrt{C_0}\), by (3), §1 and
the size of the affine shift. Thus \(|a|\) attains a minimum
with \(d<.1\). It cannot vanish on this component, and cannot
have a positive local minimum since \(a\) is a local coordinate.
This is a contradiction.

On an extra component with both ends terminal the unique
middle crossing varies continuously by (8). The central angle
in §7 has a continuous **real** lift there. In fact use the
unscaled pair \((QG_{xx}/G,Q^{3/2}G_{xxx}/G)\) oriented from
the same left axis on each profile. Its starting direction
has a continuous limit with constant sign because \(G_{xx}\)
at that axis never vanishes on the component. The vector stays
nonzero in the interior by linear uniqueness. Transporting
the initial real argument to the crossing, for example by the
angular differential equation, gives the asserted lift.
Its maximum would contradict the local coordinate property.
This excludes the remaining possibility, proving the theorem.

In particular, at a fixed level with \(0<\gamma\le e^{-10^{16}}\)
one may take the explicit order threshold
\(\lceil 10^{15}/\gamma\rceil\) for full connectedness and
the regular two-sign diagram. The [bounded-time proof](BOUNDED_CAP.md)
covers all remaining orders when \(0<\gamma\le e^{-10^{30}}\).
In particular the full diagram holds for \(K_j\le K<K_*\)
with \(j=10^{5\cdot10^{29}}\). A uniform order threshold
at levels farther from \(K_*\) is still needed.

## Verification

Run the [algebra and scalar checks](long_cap.py) with SymPy and
assertions enabled. See [the saved replay](long_cap_replay.txt).
These checks verify identities and numerical implications in
the estimates. The bootstrap, graph and topological arguments
above are external to Lean.
