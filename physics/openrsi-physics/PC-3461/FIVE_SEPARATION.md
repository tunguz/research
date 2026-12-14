# Order five · A necessary slope gap and the attached slope counts

Use the ordered interval \([-1,1]\), \(b=5/104\) and the
[order-five chart](FIVE_PATH.md). Let \(D\) denote its attached disk
over \(K\ge L_5=K_5\exp(-10^{-5}b^2)\), and \(C_5\) its maximum.
Write \(k_L=Q_x(-1),\ k_R=-Q_x(1)\).

**Separation.** Every order-five profile at \(K\ge K_5\) outside
\(D\), even if on the same component further down, must satisfy
\[
             k_L+k_R < \frac{415956341}{2163200000}.                 \tag{1}
\]
The known peak lies strictly on the other side. It is the unique
maximum among all order-five profiles with slope sum at or above
this rational threshold. The [global proof](FIVE_GLOBAL.md) now excludes
competitors with any slope sum throughout \(K\ge L_5\).

**Slope counts.** Throughout \(D\), the [signed slope-ratio
table](PHASE_COUNTS.md#counts-when-the-slope-ratio-is-also-prescribed)
holds with \(C_5\) in place of \(M_n\). In particular at every
\(K_5<K<C_5\) the disk supplies two negative profiles at each
interior log ratio, one at each of the two extreme log ratios,
and none outside. The global comparison shows that this disk exhausts the superlevel.

## 1. From the slopes to the inner disk

Write \(T=\langle G/m-1\rangle_x\) for the mean in volume measure,
\(m=(1-b)/3\), \(\sigma^2=T/b\) and \(\Gamma=\log(K/K_5)/b^2\).
For \(K\ge K_5\), the mean identity
\(\langle S\rangle_x+\log(K/K_5)=3bc_bT\) gives \(T\ge0\).
Integrating \(Q_{xx}=6G-2\) yields
\[
             k_L+k_R=4b(1-(1-b)\sigma^2).
\]
Violation of (1) is exactly \(\sigma\le.0105\). The case of
zero mean is the seed by equality in the mean bound. Otherwise,
[real capture](FIVE_PATH.md) puts every such profile in the
holomorphic chart with real radius \(r=\sqrt{s^2+Z^2}\le
1.61\sigma<.017\). The shooting certificate at the peak gives
\(\sigma<.0105\).

We show \(\Gamma<-10^{-5}\) throughout \(.012\le r\le.017\).
Let \(P_j\) be the normalized degree-\(j\) homogeneous polynomials
in the [angular expansion](ODD_EXTEND.md#6-hessian-and-transition-counts),
and \(A_j\) an upper bound on the sum of their absolute coefficients.
The [rational check](five_separation.py) uses the same degree-31
coefficients as the inner disk. It gives
\[
 \begin{aligned}
 P_1+P_2 &\le .158|Z|-16.2Z^2-4.4s^2
       \le .158^2/(4\cdot11.8)-4.4r^2,\\
 \sum_{j=3}^{31}A_j(.017)^j&<.000004,\qquad
 180R^2+\sum_{j=1}^{31}A_j R^j<.084,\quad R=.020 .
 \end{aligned}
\]
The second bound on the last line controls the holomorphic
remainder **as a whole** on each complex line through the origin.
Divide by the 32nd power of the line parameter and use the
maximum modulus principle on radii tending to \(R\).
The absolute error at radius \(r\) is at most \(.084(r/R)^{32}\).
Thus an upper bound for \(\Gamma\) is
\[
   .158^2/(4\cdot11.8)-4.4r^2+.000004+.084(r/R)^{32}.
\]
This is convex in \(r^2\) and strictly below \(-10^{-5}\) at both
endpoints. This proves the annular exclusion, so the candidate is
in the inner disk. Its strict concavity there proves the claimed
uniqueness under the slope condition.

## 2. Rotation of the ratio gradient

Put \(\mathfrak r=\log(k_R/k_L)\). From \(Q=H(1-X^2)t^2\)
and \(dx/dX=t\) we have \(k_{R,L}=2H t(\pm1)\). Consequently
\[
 \mathfrak r=\int_{-1}^1 (t_X/t)\,dX=\int_0^\pi g\,d\theta ,
       \qquad |\mathfrak r|\le\pi\cdot1.14 R
\]
on the complex ball via the analytic integral. In the
[line recurrence](odd_extend_jets.py) the polynomial from
the phase equation at each degree is precisely the coefficient
of \(t_X/t\). Integrating it gives the ratio series. The
[ratio verifier](five_ratio.py) interpolates at 25 integer tilts
from 0 to 24, sufficient for every degree through 24. It checks
oddness in \(s\) and the linear part \(-2(1-b)s/\sqrt3\).

Let \(B_j\) bound the absolute coefficient sum for degree \(j\)
after scaling by \(\sqrt3,\sqrt{17}\) as for the angular calculation.
With \(\rho=.012\), the verifier gives
\[
 \pi\cdot1.14 R+\sum_{j=1}^{24}B_jR^j<.1,\qquad
 \sum_{j=2}^{24}j(j-1)B_j\rho^{j-2}<2 .
\]
The latter bounds the polynomial Hessian on the real disk.
By the preceding maximum modulus argument with order 25,
the remainder has modulus at most \(.1(.013/R)^{25}\) on
radius .013. Cauchy on a complex line of radius .001 through
a real point of radius at most .012 bounds its second derivative
in each real unit direction by \(2\cdot.1(.013/R)^{25}/.001^2<5\).
Hence \(\|D^2\mathfrak r\|<7\) and
\(\|\nabla\mathfrak r\|\ge 2(1-b)/\sqrt3-7\rho>1\).

The angular Hessian has negative eigenvalues of magnitude between
8 and 35 by the [degree-31 calculation](five_path.py) and the
[upper curvature check](five_separation.py). Thus
\(\|\nabla\Gamma\|<.158+35\rho\) and \(7(.158+35\rho)<8\).
The oval normal rotates faster than the nonvanishing ratio gradient.
Their relative angle increases strictly through a full turn, so
there are exactly two nondegenerate ratio extrema. The
[transverse sign proof](AFFINE_SIGN.md#5-exact-signed-counts-throughout-the-upper-strip)
then applies on each oval, including at an affine crossing.

## Replay

Run with python-flint and assertions enabled.

~~~sh
python3 -B five_path.py
python3 -B five_separation.py
python3 -B five_ratio.py
~~~

The recorded [capture](five_path_replay.txt),
[annulus](five_separation_replay.txt) and [ratio](five_ratio_replay.txt)
checks use analysis and computer-assisted arithmetic outside Lean.
