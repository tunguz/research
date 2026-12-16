# Order zero down to 199/200 of resonance

The [order-zero derivative proof](research/detached/zero_band.md) now gives both counting
tables down to \(99K_0/100\).

Use ordered axes, \(\Lambda=-1, c=1\), and averages in \(dx/2\) on
\([-1,1]\). In the notation of [the disk proof](ZERO_DISK.md), put
\[
 b=5/14,\quad m=3/14,\quad K_0=3267/117649,\qquad
 L=\frac{199}{200}K_0=\frac{650133}{23529800}.
\]

**Theorem.** The whole order-zero space completed by its affine
resonances over \(K\ge L\) is a disk. Its only angular critical point
is the homogeneous maximum. Each \(L\le K<K_0\) gives a circle with
two affine marks and one open arc of each sign after deleting the
marks. There are no non-affine profiles of this order at or above
\(K_0\). The [table for prescribed slope ratio](ZERO_DISK.md)
holds on this whole interval, including both tangencies and both
affine values. Any detached component must stay below \(L\).

This multiplies the previously certified width in \(K\) by 90.
The main step is to retain a **square of the warp error** in the
integral inequality. A first estimate narrows the range of the
metric factor. Repeating the comparison with this information gives
enough control to use the variance chart. We also compute the Taylor
series of the mean warp to reduce the required radius before using
the angular Taylor series.

## 1. Three bounds from one pointwise inequality

Write \(A=1-x^2,\ r=Q/(bA),\ H=\log r,\ P_0=2m(1-m)\), and set
\[
\begin{aligned}
 u&=\log(G/m),&v&=\log(P/P_0),&\psi&=2u+v,\\
 e&=e^u-1=bE,&T&=\langle e\rangle,&\zeta&=-u-2v,\quad t=e^\zeta,\\
 D(y)&=e^y-1-y,& S&=3D(u)+2D(v-u)+D(\zeta).
\end{aligned}
\]
Let \(\eta=1-K/K_0\). Then \(0\le\eta\le\epsilon=1/200\) by
[global rigidity](ORDER_ZERO.md). The fluxes give
\[
 \langle e^{v-u}\rangle=1-3T/11,\quad
 \langle t\rangle=\frac{1-3T/4}{1-\eta},\qquad
 \langle S\rangle=75T/44+\eta\langle t\rangle .
\]
In particular \(T\le44\langle S\rangle/75\). For the lower bound,
use [the inverse mean estimate](ZERO_ATTACHMENT.md#5-consequence-for-the-angular-interval)
with \(a_0=19/44\). The argument there applies at this width since
\((1-\epsilon/2)^3<1-\epsilon\). Thus
\[
 T\ge-\tau=-\frac{\epsilon}{2(1-a_0)-\epsilon},\quad
 m\langle1/G\rangle\le I=\frac{1+a_0\tau}{1-\epsilon/2},\quad
 r\le(1-8m/(3I))/b,\quad
 \langle t\rangle\le t_* =\frac{1+3\tau/4}{1-\epsilon}<1.01.
\]

Use \(R\) from [the spectral identity (6)](ORDER_ZERO.md#3-pointwise-certificate),
where its symbol for the logarithm of the metric factor is \(h=H\).
We may vary the three polynomials of the subtracted total derivative
as long as its boundary values vanish. In each row below we check
\[
                  R\ge a e^2+c S+\delta D(\zeta).                 \tag{1}
\]
The change from the reference angular constant contributes
\(-\eta j t\) to the integrand, where
\(j=8\cdot77(5+45x^2+15x^4-x^6)/(7\cdot1250)\). Thus by
[the integrated comparison](ZERO_ATTACHMENT.md#5-consequence-for-the-angular-interval),
the mean of the right side of (1) is at most \(\eta\langle jt\rangle\).
The mean of \(j\) is \(j_0=1408/875\), its variance is below 1.45
and \(|j-j_0|<3\) by monotonicity in \(|x|\).

Take \(w=\eta(j-j_0)/\delta\). Since \(\delta>3\epsilon\), the
logarithmic dual inequality gives
\[
 w(t-1)\le D(\log t)-w-\log(1-w)
    \le D(\zeta)+\frac{w^2}{2(1-3\epsilon/\delta)}.
\]
Average and cancel the last remainder in (1). This yields
\[
 a\langle e^2\rangle+c\langle S\rangle
    \le \epsilon\left(j_0t_*+\frac{1.45\epsilon}{2(\delta-3\epsilon)}\right).
                                                               \tag{2}
\]
For each next row we use the most recent upper bounds \(U,V\)
for \(\langle e^2\rangle,\langle S\rangle\), respectively. The
[centered Green kernel](ZERO_ATTACHMENT.md#bounds-for-the-bilinear-maps)
has norm \(3m/\sqrt3\) on centered inputs to the map \(E\mapsto r-1\).
Since \(3m/b=9/5\), this gives
\[
 1-\tfrac95(44V/75+\sqrt{U/3})\le r\le
 1+\tfrac95(\tau+\sqrt{U/3}).
\]
We also have \(\max\psi\le3(44V/75)+\sqrt{10V}\). Indeed at a maximum
of \(\log(G^2P)\), the flux gives \(6G+P/G+K/(GP^2)\le4\),
including at either axis. Thus \(G^2P\le G^3(4-6G)\le1/8\)
and \(\psi<2.1\). Apply arithmetic-geometric mean in groups of
four and two, then the cubic Taylor lower bound, to get
\[
 S\ge4e^{\psi/4}+2e^{-\psi/2}-6
 \ge(3/8-\psi/32)\psi^2\ge .30\psi^2.
\]
The mean of \(\psi=3u+(v-u)\) is at most \((3-3/11)T\).
Now apply the [concave maximum bound](ONE_WIDE.md) to \(\psi\),
which is concave by the scalar equations.

## 2. The nine comparisons

All entries in the table are **numerators over 256**. A dash
means that the respective bound is not used.

| Step | Lower \(H\) | Upper \(H\) | Upper \(\psi\) | \(a\) | \(c\) | \(\delta\) |
|---|---:|---:|---:|---:|---:|---:|
| 1 | — | 49 | — | 0 | 12 | 8 |
| 2 | — | 49 | — | 20 | 0 | 20 |
| 3 | −224 | 49 | 448 | 56 | 0 | 12 |
| 4 | −144 | 49 | 448 | 128 | 0 | 16 |
| 5 | −128 | 36 | 448 | 0 | 40 | 8 |
| 6 | −64 | 36 | 224 | 208 | 0 | 16 |
| 7 | −52 | 28 | 224 | 480 | 0 | 16 |
| 8 | −40 | 20 | 224 | 0 | 64 | 16 |
| 9 | −40 | 20 | 176 | 528 | 0 | 16 |

[The verifier](zero_wide.py) checks the applicability of every row
from the preceding estimates by rational arithmetic. For example,
a lower bound \(r\ge r_-\) implies \(H>-h\) if
\(r_-\sum_{i=0}^{12}h^i/i!>1\). The upper bound uses the same
partial sum as a lower bound for the exponential of the proposed
upper endpoint. Step 9 gives
\[
  \operatorname{sd}(G)\le m\sqrt U<.015,\qquad
  \|E\|\le\sqrt U/b<.18 .
\]

Here are the changes to the [original interval verification](ORDER_ZERO.md#4-finite-verification).

* Steps 1–6 use the original polynomials. Steps 7–9 use the exact
  integer arrays `STORAGE` in the verifier, in ascending powers with
  denominator \(10^7\). They have the same parities and the third
  polynomial still vanishes at both ends. The choice of these
  polynomials was guided by numerical optimization. Only the final
  coefficients enter the proof.
* Subtract \(3c,2c,c+\delta\) from the three coefficients of
  \(D(u),D(v-u),D(\zeta)\), and \(a\mu(u)^2\) from the diagonal
  coefficient of \(u^2\), where \(\mu(u)=(e^u-1)/u\). Before
  minimizing in the derivative variable the dependence on \(\mu\)
  is concave, so testing its two endpoints is still sufficient.
* The modified coefficients of the three exponential remainders
  exceed \(0,1/4,1/32\), respectively, on the checked cells. If
  \(u\le-18\) or \(|v|\ge20\), put \(w=\max(v-u,-u-2v)\).
  Then \(w\ge18,\ u^2+v^2\le2w^2\) since \(u<2\).
  As \(D(18)/18^2>32000\), the remainders still dominate
  \(500(u^2+v^2)\). The square subtraction remains in the test
  for this tail. The lower tail \(H\le-12\) when needed is
  unchanged. On finite boxes we skip only those lying strictly
  above the current bound on \(2u+v\).
* The source is generated from the digest-checked
  [C++ implementation](verify_order_zero.cpp) with dyadic literals
  and strict floating-point flags. No sampled inequality is used.

## 3. Shrinking the radius by the mean

By [variance capture](ZERO_ATTACHMENT.md) every non-affine candidate
belongs to the warp chart. Write \(E=h+s p_1+z p_3+X\) as there,
where \(h=\langle E\rangle=T/b\), \(\|X\|<.068\),
and \(\rho^2=s^2+z^2<.18^2\). We use
\(\Phi=(K/K_0-1)/b^2\) and \(J=\log(k_R/k_L)\) as in
[the previous disk proof](ZERO_DISK.md#2-complex-bounds).

The [same recurrence](zero_disk.py) now interpolates all three
functions \((\Phi,J,h)\) to degree 62 on 63 rays. The extra
coefficient is the average of the solved polynomial at each degree.
The mean is even by reflection. The quadratic comparison gives
\(h_2\le.12\rho^2\), by the determinant test for the coefficients of
\[
 h_2=-3s^2/84+(39/308)\sqrt{21}\,sz-(1328/21021)7z^2.
\]
For each function write \(a_i\) for the sum of absolute normalized
coefficients at degree \(i\). On the complex ball of radius
\(R_*=.197\) the bounds are \(10^8,.5,.165\), respectively. The
sums of \(a_i R_*^i\) through degree 62 are below \(1,.5,.045\).
By Schwarz on the complex lines through zero, the errors are at
most \(M(\rho/R_*)^{63}\) with \(M=10^8+1,1,.21\), respectively.
Thus on \(\rho\le r\) the absolute error after the quadratic or
linear part, divided by \(\rho^2\), is bounded by
\[
    B_f(r)=\sum_{i=3}^{62} a_i r^{i-2}
                 +M(r/R_*)^{63}/r^2 .
\]

If \(h\le Z\rho^2\), [projection and Cauchy–Schwarz](ZERO_DISK.md#1-capturing-the-entire-level-in-two-coordinates)
and \(S\ge3b^2 E^2/(1+bE)\) give
\[
 3b^2\rho^2\le [1+b(Zr^2+3\cdot.068)]
       [(75/44)b Z\rho^2+1.01\epsilon].
\]
At \(r=.18\), \(.12+B_h(r)<.165\) gives \(\rho<.142\).
At \(r=.142\) use \(Z=.134\) to get \(\rho<.136\).
All the bounds have uniform strict margins. As in the disk proof
they extend to the two affine marks at each level by continuation,
compactness of the closed parameter ball and continuity of the
actual warp coefficients.

## 4. The remaining annuli and the slope count

Apply \(-\Phi_2\ge3.2\rho^2\) from [the independent quadratic
check](ZERO_DISK.md#4-exclusion-and-curvature). Each row uses
\(3.2-B_\Phi(r)>a\) and \(a y^2>\epsilon/b^2\). Hence
\(\rho\le r\) implies \(\rho<y\) on the specified angular levels.

| \(r\) | \(a\) | \(y\) |
|---:|---:|---:|
| .136 | 2.45 | .127 |
| .127 | 2.86 | .12 |
| .12 | 2.92 | .116 |

At \(r=.116\), the Hessian variation bound
\[
 \sum_{i=3}^{62}i(i-1)a_i r^{i-2}
       +2M((r+.004)/R_*)^{63}/.004^2
\]
is below 3.4 for \(\Phi\) and .38 for \(J\). The Cauchy term
uses the larger complex disk in each real unit direction.
Since the eigenvalues of \(-D^2\Phi(0)\) are between 6.4 and 36,
and \(|\nabla J(0)|>.74\), we get
\[
 3I<-D^2\Phi<40I,\qquad |\nabla J|>.69,\qquad
 \frac{3}{40r}>\frac{.38}{.69}.
\]
The last annulus estimate keeps the whole superlevel away from
the boundary at .116. The superlevel is strictly convex and the
normal of each lower oval turns faster than the direction of
\(\nabla J\). Thus the [same winding and transverse sign
argument](ZERO_DISK.md#4-exclusion-and-curvature) gives exactly
two simple slope extrema and the claimed ordered counts.

## Replay

Run with assertions enabled, python-flint, SymPy and a C++17 compiler.

~~~sh
python3 -B zero_attachment.py
python3 -B zero_disk.py
python3 -B zero_wide.py
~~~

The [new replay](zero_wide_replay.txt) records each generated source
digest and interval visit count. The [Lean deductions](LEAN_PROJECTION.md#9-order-zero)
cover the Schwarz estimates, mean reductions and annulus exclusions
in §§3–4 under explicit hypotheses. The polynomial parts beyond
the leading terms, divided by radius squared, are bounded by
.021 and .013 for the mean and .35, .31 and .27 for the angular
function at the five respective input radii. The verifier checks
these bounds for the hypotheses of `Zero.Wide.Jets`. The chart,
nine interval comparisons, polynomial calculations, derivative
bounds and topology remain external. The diagram for
\(0<K<L\) remains open.
