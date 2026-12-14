# Global confinement below the odd and even resonances

Use the notation of [the odd confinement theorem](ODD_RIGIDITY.md),
now at **every** \(n\ge197\), with \(l=n+3\ge200\) of either parity.
We keep \(b=10/(3l(l+1)-8),\ m=(1-b)/3\) fixed and use
\(k=\log(K/K_n)\). Here the mean shift is allowed to be negative.
The key is to absorb the angular deficit into a positive replacement
for its square root.

## 1. Result

Take \(0<r\le10^{-12}\), and suppose a regular profile has
\(k\ge-\varepsilon,\ \varepsilon=b^2r\), and admits a mode of order
at most \(n\). Define
\[
 T=\langle e\rangle_x,\qquad \sigma^2=T/b+r,\qquad e=G/m-1.
\]
Then \(\sigma\) is well-defined, taking the positive square root,
and
\[
 \begin{gathered}
 0<\sigma<.000018,\qquad |k|\le7.5 b^2\sigma^2,\qquad
 |T|\le b\sigma^2,\\
 \sigma\le10\sqrt r\quad\text{or}\quad
 \big(n\text{ odd},\quad .889\sigma^2<C_l Z,\quad
 \sigma<10l^{-5/2}\big).
 \end{gathered}                                                   \tag{1}
\]
The phase-coordinate norms obey
\[
 \begin{gathered}
 \sqrt{s^2+Z^2}\le\|F\|_2\le1.6\sigma,\quad
 |\langle F\rangle|\le5\sigma^2,\quad
 \|F_\theta\|_2\le 2l\sigma,\quad
 \|F\|_\infty\le 12l\sigma,\\
 \|U\|_2\le8\sigma,\quad \|U\|_\infty\le l\sigma,\quad
 \|\sqrt d\,U_\theta\|_\infty\le18\sigma,\\
 |\delta|\le1.08\sigma,\quad
 \|a\|_2\le2.17\sigma,\quad
 \|h_1\|_\infty\le2.15\sigma,\quad
 \|h_1/\sqrt d\|_2\le2.63\sigma/\sqrt3.
 \end{gathered}                                                   \tag{2}
\]
Here \(F=f/b,\ U=u/b,\ h_1=t_\theta/t,\ d=1-X^2,\ a=((1-b)e-b\delta)/H\)
and \(s,Z\) are the normalized degrees \(1,l\) of \(F\) in \(X\).
In particular \(\sqrt{s^2+Z^2}<0.000029\).
For the additional sup bounds used by the analytic chart see
[the phase estimates below resonance](PHASE_BELOW.md).

**Lower-order exclusion.** If also \(r\le 1/l\) the order must
be exactly \(n\). Thus the smaller width
\(b^2\min(10^{-12},1/l)\) excludes all lower orders, even with
affine resonances adjoined. The distinction is essential at very
high orders since the logarithmic spacing of consecutive resonances
is [asymptotic](HIGH_ORDERS.md#order-ranges) to \((500/3)l^{-5}\).

## 2. The shifted mean

Use \(A=1-x^2,\ j=3f-2u+k,\ v=u-3f,\ R(y)=e^y-1-y\).
Define
\[
 c_b=\frac{4b+5}{(b+2)(2b+1)},\qquad
 2.49<c_b\le2.5,\qquad a_0=1-bc_b .
\]
From the [integrated identities and Hölder estimate](ANGULAR_SWEEP.md#1-stability-of-the-global-exclusion),
valid with either sign of \(T\),
\[
 \begin{aligned}
 &-1<T<b/(1-b),\qquad
 \langle 3R(f)+2R(v)+R(j)\rangle_x+k=3b c_b T,\\
 &\langle 1/(1+e)\rangle_x\le e^{\varepsilon/3}(1-a_0T),\qquad
 \langle e^2/(1+e)\rangle_x\le b c_b T+\varepsilon .
 \end{aligned}
\]
In particular \(T/b\ge-r/(3c_b)\).
Thus \(\sigma^2>.86r,\ |T|\le b\sigma^2\) and \(|k|\le7.5b^2\sigma^2\).
Substitution gives the two useful bounds
\[
 \langle 3R(f)+2R(v)+R(j)\rangle_x\le7.5b^2\sigma^2,\qquad
 \langle e^2/(1+e)\rangle_x\le2.5 b^2\sigma^2.                  \tag{3}
\]
Also \(\langle 1/(1+e)\rangle_x<1.001\), using \(T/b\ge-r/(3c_b)\).
This suffices for
\(\langle |1/(1+e)-1|\rangle_x\le1.6b\sigma\)
by weighted Cauchy–Schwarz. We have
\(\langle |e|\rangle_x\le1.6 b\sigma\) by the same argument
since \(1+T<1/(1-b)\).

The inherited [upper length estimate](TRANSITION_DIAGRAM.md#9-an-explicit-interval-and-a-finite-order-exclusion)
applies since \(K_n(1-\varepsilon)>0.043895589\).
Thus \(h=H/b=1-\delta>.982\) as in
[the effective calculation](EFFECTIVE_EVEN.md#1-initial-bounds).
It also follows that \(G^2P<.05127\).
To obtain \(\langle e^2\rangle_x\le2.625b^2\sigma^2\),
use \(z=\exp(u)/(1+e)^2\) and
\(S_0=3(1+e)+(2z+z^{-2})/(1+e)-6\).
Then
\[
 \langle S_0\rangle_x=3b c_b T+(e^{-k}-1)\langle e^j\rangle_x
 \le 3b c_b T+6\varepsilon\le7.5 b^2\sigma^2
\]
since \(\langle e^j\rangle_x=1-4mT/\beta<3\) and
\(e^\varepsilon-1\le2\varepsilon\).
Now \(3e^2\le1.05 S_0\) pointwise by
[the mean-square estimate](FINITE_EVEN.md#2-inputs-and-a-stronger-mean-square-estimate).

For the second flux remainder \(D=6mR(f)+\alpha R(v)+\beta R(j)+\beta k\)
the lower bound \(D\ge-\beta\varepsilon\) is sufficient. Indeed
\[
 \langle|D|\rangle_x\le2b\langle u\rangle_x+2\beta\varepsilon
 \le(6-4m/\alpha)bT+2\beta\varepsilon
 \le6b^2\sigma^2 .
\]
Here \(\langle v\rangle_x\le-2mT/\alpha\) from its exponential
mean, and \(2\beta<6-4m/\alpha\). Hence (3) of
[the odd confinement proof](ODD_RIGIDITY.md#2-initial-estimates)
holds with \(|D|\) in place of \(D\), except for the final sup bound
on \(Q u_x\), which we derive after (4).
The \(N\) and energy estimates use just (3) above, and
\(\langle|u|\rangle_x\le8b\sigma\) follows from
\(|v|\le R(v)+\sqrt{2R(v)}\),
\(\|f\|_{2,x}\le\sqrt{2.5}b\sigma\), and \(\sigma^2<1/(1-b)+r\).

## 3. Recovering the spectral comparison

Write \(S_0^*=\sqrt{\log(1+4/b)}\).
The [smoothed test](PHASE_LOWER.md#testing-with-a-smoothed-square-root)
before completing the square now gives
\[
 \delta\ge(1-b)(.76\sigma^2-r-1.73 b S_0^*\sigma).             \tag{4}
\]
Indeed replace the error allowance \(\eta\) of that calculation
by \(2.5 b^2\sigma^2\) using (3). The entire error in
\(\langle(4\sqrt A/\pi-1)e\rangle_x\) is then bounded below by
\(-b[(4.44b+7.8bS_0^*)\sigma^2+1.73 b S_0^*\sigma]\).
The main term \(T=b(\sigma^2-r)\) in the Jensen estimate accounts
for the extra \(-r\) in (4).
Since \(b S_0^*<.0003\) and \(h>.982\), (4) implies
\(\sigma<.155\), and completing the square gives
\[
 h\le1+r+b^2\log(1+4/b)<1.0001 .
\]
We now also have
\(\|Q u_x\|_\infty\le(16+6\sigma)b^2\sigma\le17b^2\sigma\)
by integrating the flux from either endpoint.
The Green kernel bound on \(Q/(bA)-1\) uses only
\(|T|\le b\sigma^2\) and (3). Thus the bounds on \(t,\delta,a,h_1\)
and \(\|F\|_2\le1.74\sigma\) from
[the initial estimates](ODD_RIGIDITY.md#2-initial-estimates) still
apply. In bounding the \(x\)-norm of \(Ha/b\), the cross term is
now \(-2(1-b)(\sigma^2-r)\delta\). For \(T\ge0\) it is at most
\(.0002\sigma^2\) as before. For \(T<0\) one has
\(\sigma^2<r\), so \(|\delta|\le1.08\sigma<.000002\),
also sufficient for that bound.

If \(\sigma^2\le100r\) we already have (1).
Suppose henceforth \(\sigma^2>100r\). In (4) we then have
\(.76\sigma^2-r>.75\sigma^2\). Since \(1.73^2<4\cdot.75\),
\[
 h\le1+b^2\log(1+4/b),\qquad
 -\delta\le1.73 b S_0^*\sigma .
\]
Thus [the two spectral inequalities](ODD_RIGIDITY.md#3-the-two-spectral-inequalities)
apply as follows.

* The upper estimates (4) and (6) there hold unchanged.
  In bounding the mean of \(e\) use \(|\langle te\rangle|=|T|
  \le b\sigma^2\). In testing the second flux use
  \(\langle |D|\rangle/H\) in place of \(\langle D\rangle/H\).
* In the lower estimate (5) there the Jensen main term is
  \(T/b=\sigma^2-r\), so
  \[
   \delta\ge(1-b)(d_l\sigma^2-r+h_l Z).
  \]
  The error terms are unchanged, including those involving
  \(\langle |1/(1+e)-1|\rangle_x\) and the change from \(x\) to \(X\).
* For odd \(l\) the omitted coefficients \(B_l,h_l\) are both zero
  by parity and \(C_l=0\). All Legendre bounds then follow directly
  from [the even-order argument](EFFECTIVE_EVEN.md). For even \(l\)
  use [the exact identity (7)](ODD_RIGIDITY.md#4-exact-cancellation-by-the-bifurcating-family).

Combining gives
\[
 .90\sigma^2<C_l Z+(1+B_m/E_n)r
 \le C_l Z+(1+35/(6l^2))r .
\]
Hence \(.889\sigma^2<C_l Z\), which excludes odd \(l\).
For even \(l\), use \(C_l<4.55l^{-5/2}\) and
\(|Z|\le1.74\sigma\) to get \(\sigma<10l^{-5/2}\).
This proves (1).

## 4. Uniform strong norms

From (1), \(t,h,Q/(bA)>.99995=L_0\).
In [the strong estimates at the resonance](ODD_RIGIDITY.md#5-strong-norms-in-phase-coordinates)
the proof up to and including \(\|D\|_{2,x}\le1950 b\sigma^2\)
now applies with two modifications. Use
\(|\langle te\rangle|\le b\sigma^2\) for the constant coefficient
and bound \(|D|,|k|\) throughout, using §§2–3. To specify the
dependence on \(b\), the intermediate steps are
\[
 \begin{aligned}
 |f|&\le18\sigma(1+\operatorname{arctanh}|x|),\qquad
 |u|\le30 b\sigma(1+\operatorname{arctanh}|x|),\\
 \|N\|_{4/3,x},\ \|D\|_{4/3,x}&\le700 b\sigma^{3/2},\\
 \|u\|_\infty&\le50\sigma,\qquad
 \|f\|_\infty\le1000\sigma,\qquad
 \|u\|_{2,x}\le7.7 b\sigma,\\
 \|f_x\|_{2,x}&\le34\sigma,\qquad
 \|f\|_\infty\le15\sqrt b\,\sigma\le.14\sigma .
 \end{aligned}
\]
These use only \(\sigma<.000018,\ b\le10/(3l^2)\), the mean
and flux bounds and \(L_0\).

There need be no uniform bound on \(\sigma/b\) here. Keep the
two terms in the Hardy inequality separate to obtain
\[
 \begin{aligned}
 \|u_x\|_{2,x}&\le (2/L_0)(2\cdot7.7b+1950\sigma)\sigma,\\
 \|u\|_\infty^2&\le\|u\|_{2,x}^2+4\|u\|_{2,x}\|u_x\|_{2,x}\\
 &\le b\sigma^2
 \left[7.7^2 b+\frac{8\cdot7.7}{L_0}(2\cdot7.7b+1950\sigma)\right]
 <3b\sigma^2\le l^2b^2\sigma^2 .
 \end{aligned}
\]
This proves the claimed sup bound on \(U\).
The \(F_\theta\) estimate follows from
\(H\langle t(1+e)f_\theta^2\rangle\le5.04 b^2\sigma^2\),
using \(1+e\ge1-.14\sigma,\ b\ge3/l^2\).
The \(U\) flux bound follows directly from
\(Q u_x=Hdt u_X\) and \(\|Q u_x\|_\infty\le17b^2\sigma\).
This finishes (2).

## 5. Excluding lower orders on the smaller interval

Assume \(r\le1/l\). By (4), \(h\le1+r+b^2\log(1+4/b)\), so
\[
 E-E_n\ge -l(l+1)r-.004>-1.01l .
\]
Here \(E=10/(3H)\) as before, and we used
\(l(l+1)b^2\log(1+4/b)<.004\).
For every \(j<n\) the gap \(E_n-E_j\) is at least \(2l\).
The harmonic sum of
[the spectral comparison](ODD_RIGIDITY.md#upper-bound-before-separating-the-resonance)
therefore gives
\[
 S=\sum_{j<n}\frac1{E-E_j}\le\frac{.56\log(3l)}{.495l}
 \le 1.15\log(3l)/l,\qquad
 M\sigma S<.001,\qquad M=57\sqrt{\log(3l)} .
\]
Every nonzero vector in the span \(Y_0,\dots,Y_{n-1}\)
with coefficients \(z_j\) has perturbed quadratic form minus
\(E\) times its squared norm bounded above by
\[
 -\sum_{j<n}(E-E_j)|z_j|^2+M\sigma\Big(\sum_{j<n}|z_j|\Big)^2<0
\]
by Cauchy–Schwarz. The nodal trial-space argument excludes any
regular mode of order at most \(n-1\). This proves the corollary.

## Replay

Run the inherited [confinement checks](ODD_RIGIDITY.md#arithmetic-replay)
and then `python3 -B verify_odd_below.py` for the additional numerical
comparisons. The analytic arguments remain outside Lean.
