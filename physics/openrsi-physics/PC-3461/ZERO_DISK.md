# Order zero · Exact counts on the enlarged attachment interval

**Extension.** The [order-zero derivative proof](research/detached/zero_band.md) gives the full
angular and prescribed-slope counts down to \(99K_0/100\).
[Lean deductions](LEAN_PROJECTION.md#9-order-zero) cover selected
steps of the earlier argument below.

Use \(\Lambda=-1,\ c=1\) and ordered axes on \([-1,1]\). Set
\[
 b=5/14,\quad m=3/14,\quad q=3m,\qquad K_0=3267/117649,\qquad
 L_0=(1-1/18000)K_0=6533637/235298000 .
\]

**Theorem.** Over \(K\ge L_0\) the entire order-zero space
completed by its affine resonances is a closed disk. Its only
critical point is the homogeneous maximum. At each
\(L_0\le K<K_0\) the completed fiber is a circle with two affine
marks. Removing them gives one open arc of each sign. For
\(K\ge K_0\) there are no non-affine profiles of order zero.

On a circle write \(\mathfrak r=\log(k_R/k_L)\) for the log
ratio of the inward slopes, \(r_a\) for its positive affine value
and \(r_*\) for its maximum. Then \(0<r_a<r_*\). The table counts
non-affine ordered profiles of this order.

| Prescribed ratio | Count | Sign |
|---|---:|---|
| \(|\mathfrak r|<r_a\) | 2 | One of each |
| \(|\mathfrak r|=r_a\) | 1 | \(-\operatorname{sgn}\mathfrak r\) |
| \(r_a<|\mathfrak r|<r_*\) | 2 | Both \(-\operatorname{sgn}\mathfrak r\) |
| \(|\mathfrak r|=r_*\) | 1 | \(-\operatorname{sgn}\mathfrak r\) |
| \(|\mathfrak r|>r_*\) | 0 | |

The width in \(K\) below resonance is more than 43,500 times
[the earlier width](LOW_EVEN.md), since
\(1-\exp(-10^{-8}b^2)<10^{-8}b^2\).
The argument below uses the [variance and chart proof](ZERO_ATTACHMENT.md).
It adds a uniform bound on both free coefficients, a Taylor test
on the surrounding annulus and curvature bounds on the inner disk.

## 1. Capturing the entire level in two coordinates

Use the real chart and notation of [the attachment proof](ZERO_ATTACHMENT.md).
In particular \(E=(G/m-1)/b=h+sp_1+zp_3+X\) with \(X\)
orthogonal to \(1,p_1,p_3\) in \(dx/2\). Put \(\rho^2=s^2+z^2\).
Every non-affine profile under consideration belongs to that
chart by the angular estimate in §5 there. In particular
\(|h|<.165,\ \|X\|<.068\). The entropy estimate there also gives
\[
   \left\langle\frac{E^2}{1+bE}\right\rangle
          \le \frac{1.72\cdot32}{3\cdot18000\,b^2}.
\]
For \(\rho>0\) take \(p=(sp_1+zp_3)/\rho\). It has norm one,
is odd, and \(p^2\le 3+7=10\) by the Legendre bounds. Thus
\(\|p^2-1\|\le3\). Cauchy–Schwarz and parity give
\[
 \rho^2=\langle Ep\rangle^2
 \le\left\langle\frac{E^2}{1+bE}\right\rangle
          \big(1+b(h+\langle X(p^2-1)\rangle)\big)<.096^2 .
\]
The same bound with a uniform strict margin holds at zero radius.
It extends to the two affine marks by [continuation at fixed level](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
and continuity of the coefficients. Indeed the closed parameter
ball of radius .096 is compact and is inside the chart. The
homogeneous resonance is the center. There are no other affine
resonances above the cutoff by the same resonance description.

## 2. Complex bounds

Set \(A=1-x^2,\ R=.197\) and
\[
       \Phi=(K/K_0-1)/b^2,\qquad J=\log(k_R/k_L).
\]
These functions are holomorphic in the complex ball of radius
\(R\) from [the chart construction](ZERO_ATTACHMENT.md#2-a-disk-in-the-first-and-third-coefficients).
Use the difference of the two log series for \(1+\nu(\pm1)\),
where \(Q=bA(1+\nu)\). Since \(|\nu|<.19\), we have
\(|J|\le 2(.19)/(1-.19)<.5\).
For \(\Phi\) we use a deliberately loose bound \(10^8\).

In fact, \(\|E\|_\infty<2\) and the jet equation gives
\[
 \|E'''\|_3\le\sqrt{720}R(1+2b)
     \sqrt{1+.423^2}/(1-.6\cdot.209\cdot.423)<11 .
\]
By the derivative multipliers of the Legendre basis,
\(\|E'\|_1^2\le6(.209)^2+121/60\) and
\(\|E''\|_2^2\le24(.209)^2+121/6\).
At a common point of \(|x|\le1/2\), all three derivatives
of orders \(j=1,2,3\) are at most \(3(.75)^{-j/2}\) times
their weighted norms. The exceptional measure is at most
\(3/9<1/2\). There
\[
 .06<|G|<.4,\quad |G'|<1,\quad |G''|<2,\quad |G'''|<5,\qquad
 |Q|<.5,\quad |Q'|<1,\quad |Q''|<2 .
\]
For \(Q'\) use the Dirichlet estimate
\(b(1+4q\sqrt{.165^2+.209^2})\) on this central interval.
Substitution into the [pointwise formulas for \(P,P',K\)](ONE_DISK.md#3-the-complex-chart-and-its-majorants)
gives \(|K|<10^5\) and the claimed bound. The conserved expression
extends from the germ by holomorphic continuation, with \(G\)
bounded away from zero.

## 3. Exact Taylor coefficients in the actual warp parameters

Use rays \(s=t\lambda/\sqrt3,\ z=\lambda/\sqrt7\).
Write \(Q=b(A+D)\) and \(G'''/G=15b\lambda w\), now with
\(w_0=1\). The amplitude normalization of the attachment proof
is absorbed into \(w\), so the **warp** coefficient \(z\) is kept
fixed as the mode amplitude varies. The identities are
\[
 \begin{aligned}
 E'''&=15\lambda(1+bE)w,\qquad D''=2qE,\quad D(\pm1)=0,\\
 6E''&=-15\lambda\big[(A+D)w'+3(A+D)'w\big],\\
 0&=(A+D)w''+4(A+D)'w'+6Ew,\qquad
 \langle A^3(1+bE)w\rangle=\langle A^3\rangle .
 \end{aligned}
\]
The last normalization follows by projecting \(E'''\) onto the
constant third derivative basis vector. It persists by continuation
at \(\lambda=0\).

At each positive degree integrate \(E'''\) three times. Use the
second equation for \(E''(0)\), prescribe \(3\langle xE\rangle=t\lambda\)
and initially choose zero mean. Compute the Dirichlet solution
\(D\). In the divided equation the linear operator
\(A\partial_x^2-8x\partial_x\) has only the constant kernel on
polynomials. Changing the trial mean of \(E\) by \(a\) adds \(6a\)
to this degree's forcing. Cancel the constant obstruction, invert
on the weight-three orthogonal complement and set the constant
of \(w\) by the normalization. This determines the jets successively.

[The verifier](zero_disk.py) checks the two undivided identities
coefficient by coefficient as polynomials in \(x\), the third
Legendre coefficient, and agreement of the two axis evaluations
of \(K\) through degree 46. At the left axis use
\[
 g=G(-1),\quad a=Q'(-1),\quad p=aG'(-1)+2g(1-g),\quad
 K=2gp[-3a^3(15b\lambda w(-1))/10+2(1-g)(p-g)] .
\]
At the right axis use reversed orientation. The quadratic term is
also checked against the [independent local expansion](BRANCH_TOPOLOGY.md#the-local-maximum-at-order-zero).
At first order in \(\lambda\), the coefficients of \(G'(0)\)
and \(W(-1)\) are \(mb(t-3/2)\) and \(15b\), respectively.
Checking \(t=-1,0,1\) identifies this quadratic identically. At degree \(i\)
interpolate the polynomial in \(t\) of degree at most \(i\)
from \(0,\ldots,i\). Its \(t^j\) coefficient acquires the factor
\(3^{j/2}7^{(i-j)/2}\) in \((s,z)\). Reflection negates both
parameters, so \(\Phi\) is even and \(J\) odd.

## 4. Exclusion and curvature

For each function let \(a_i\) be the sum of the absolute
normalized coefficients at degree \(i\), rounded up. The exact
quadratic check and linear term give
\[
 3.2\rho^2<-\Phi_2<18\rho^2\quad(\rho>0),\qquad
 J_1=-2qs/\sqrt3 .
\]
Both determinant tests for the quadratic form are rational
because the mixed coefficient is a rational multiple of
\(\sqrt{21}\). The sum of \(a_i R^i\) through degree 46 is
below 1 for \(\Phi\) and below .5 for \(J\). Thus the remainders
at radius \(r<R\) are bounded by \(M(r/R)^{47}\) by Schwarz's
lemma on each complex ray, with \(M=10^8+1\) and \(1\), respectively.

At \(r=.096\) the verifier checks
\[
 \sum_{i=4}^{46}a_i r^{i-2}+M(r/R)^{47}/r^2<.2
\]
for \(\Phi\). Each term increases with \(r\), so
\(\Phi<-3\rho^2\) for \(0<\rho\le.096\).
Since \(3(.02)^2>1/(18000b^2)\), every candidate has \(\rho<.02\).

For \(r=.02,\ e=.001\), the Hessian variation from the origin
for either function is at most
\[
  \sum_{i=3}^{46}i(i-1)a_i r^{i-2}
            +2M((r+e)/R)^{47}/e^2<.1 .
\]
Use the product rule and Cauchy's estimate on a complex line in
each real unit direction. Therefore
\[
         6I<-D^2\Phi<37I,\qquad \|D^2J\|<.1,\quad |\nabla J|>.73 .
\]
The superlevel stays away from the boundary of the ball, is
strictly convex and has the origin as its only critical point.
Its image is homeomorphic to it by the actual warp coordinates.
Every lower level through the cutoff is a strictly convex oval,
meeting the affine line \(z=0\) transversely at two marks. The
sign of \(z\) gives the sign of \(W\). The level normal turns
at speed at least \(6/(37r)>.1/.73\), faster than the direction
of \(\nabla J\), whose winding is zero. The normal turns once.
Thus \(J\) has exactly two simple extrema on each oval. The
[affine transverse signs](AFFINE_SIGN.md#5-exact-signed-counts-throughout-the-upper-strip)
give the table, including the signs at and beyond the affine values.

## Replay and scope

Run from this folder with assertions enabled, python-flint, SymPy
and a C++17 compiler for the first check.

~~~sh
python3 -B low_even.py --order 0
python3 -B zero_attachment.py
python3 -B zero_disk.py
~~~

See the [retained matrix check](low_even_replay.txt), [variance
estimates](zero_attachment_replay.txt) and [Taylor replay](zero_disk_replay.txt).
The [formal deductions](LEAN_PROJECTION.md#9-order-zero) take
the chart and polynomial bounds as inputs. The [subsequent
extension](ZERO_SCHUR.md) treats lower levels through \(159K_0/160\).
