# A quantitative interior limit over the entire angular range

The [dyadic estimates](research/detached/general/phase.md#5-effective-orders-for-interior-control)
give this interior comparison for \(n\ge2\cdot10^{10}/\epsilon\),
with at most \(6\cdot10^9/\epsilon\) omitted zeros.

Use the notation and hypotheses of [the effective passage theorem](EFFECTIVE_BAND.md).
Set \(c=2\sqrt{3m-1}\). In these coordinates the limiting trajectories
in [the translation argument](FIXED_K_TAIL.md#1-the-middle-of-a-long-profile)
have \(X=F-\log m=0,\ h=U_0-U=0,\ p=v=0\), with
\[
             r_*(s)=c,\qquad -c,\qquad
                  \text{or}\quad c\tanh(c(s-s_*)/2).
\]

**Theorem.** For \(0<\epsilon\le1\), \(0<K<32/729\), an order
\(n\ge10^{28}\epsilon^{-4}\) forces a single closed interval \(J\)
containing all but at most \(6\cdot10^{27}\epsilon^{-4}\) interior
mode zeros, and **one** of the above trajectories, such that
throughout \(J\)
\[
        |X|,\quad h,\quad |p|,\quad |v|,\quad |r-r_*|<\epsilon .
\]
The trajectory and its translate are chosen once for the entire
interval. The bound is uniform as the two constant roots coalesce.
This controls a portion of the solution which grows with \(n\).
Controlling how this portion attaches to the two regular axes,
including the derivatives needed for matching, remains a separate
part of the [connectivity problem](FULL_PROJECTION.md).

## 1. Small endpoint data force small data everywhere between them

Let \(\delta=10^{-9}\epsilon^2\), \(D_0=2.2\cdot10^{27}\epsilon^{-4}\).
Use \(I\) in the passage theorem, which omits at most 2200 zeros.
It has length at least \(3(n-2201)/4>2D_0\) by zero spacing.
By the integral bound (2) there, the first and last subintervals
of length \(D_0\) each contain a point at which
\[
       |X|,\ h,\ |p|,\ |v|,\ |r^2-c^2| <\delta .
\]
Indeed \(D_0\delta^2>2.1\cdot10^9\).
Let \(J\) run between two such points. The additional number of
omitted zeros is bounded by \(2+8D_0/3\), which gives the claim.

In this section all integrals use \(ds\) on \(J\). Since \(U\) is
concave in the volume coordinate and \(U\le U_0\), we have
\(0\le h\le\delta\) everywhere, with \(\int|p|\le2\delta\).
Use \(p'=rp/2-Z,\ rp=Z+D,\ |r|\le3\) and the endpoint bounds.
We obtain
\[
 \int Z\le5\delta,\quad \int|D|\le11\delta,\quad
 \int p^2\le20\delta,\quad \int v^2\le7\delta,\qquad
 \sup|p|\le9\delta .
\]
In the last estimate use \(\int|p'|\le8\delta\).
The integration by parts for \(H=2G+L-2\) in
[the integral estimate](EFFECTIVE_BAND.md#2-a-uniform-integral-estimate-on-i)
now gives
\[
 \int H^2\le2(26+34\cdot5+9\cdot7/8)\delta<408\delta,\qquad
 \int (v')^2\le2\int H^2+\tfrac92\int v^2<848\delta.
\]
Here \(|H|\le13\) and \(|v|<\delta\) at the two endpoints.
Integrating \((v^2)'=2vv'\) shows \(\sup|v|<13\sqrt\delta\).

Apply (1) of that proof with \(b=h,\ P_0=B/2\) throughout.
Integration by parts in \((r'+r^2/2)h\) costs at most
\(6\delta+3\int|p|\). Therefore
\[
  \int P_0\le(50\cdot11+250\cdot408+12)\delta<103000\delta .
\]
Since \(X^2\le10P_0\), integration of \((X^2)'=2Xv\) gives
\(\sup|X|<75\sqrt\delta\). All these estimates are independent
of the length of \(J\).

## 2. Cancellation of the linear error in the Riccati equation

Direct comparison in \(r'= (c^2-r^2)/2+6(G-m)\) loses precision
for small \(c\). Instead set
\[
 \kappa=\frac{6m}{6-8m}\le1.5,\qquad
 R=(r+\kappa v)e^{-\kappa X/2},\qquad d\tau=e^{\kappa X/2}\,ds .
\]
Since \(v'=H-rv/2\), differentiation gives exactly
\[
       \frac{dR}{d\tau}
       =\tfrac12(c^2 e^{-\kappa X}-R^2)+e^{-\kappa X}f,
 \qquad f=6m(e^X-1)+\kappa H .
\]
Here \(H=2m(e^X-1)+2(1-m)(e^{-3X-h}-1)\), so the coefficient
of \(X\) in \(f\) vanishes. Both arguments have modulus below .01
and \(|e^y-1-y|\le y^2\) on that interval. Thus
\[
   |f|\le(2+4.5\cdot75^2+2\cdot226^2)\delta<130000\delta .
\]
By \(\sqrt\delta<\epsilon/31000\) the two exponential factors
\(e^{\pm\kappa X/2}\) differ from 1 by less than \(.002\epsilon\).
Likewise \(|\kappa X|<.0037\epsilon\) gives
\(|e^{-\kappa X}-1|\le|\kappa X|/(1-|\kappa X|)<.004\epsilon\).
Also \(|R-r|<.007\epsilon\) and
\(\big||R|-c\big|<.008\epsilon\) at the endpoints, the latter
using \(\big||r|-c\big|^2\le|r^2-c^2|\) there.

Define \(a_\pm=c^2(1\pm.004\epsilon)\pm.0003\epsilon^2\).
Then
\[
           (a_--R^2)/2\le dR/d\tau\le(a_+-R^2)/2 .
\]
Whenever \(a_\pm\ge0\), the root \(\sqrt{a_\pm}\) is within
\(.024\epsilon\) of \(c\), by the triangle inequality, the
square-root difference bound and \(c<1.42\).
The upper barrier \(c+.024\epsilon\) bounds \(R\) from above
starting at the left endpoint. Applying the same bound to \(-R\)
in reversed time bounds it from below. If \(c\le.03\epsilon\),
this already puts \(r\) within \(.10\epsilon\) of \(c\).

Otherwise \(a_->0\). Any zero of \(R\) is strictly increasing.
If there is none, reverse orientation when necessary to take
\(R>0\). The constant \(c-.024\epsilon\) is a lower barrier
from the left, giving the constant trajectory. If there is a zero
at \(s_*\), compare forward from it with the two exact solutions
\[
       u\tanh(u(\tau-\tau_*)/2),\qquad u=\sqrt{a_\pm}.
\]
Use the reversed comparison before the zero. For nonnegative time
the derivative of this expression with respect to \(u\) lies in
\([0,2]\) by \(z\,\operatorname{sech}^2 z\le1\).
Also \((\tau-\tau_*)/(s-s_*)\) differs from 1 by at most
\(.002\epsilon\), so replacing the time difference at \(u=c\)
costs at most \(2c\cdot.002\epsilon\), by the same inequality
and integration in the time ratio. Including the change from
\(R\) to \(r\), the total error is less than \(.10\epsilon\).
This proves the uniform comparison on \(J\).

The [rational checks](effective_core.py) verify the constants
([replay](effective_core_replay.txt)). The differential comparisons
and integral estimates here are written mathematics outside Lean.
