# A uniform exclusion for the two detachment tests

Take a finite wing of the [maximum test](ADS_MAXIMUM.md), from the
maximum of \(U=\log(G^2P)\) to a **regular** cap. In volume coordinate
\(x\), put
\[
 Q(0)=1,\quad Q'(0)=r,\quad U'(0)=0,\quad
 Q(T)=0,\quad Q'(T)=-\kappa<0,\qquad
 \Theta=\int_0^T\frac{T-x}{Q(x)}\,dx.
\]
Let \(T_r\) be the derivative of the length when varying \(r\) at fixed
initial \(G,P\), their derivatives and \(K\), allowing the cap to
become singular. This is \(\ell_r\) of the maximum test. We use
\(0<K<32/729\).

**Theorem.** Any one of
\[
 r\le-\sqrt{8},\qquad T\le 43/100,\qquad
 \Theta\le\log(63/50)                                      \tag{1}
\]
implies
\[
 \boxed{\quad \partial_r Q(x)>\tfrac{2}{25}x\quad(0<x<T),
          \qquad T_r>\frac{2T}{25\kappa}.\quad}             \tag{2}
\]
The derivative of \(Q\) is taken at fixed \(x\). The first range
includes every negative initial slope at which comparison with
\(Q''\le4\) alone forces a zero. A sharper integral test, (6) below,
also applies to wings outside (1).

Thus both obstructions in the [band formula](ADS_BAND_TOPOLOGY.md)
require wings with **all three strict reverse inequalities** in (1).
Indeed a detached open component supplies a wing with
\(T_r=-1/(2(3m-1))<-1\) by
[the maximum argument](ADS_MAXIMUM.md#3-consequences-for-open-domains).
For a bounded closed exterior component, including one with empty
interior, use the sequence of [biased wings](ADS_BIASED_WINGS.md)
with bias \(c\to-\infty\) and log angular parameter \(t\) tending to
its upper endpoint strictly between the two cuts. Equation (2) there
gives \(2(1+T_r)/3-U_+'(t)=(U_+-U)(c+O(1))<0\), again yielding
\(T_r<-1\). The same argument supplies a sequence for the open
component. Enlarge the band as in the biased test if necessary.

These exclusions do not establish positivity on every wing.
In particular they leave the possibility of detached components
open. The proof uses rational upper sums in the
[replay](persistent_wings.py), outside Lean.

## 1. The reference wing

Put \(F=\log G,\ H=\log(GP),\ h=(F-H)/2,\ L=P/G,\ J=K/(GP^2)\).
In volume the equations are
\[
 (QF')'=2G-2+L,\qquad (QH')'=4G-2+J,\qquad Q''=6G-2,
 \qquad U''=-U'^2/4-3h'^2 .
\]
Write \(\mu=6G+L+J\). Initially \(\mu=4-3h'^2\) by the energy,
so \(G(0)\le2/3\). Throughout the wing \(G<1\), since on reaching
one the \(F\) flux would be nonnegative and strictly increasing,
contrary to regularity at the cap. Put
\[
 a=\frac{T-x}{Q},\quad v=-U'\ge0,\quad
 \bar G(x)=\frac1{T-x}\int_x^T G,\quad
 \tau(x)=\int_0^x a,\qquad z=v/a.
\]
Here \(\tau\) is an integration variable, independent of the exponent
angle in the maximum test. Integrating the fluxes back from the cap,
\[
 \int_x^T\mu=4(T-x)+Qv,\quad
 f:=\max(|F'|,|H'|)\le 2a+v,\quad
 F'\le2a(1-\bar G),\quad |h'|\le2a(1-\bar G)+v/2 .         \tag{3}
\]
For the last bound use \(G+(L+J)/2=\mu/2-2G\).
Also
\[
 -1\le\frac{a'}{a^2}
     =\frac{\int_x^T (T-s)Q''(s)\,ds}{(T-x)^2}\le2 .
\]
Consequently \(dz/d\tau\le z^2+7z+12\), with \(z(0)=0\).
For \(w=e^\tau<4/3\) comparison with the exact solution gives
\[
 V(w)=\frac{w}{4-3w},\qquad
 z\le3V(w)-3,\qquad
 \int_0^\tau(4+z)\,d\tau\le\log V(w).                       \tag{4}
\]
In the integral bound one may equally start at any later time,
using the corresponding log ratio, by the pointwise estimate.

## 2. Positive response by a Volterra bound

Let \(A=\partial_r Q,\ g=\partial_r F,\ j=\partial_r H\) at fixed
volume. Initially \(A'=1\), and \(A,g,j,g',j'\) vanish. The equations
for the two varied fluxes have right sides
\(2Gg+L(j-2g)\) and \(4Gg+J(g-2j)\), respectively. Hence, with
\[
 N=\max(|g|,|j|),\quad M=4G+3(L+J),\quad
 R(s)=\int_s^T M,\qquad W(s)=\int_s^T (T-y)G(y)\,dy ,
\]
one has
\[
 N(x)\le\int_0^x\frac{f|A|+B}{Q}\,ds,\qquad
 B(x)=\int_0^x MN,\qquad
 A(x)=x+6\int_0^x(x-y)G(y)g(y)\,dy.                           \tag{5}
\]
For a prescribed nonnegative input \(f|A|\), the first inequality
implies \(B(x)\le\int_0^x R(f|A|+B)/Q\) by changing the order of
integration. Thus
\[
 B(x)\le\int_0^x\frac{R(s)f(s)|A(s)|}{Q(s)}
                   \exp\left(\int_s^x R/Q\right)ds .
\]
For \(y\le x\le T\), use \((x-y)/x\le(T-y)/T\) in (5).
Insert both bounds and interchange integrals, extending the inner
upper limits to \(T\) by positivity. This gives
\[
 |A(x)/x-1|\le\int_0^x k(s)|A(s)/s|\,ds,
\quad
 k(s)=\frac{6s f(s)}{T Q(s)}
 \left[W(s)+R(s)\int_s^T\frac{W(y)}{Q(y)}
                   \exp\left(\int_s^y R/Q\right)dy\right].
\]
The apparent singularities are harmless since \(R=O(T-s)\) and
\(W=O((T-s)^2)\) at the regular cap. Gronwall now gives the general
sufficient condition
\[
 \boxed{\quad \mathcal C:=\int_0^T k<\log 2
     \quad\Longrightarrow\quad
    T_r\ge (2-e^{\mathcal C})T/\kappa>0.\quad}              \tag{6}
\]
Indeed \(|A(x)/x-1|\le e^{\mathcal C}-1\). As \(x\uparrow T\)
one has \(A(x)\to\kappa T_r\) by the differentiable
[simple cap expansion](ADS_SPHERE.md#2-singular-cap-coordinates).
In distance \(d=T-x\), the leading term is \(\kappa d\). The
remainder and its parameter derivatives at fixed distance are
\(o(d)\), with distance derivative \(o(1)\), by the positive
exponent gaps. No vanishing derivative of the cap angle or slope
was used.

## 3. A uniform upper sum

Let \(D=e^\Theta\le63/50\). In (6) use \(W(s)\le(T-s)^2/2\),
\(R(s)\le3(T-s)(4+z(s))\) by (3), and (4). In the following
formulas \(w=e^{\tau(s)}\), \(p=e^{\tau(y)}\). Since
\(d\log a/d\tau\in[-1,2]\), integration of \(dx/d\tau=1/a\) gives
\[
 s a(s)\le b:=(w^2-1)/2,\qquad
 (T-s)a(s)\le c:=D/w-1,\qquad
 \frac{T-y}{T-s}\le\frac{D-p}{D-w}.
\]
For the last inequality the density \(dx/dp=1/(p a)\) is
nonincreasing. Thus \(s(T-s)a(s)/T\le bc/(b+c)\).
Substitute in (6) to obtain
\[
 \mathcal C\le
 \int_1^D \frac{3(3V(w)-1)}{w}\frac{bc}{b+c}
 \left[1+(3+9V(w))\int_w^D\frac{D-p}{D-w}
             \left(\frac{V(p)}{V(w)}\right)^3\frac{dp}{p}\right]dw .
                                                                    \tag{7}
\]
The bound increases with \(D\) by positivity and monotonicity at
fixed \(p,w\). At \(D=63/50\) the replay bounds (7) by \(13/20\).
It substitutes \(p=w+u(D-w)\), divides both ranges into 160
equal intervals, and uses upper endpoints in positive increasing
factors and lower endpoints in denominators. In particular
\(bc/(b+c)\) is increasing in both arguments, and \(p\) in both
\(u,w\). Rounding within the upper sum is upwards to multiples of
\(10^{-10}\). As \(e^{13/20}<48/25\), this proves (2) for the
last condition of (1). If \(T\le43/100\), integrating
\(a'/a^2\le2\) from \(a(0)=T\) gives
\(e^\Theta\le(1-2T^2)^{-1/2}\le63/50\) as well.

## 4. An initial-slope test

Suppose \(r\le-\sqrt8\). Then \(Q(x)\le1-\sqrt8 x+2x^2\)
gives \(T\le1/\sqrt2\). By \(F'\le2a\) and the last comparison,
at \(y=x/T\) we have the starting envelope
\[
 G(Ty)\le\min(1,2/(3(1-y))) .
\]
For a nonnegative upper bound \(b(y)\) on \(Q''(Ty)\) set
\[
 C=\int_0^1(1-u)b(u)du,\qquad
 B(y)=\int_0^y u b(u)du+\frac{y}{1-y}\int_y^1(1-u)b(u)du .
\]
Then \(0\le1-\sqrt8 T+C T^2\) and \(Q(Ty)\ge(1-y)(1-T^2B(y))\)
by integration with the two endpoint values. For \(C<2\), using
the previous length bound to select the smaller root gives
\[
 T\le\frac2{\sqrt8+\sqrt{8-4C}},\qquad
 \tau(Ty)\le\int_0^y\frac{T^2}{1-T^2B(u)}du
\]
when the denominator stays positive. The replay checks this
positivity. Given an upper bound \(d\) on \(e^\Theta\), put
\(m_0=\max(0,4d-3d^2)\). Then \(G\ge G(0)m_0\), since for
\(d<4/3\), (3)–(4) give
\[
 G/G(0)\ge e^{2\tau}/V(e^\tau)=4e^\tau-3e^{2\tau}.
\]
Thus \(F'\le2a(1-G(0)m_0)\) gives the next envelope
\[
 G(Ty)\le\min\left(1,\tfrac23
             \exp\left((2-4m_0/3)\tau(Ty)\right)\right).
\]
Here \(g\exp((2-2g m_0)\tau)\) increases in \(0\le g\le2/3\)
in the ranges used, since each upper bound on \(2\Theta\) is
below one.

The replay uses 512 equal intervals for \(y\), setting \(b\) to
six times the envelope at the right endpoint minus two. These
nonnegative steps are integrated exactly for \(B,C\). The integral
for \(\tau\) uses a right sum since \(B\) is nondecreasing. Square
roots in denominators are rounded down and upper bounds rounded
up. The exponential uses nine terms beyond the constant and a
geometric bound on its remaining positive tail. Four passes give
successive bounds on \(e^\Theta\) below \(1.415,1.303,1.272,1.258\).
This finishes (1)–(2).
