# A transverse test uniform in the frequency and passage time

Consider the regular stable half-lines of
[the fixed-level count](TAIL_STABILIZATION.md) at \(K>0\). We give
a sufficient condition on a finite cut of such a trajectory to verify
transversality in the regular axis plane at fixed \(K\).
This note treats \(0<\gamma\le1/16\), where \(\gamma=\sqrt{3m-1}\)
and \(m\in(1/3,1/2)\) is the upper homogeneous solution. It allows
arbitrarily long stays near the **negative** equilibrium. The estimate
has a factor \(\gamma^2\) on the error in the slow derivative and
uses no smallness condition on a ratio of angular to radial amplitudes.
The [algebra checks](verify_ads_canonical.py) include the changes of
variables and the ranges of the potential derivatives.

## 1. Coordinates and criterion

Use the equations of [the Jacobi field test](ADS_JACOBI.md), with
\(x_s=\sqrt Q\). Put
\[
 \begin{gathered}
 L=P/G,\quad J=K/(G^3 L^2),\quad D_*=6G+L+J-4,\qquad
 L_0=2(1-m),\quad J_0=2(1-2m),\\
 u=\log(G^3L/(m^3L_0)),\qquad y=-\tfrac12\log(P/(mL_0)),\\
 a=\frac{3m}{4-2m},\quad b=\frac{a^2}6+\frac18,\quad
 e=y+a u/3,\quad \chi=a e-bu .
 \end{gathered}
\]
Write \(d=\gamma,\ z=d^2,\ dt=d\,e^\chi ds\). Set
\[
 U=u/z,\quad E=e/z,\quad Z=d E',\quad p=U',\quad
 q=e^\chi\sqrt Q,\quad R=q'/q,\qquad
 D(U,E)=e^{-2\chi}D_*/z^2,\quad D_0(U)=D(U,0)
\]
where primes denote \(t\)-derivatives. The positive constant
factor in \(q\) is free. The exact equations are
\[
 \begin{aligned}
 R'&=D_U/2-R^2,&
 p'&=Rp-3 Z^2=(D-3 Z^2)/2,&
 Z'&=-RZ-D_E/(6d),\\
 &&2Rp&=D+3 Z^2.                                      \tag{1}
 \end{aligned}
\]
For example, in time \(s\), putting \(r=(\log\sqrt Q)_s\),
we have \(r_s+r^2=3G-1,\ u_{ss}+r u_s=D_*,\
 y_{ss}+r y_s=-\partial_yD_*/6\).
The \(R\) equation uses
\(3G-1+\chi_{ss}+r\chi_s=e^{2\chi}\partial_u(e^{-2\chi}D_*)/2\),
with \(e\) fixed on the right. The energy follows from
\(2r u_s=D_*+u_s^2/4+3y_s^2\).
These facts also give (1) with any positive \(d\) and \(z=d^2\)
if one still uses the indicated \(m\) in \(a,b\).
In the criterion below \(d=\gamma\) is essential.

The half-lines considered here approach
\((R,p,U,E,Z)=(1,0,0,0,0)\). In particular \(p\ge0,\ M=-U\ge0\)
by (1) and monotonicity of \(p/q\). Put
\[
 X=U+\tfrac34 z E^2,\qquad
 Y=p+\tfrac32 d E Z+\tfrac34 z R E^2,\qquad
 \Omega^2=6-8m .
\]
A variation \(\delta\) is taken at fixed \(m\). Write
\(N^2=\Omega^2(\delta E)^2+(\delta Z)^2\).

**Theorem.** At a cut \(i\), suppose
\[
 M_i\le2,\qquad p_i\le2,\qquad |E_i|\le1.5,\qquad R_i\le1.2.
                                                               \tag{2}
\]
Then for every variation tangent to the stable graph at this cut
there exists \(\lambda\in[1-0.18M_i,1.01]\) with
\[
 \boxed{\displaystyle
 |\delta Y_i+\lambda\,\delta X_i|
 \le z\,[\,21M_i(|\delta U_i|+|\delta R_i|)
                      +9\sqrt{M_i}\,N_i\,].}                   \tag{3}
\]
In particular, one regular axis variation violating the bound
for the whole indicated range of \(\lambda\) proves a nonzero
gradient in the two axis variables. The time of the cut is allowed
to vary smoothly, since the vector field itself is tangent along
a stable trajectory. The change of time and the state changes in
(1) are regular at the positive equilibrium for fixed \(m\). Thus
the graph can equivalently be taken there and propagated back to
the cut. Tangent variations in (1) decay exponentially as
\(t\to\infty\).

## 2. The slow equations

The following elementary ranges will be used throughout. In
\(-2\le U\le0.005,\ |E|\le1.5\),
\[
 \begin{aligned}
 &D(0,0)=D_E(0,0)=D_{UE}(0,0)=0,\quad
        D_U(0,0)=2,\quad D_{EE}(0,0)=6\Omega^2,\quad \Omega>1.82,\\
 &0.79\le D_{UU}\le0.82,\quad19.5\le D_{EE}\le20.5,\\
 &0.43\le D_{UUU}/z\le0.47,\qquad 0.92\le D_{UUE}/z\le1,\\
 &-1\le D_{UEE}/z\le-0.6,\qquad -55\le D_{EEE}/z\le-49 .
                                                               \tag{4}
 \end{aligned}
\]
For a direct interval verification let \(\rho=1/2-a/3\). Then
\[
 z^2 D=\sum_{\nu=1}^4 v_\nu
       \exp(z(c_\nu U+f_\nu E)),\qquad
 \begin{aligned}
 v&=(6m,L_0,J_0,-4),\\
 c&=(\rho,1-3\rho,3\rho-2,0)+2b,\\
 f&=(1,-3,3,0)-2a .
 \end{aligned}
\]
The constants in the last two rows are added componentwise.
Divide each of the three indicated coordinate ranges of
\(z,U,E\) into 8 equal intervals, including \(z=0\) in the
first box. For derivatives of order \(j\ge2\) divided by
\(z^{j-2}\), sum the products of \(v_\nu\), the corresponding
powers of \(c_\nu,f_\nu\), and the exponential. At argument
\(w\in[l,h]\) use \(1+l\le\exp w\le1/(1-h)\).

Define the signed function
\[
 g(v)=-v\sqrt{B(v)},\qquad
 B(v)=1+\frac{v}2\int_0^1(1-t)^2D_{UU}(tv,0)\,dt .
\]
Then \(g^2=\int_0^vD_0(w)\,dw\), so \(g g'=D_0/2\).
Here derivatives of \(g\) are ordinary scalar derivatives. On
\([-2,0.005]\) one has
\[
 0.726\le B\le1.001,\qquad
 0.131\le B'\le0.138,\qquad |B''|\le0.001,
\qquad
 -1.001\le g'\le-0.685,\quad -0.18\le g''\le0.               \tag{5}
\]
For \(B'\) use \(B'(v)=\int_0^1 t(1-t)D_{UU}(tv,0)\,dt\),
by parts, then differentiate once more for \(B''\).
The estimates for \(g\) follow by substitution. In particular
\(1+g'(X)\le0.18 M\) wherever \(X\) is in this range.

The key cancellation is exact. With \(W=Y-g(X)\) one has
\[
 X'=Y-\tfrac34 z R E^2,\qquad W'=-g'(X)W+zH,
\]
\[
 \begin{aligned}
 H&=\frac{D-D_0-E D_E/2}{2z}+\tfrac34 \rho_1 E^2,\\
 \rho_1&=\tfrac12\left(D_U-\int_0^1D'_0(U+s(X-U))\,ds\right)
                    -R^2+g'(X)R .                            \tag{6}
 \end{aligned}
\]
Indeed \(Y'=D/2-E D_E/4+3z R' E^2/4\) by (1). This
formulation removes the leading oscillatory terms without
differentiating their rapidly varying phases.


## 3. Forward bounds and weights

Take \(i=0,\ q(0)=1\). First bootstrap \(|E|\le1.5,\ R\le1.2\)
on the future half-line. In this region
\[
 0.34<D_U\le2,\qquad 9.75 E^2+3 Z^2\le 2Rp+2M .
\]
Indeed \(D_U(U,0)\le2-0.79M\) and
\(D_U(U,E)-D_U(U,0)\le z(M|E|-0.3E^2)\), by (4).
The lower bound follows in the same way with \(0.82,\ -M|E|\)
and \(-0.5 E^2\). Use \(|D_E(U,0)|\le zM^2/2\) against
the \(0.395 M^2\) term of \(D_0\) for the energy bound.
Now \(p(t)\le p(0)+1.2 M(0)\le4.4\) by integration, hence
\(|E|<1.23\), and the upper \(R\) boundary points inwards.
Thus the bounds persist. Also \(R\ge-1\) by (1) and the
limit \(R=1\). The interval of negative \(R\), if present, is
initial, since \(R'>0\) at \(R=0\).

Here \(X\in[-2,0.005]\). In (6) we have \(|\rho_1|<2.66\) by
\(|D_{UE}|\le z(M+|E|)\), (4) and (5). The first term of
\(H\) is bounded by \(M^2 |E|/8+55 |E|^3/24\), by Taylor's
formula with integral remainder. Indeed the derivative in \(E\)
of the numerator before division by \(2z\) is
\((D_E-E D_{EE})/2\). Thus
\[
 |H|\le0.31 M+4.84 E^2\le1.20p+1.31M .
\]
Integrating the last equation of (6) backwards, with
\(p(s)\le p(t)+1.2 M(t)\) for \(s\ge t\), gives
\[
 |W|\le z(1.76p+4.02M),\qquad
 |p-g(U)|\le0.03p+0.035 M .
\]
The latter uses \(2\sqrt{3\cdot9.75}|EZ|\le2.4p+2M\)
and (5). It follows that
\[
 \begin{gathered}
 0.79M\le p\le1.07M,\quad |W|\le5.91 z M,\quad
 E^2\le0.469 M,\quad |E|\le0.97,\quad \int M\le1.27 M_i .
                                                              \tag{7}
 \end{gathered}
\]
Unless indicated otherwise integrals and norms in the remainder
of this note are over the whole forward half-line.

The bounds on the partial derivatives of \(H(U,E,R)\) that we need
are
\[
 |H_U|\le0.25M|E|+0.2 E^2,\quad
 |H_E|\le0.125 M^2+7 E^2+4|E|,\quad
 |H_R|\le2.56 E^2 .                                         \tag{8}
\]
For these bounds, \(|(\rho_1)_U|\le0.231\),
\(|(\rho_1)_E|\le0.01\) by (4), (5) and (7).
In the \(U\) derivative of the first term of \(H\), after the
linear term \(E D_{UE}(U,0)/(4z)\), the remainder is
\[
 \frac{E^2}{2z}\int_0^1(1/2-t)D_{UEE}(U,t E)\,dt .
\]
Its magnitude is at most \(0.025 E^2\), subtracting the
constant \(-0.8z\) in the integral. For the \(E\) derivative
use \(D_E-E D_{EE}\) as above.

### A running minimum

Write \(b_*(t)=\min_{0\le s\le t}q(s)\), with \(q(0)=1\).
Then \((\log b_*)'=\min(R,0)\). Let \(m_i=\sqrt{M_i}\).
We claim
\[
 \begin{array}{ll}
 M/b_*\le1.36 M_i,& \|M/\sqrt{b_*}\|_2\le1.86 m_i,\\
 \|E/\sqrt{b_*}\|_\infty\le0.8 m_i,&
 \|Z/\sqrt{b_*}\|_2\le0.95m_i,\quad
 \|E/\sqrt{b_*}\|_2\le0.565m_i .                            \tag{9}
 \end{array}
\]
For the first estimate use \(p/q\le p_i\) on the negative part,
and monotonicity of \(M\) afterwards. The next two estimates
follow from (7), using \(M_i\le2\).
The \(p\) equation gives
\[
 3\int Z^2/b_* =p_i+\int\max(R,0)p/b_*
          \le (1+1.2/0.79)p_i .
\]
For the last estimate put \(C=\|E/\sqrt{b_*}\|_2\).
Integrate \(d(E Z/b_*)'\) using (1), (4), to obtain
\[
 3.25 C^2
 \le0.95^2 M_i +d|E_i Z_i|+
 2.2 d\cdot0.95m_i C +\frac{z}{12}\int M^2|E|/b_* .
\]
The boundary cost is at most \(0.027M_i\), and the integral
before its coefficient is at most \(3.46 M_i\) by (7) and the
first estimate of (9). The displayed quadratic implies the claim.
All norms here are finite, since \(b_*\) stays positive on
each individual trajectory.


## 4. Tangent bounds

Use the quantities
\[
 \begin{gathered}
 \omega=e^{-t}\sqrt{b_*},\qquad
 A=\|e^{-t} b_*\,\delta R\|_\infty,\qquad
 B_1=\|e^{-t}\delta U\|_\infty,\quad B_2=\|e^{-t}\delta X\|_\infty,\\
 C_2=\|\omega N\|_2,\qquad C_\infty=\|\omega N\|_\infty,\qquad
 D_1=\|e^{-t}\delta W\|_\infty .
 \end{gathered}
\]
In particular all quantities are finite under the tangency
hypothesis. The weight \(b_*\) is evaluated on the reference
solution and need not be differentiated in the variation.

First we show
\[
 \begin{aligned}
 A &\le 1.016 |\delta R_i|+0.834 B_1+0.0034m_i N_i ,\\
 C_2 &\le 1.25 N_i+2.86m_i |\delta R_i|+2.42m_i B_1 ,\\
 C_\infty &\le 1.01 N_i+1.18m_i|\delta R_i|+1.01m_i B_1 .
                                                               \tag{10}
 \end{aligned}
\]
For the oscillator (1), direct differentiation gives the
scalar differential inequality
\[
 (\omega N)' \le -0.34\,\omega N+
        \omega\big(|Z\delta R|+d (M+|E|)|\delta U|/6\big).
\]
One can use the upper right derivative at zero. Indeed the
damping of the weighted norm is at least \(1/2\) before the
frequency correction, since \(R\ge-1\) on the negative part.
By (4) the correction costs at most
\[
 \frac{|D_{EE}-6\Omega^2|}{12 d\Omega}
             \le d\,\frac{M+55 |E|}{12\Omega}<0.16 .
\]
The forcing on the right has \(L^2\) norm at most
\[
 F_1=0.95m_i A+\frac d6(1.86+0.565)m_i B_1
\]
by (9). Multiply by \(\omega N\) and integrate for the first
of the following bounds. For the second integrate by the
exponential kernel and apply Cauchy–Schwarz.
\[
 0.34 C_2^2\le N_i^2/2+F_1 C_2,\qquad
 C_\infty\le N_i+F_1/\sqrt{0.68}.
\]

Next \(e^{-t} b_* \delta R\) has damping
\(c=1+2R-\min(R,0)\ge0\). The response
\(I'=-c I+b_*,\ I(0)=0\) is at most 2. On the negative part
\((I+b_*)'=-(1+R)(I-b_*)\), and afterwards \(c\ge1\).
Consequently the term \(D_{UU}\delta U/2\) in the varied
\(R\) equation contributes at most \(0.82 B_1\).
For the other term use \(|D_{UE}|\le z(M+|E|)\), (9)
and Cauchy–Schwarz. Thus
\[
 A\le|\delta R_i|+0.82 B_1+0.0027m_i C_2 .
\]
Substitution gives (10). More explicitly, the two oscillator
inequalities give
\[
 \begin{aligned}
 C_2&\le1.22 N_i+2.80 m_i A+0.075m_i B_1,\\
 C_\infty&\le N_i+1.16m_i A+0.031 m_i B_1 .
 \end{aligned}
\]
Use the first in the \(A\) estimate with \(m_i^2\le2\),
then use the resulting \(A\) bound in both inequalities.

### Slow variation

The skew correction in \(X\) gives
\[
 |B_1-B_2|\le0.66 z m_i C_\infty .
\]
Integrate the varied \(W\) equation backwards. Its weighted kernel
from \(s\ge t\) is bounded by
\(\exp(\int_t^s (1+g'(X)))\le\exp(0.18\int M)<1.59\).
We obtain
\[
 D_1\le 1.59z\left(
    0.38 M_i B_1+3.68m_i C_2+0.82 M_i A+1.36 M_i B_2
                                                    \right).
\]
For clarity the first three terms arise from (8).
The \(E\) derivative uses
\[
 \int e^{-t}|H_E\delta E|
 \le (0.25\cdot1.86+11\cdot0.565)m_i C_2/\Omega
\]
by (9) and \(M\le2,\ |E|\le0.97\).
For \(H_R\) use \(2.56\int E^2/b_*\le0.82M_i\), and for
\(H_U\) use (7), (9). The fourth term bounds
\(g''(X)W\delta X\) using (5) and (7).

Finally, the equation for \(e^{-t}\delta X\) has damping
\(1-g'(X)\ge1.685\). Integrating forwards gives
\[
 B_2\le|\delta U_i|+0.66 z m_i N_i+
    0.60\left(D_1+0.75 z (0.64 M_i A+1.06m_i C_\infty)\right)
\]
by (9). For transparent substitution, the preceding inequalities
and (10) imply successively
\[
 \begin{aligned}
 D_1&\le z(18.2M_i B_1+7.5m_i N_i+18.2M_i|\delta R_i|),\\
 B_1&\le|\delta U_i|+
             z(12.6M_i B_1+6.4m_i N_i+12.8M_i|\delta R_i|),\\
 B_1&\le1.12|\delta U_i|+z(7.2m_i N_i+14.4M_i|\delta R_i|).
 \end{aligned}
\]
Using the final estimate in the first gives (3), since
\(\lambda=-g'(X_i)\) is in the stated range by (5).
