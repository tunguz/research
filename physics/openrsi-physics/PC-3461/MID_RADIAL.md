# Global radial bounds at a finite cut

Consider any nonconstant regular stable half-line of
[the fixed-level count](TAIL_STABILIZATION.md) with \(0<K<32/729\).
The necessary tests below apply at **every interior cut**, including
on either side of \(Q_x=0\), without any smallness condition. They
can reject a regular initial condition from a finite segment. They do
not test the derivative of the stable graph at surviving shots.

The main estimate in [section 4](#4-a-global-bound-in-canonical-coordinates)
in [canonical coordinates](MID_CONE.md#1-statement) is
\[
 R_{\rm can}>-\exp(-\alpha M_{\rm can}),\qquad
 \alpha=\frac{m(1-m)}{2-m}\ge\frac2{15}.
\]
It controls the scaled volume deficit whenever the canonical radial
velocity is negative. Section 5 gives a rate bound from the same comparison.
Sections 1–3 give complementary tests, including
an exclusion when the positive approach rate in volume is too high.

## 1. A bound on the logarithmic rate of approach in volume

Use the [volume equations](ADS_JACOBI.md#1-reduction-at-fixed-u). Put
\[
\begin{gathered}
 1/3<m<1/2,\quad K=8m^3(1-m)^2(1-2m),\quad
 \gamma=\sqrt{3m-1},\quad b=\frac{3m}{2-m},\\
 L=P/G,\qquad J=K/(GP^2),\qquad L_0=2(1-m),\quad J_0=2(1-2m),\\
 U=\log(G^2P),\qquad h=-\tfrac12\log P,\qquad
 V=\log(m^3 L_0)-U,\quad y=h+\tfrac12\log(m L_0),\\
 x_s=q=\sqrt Q,\qquad R=q_s/q,\qquad p=U_s,\qquad w=h_s .
\end{gathered}
\]
In particular \(V>0,\ p>0\) on the shot by \(U_{xx}=-U_x^2/4-3h_x^2\)
and the limiting values. Here \(s\) is proper distance and \(R\) is
half the \(r\) of [the long-interval equations](FIXED_K_TAIL.md#1-the-middle-of-a-long-profile).
No time or velocity rescaling is used in these definitions.

**Theorem.** With \(H=\gamma e^{by/2}\), \(z=p/(HV)\), \(l=bV/4\),
\[
 \boxed{\quad
 \frac{R+bw/2}{H}>
 \begin{cases}
 z(\log z-1),& z\ge e^l,\\
 lz-e^l,&z<e^l .
 \end{cases}\quad}                                             \tag{1}
\]
Thus a large positive rate \(p/V\) can rule out stability even before
the shot reaches \(V=0\). For \(z<e^l\) one must use the second line.
The unconstrained maximizer in the proof below lies outside the
permitted range there.

### Proof

For each \(A\ge b/2\), take \(\chi=AV+by\) and transform both the
dependent and independent variables by
\[
 d\xi=e^\chi dx,\quad \xi(0)=0,\quad T=e^\chi Q,\quad
 W=\frac{T_\xi}{2\sqrt T}=e^{-\chi/2}(R-Ap/2+bw/2).
\]
Since \(T_\xi=Q_x+Q\chi_x\), the equations give
\[
 \begin{aligned}
 T_{\xi\xi}&=e^{-\chi}F,\\
 F&=-2+4A+(6-6A-b)G+(-A+b/2)L+(-A-b/2)J,\\
 (G,L,J)&=(m e^{-V/2+y},L_0 e^{V/2-3y},J_0 e^{V/2+3y}).
 \end{aligned}
\]
We claim, with \(A_*=1-b/6\),
\[
 T_{\xi\xi}\le
 \begin{cases}
 2\gamma^2 e^{-AV},& b/2\le A\le A_*,\\
 2\gamma^2-m(3-b)V e^{-\chi},& A\ge A_* .
 \end{cases}                                                  \tag{2}
\]
Indeed, for \(A\ge A_*\) the function \(2\gamma^2e^\chi-F\) is a sum
of exponential terms with nonnegative coefficients plus a constant.
Its value and gradient in \((V,y)\) at the origin are \(0\) and
\((m(3-b),0)\). Its tangent plane proves the second inequality.
At \(A=A_*\) the \(G\) term vanishes, so \(F(V,y)\le F(0,y)\).
Applying the second inequality at \(V=0\) proves the first at this
endpoint.

At \(A=b/2\), \(F=-2(1-b)+(6-4b)G-bJ\), again decreasing with \(V\).
Set \(t=e^y\). At \(V=0\) the \(t\)-derivative of \(t^{-b}F\),
multiplied by \(t^{1+b}\), is
\[
 2b(1-b)+(6-4b)m(1-b)t-bJ_0(3-b)t^3.
\]
Here \(3/5<b<1\). This polynomial vanishes at \(1\) and has only one
positive root, so \(t^{-b}F(0,\log t)\) has global maximum
\(2\gamma^2\) at \(1\). This proves \(F\le 2\gamma^2e^{by}\) at the
other endpoint. Interpolate linearly in \(A\) to get the whole first
range.

The future extends to \(\xi=\infty\) since \(\chi\to0\) and
\(x\to\infty\). Integrating \(T_{\xi\xi}<2\gamma^2\) forward from any
cut \(i\), for any \(S>0\),
\[
 0<\frac{T(\xi_i+S\sqrt{T_i})}{T_i}
     <1+2W_iS+\gamma^2S^2 .
\]
Taking \(S=1/\gamma\) gives \(W_i>-\gamma\). Equivalently
\((R+bw/2)/H>tz-e^t\) for **every** \(t=AV/2\ge l\).
The maximum occurs at \(t=\max(l,\log z)\), proving (1).

## 2. Strengthening at a prescribed cut

For \(b/2\le A\le A_*\) put
\[
 \sigma=A-1/4+b^2/12>0,\quad
 X=(e^{\sigma V}-1)/\sigma,\qquad
 P_X=-X_\xi\sqrt T=e^{\sigma V-\chi/2}p .
\]
The log equations give an exact square
\[
 X_{\xi\xi}=3e^{\sigma V}(h_\xi+b U_\xi/6)^2 .
\]
Hence at \(\xi_i+t\sqrt{T_i}\) we have \(X\ge (X_i-P_{X,i}t)_+\),
where \(c_+=\max(0,c)\). By (2), \(T_{\xi\xi}\le 2\gamma^2 f(t)\)
with
\[
 f(t)=\left(1+\sigma(X_i-P_{X,i}t)_+\right)^{-A/\sigma}.
\]
Thus the cut must pass the following family of tests,
\[
 W_i>-\frac1{2S}-\gamma^2\int_0^S(1-t/S) f(t)\,dt,\qquad S>0.       \tag{3}
\]
The strongest test is at the unique \(S\) with
\(2\gamma^2\int_0^S t f(t)\,dt=1\), by differentiation. At this
point the right side is \(-\gamma^2\int_0^S f(t)\,dt\).

A cheaper bound needs no quadrature. Put \(B=X_i/P_{X,i}>0\) and
\(c=\min(B,1/\gamma)\). On \([0,B]\), \(f\) is convex and lies below
the line joining its endpoint values \(e^{-AV_i},1\). Use this line
in (3) with \(S=1/\gamma\), obtaining
\[
 W_i>-\gamma+\gamma^2(1-e^{-AV_i})
       \left(c-\frac{\gamma+1/B}{2}c^2+\frac{\gamma}{3B}c^3\right).       \tag{4}
\]
The correction is strictly positive.

A separate estimate applies at \(A=A_*\) if the deficit is large.
Define
\[
 C=2-2b/3,\quad
 C_L=(1-2b/3)L_0,\quad C_J=(1+b/3)J_0,\qquad
 V_0=\log\frac{C^2}{4C_L C_J}>0 .
\]
Indeed \(C-C_L-C_J=2\gamma^2>0\). Now
\(F=C-e^{V/2}(C_L e^{-3y}+C_J e^{3y})\le0\) when \(V\ge V_0\).
If \(V_i>V_0\), put \(B_0=(X_i-X(V_0))/P_{X,i}\). By convexity of
\(X\), the upper bound on curvature is zero up to \(t=B_0\) and we
may use \(2\gamma^2\) thereafter. In (3) substitute the indicator of
\(t>B_0\) for \(f\) and use \(S=\sqrt{B_0^2+1/\gamma^2}\). This gives
\[
 W_i>-\gamma\left(\sqrt{1+\gamma^2 B_0^2}-\gamma B_0\right).          \tag{5}
\]

## 3. Regular shots rejected before crossing the limiting volume

For every \(m\), fix a small nonzero \(y_i\) at the regular axis with
\(m e^{y_i}<1\) and prescribe \(V_i=\epsilon>0,\ Q_x(0)=1\). Write
\(D=6G+L+J-4\). Then \(d_0=D(0,y_i)>0\), by strict convexity in
\(y\) at \(V=0\) and the stationary minimum at \(y=0\). Regular
dependence of the [axis series](MATCHING.md) gives, at
\(x=\epsilon/(2d_0)\) as \(\epsilon\downarrow0\),
\[
 Q=x+O(x^2),\quad V=\epsilon/2+O(\epsilon^2),\quad
 p=(d_0+O(\epsilon))\sqrt x,\quad
 R=(1+O(\epsilon))/(2\sqrt x),\quad w=O(\sqrt x).
\]
In particular \(p/V\sim1/\sqrt x\), while \(H\) has a positive finite
limit. The first line of (1) fails since \(\log z\to\infty\) and
\((R+bw/2)/(Hz)\to1/2\). These regular shots already fail the test
while \(p,V,R,Q\) are positive and \(G<1\). The example demonstrates
strict rejection, without implying a new classification near the axis.
[The upper discriminant theorem](UPPER_DISCRIMINANT.md) already
classifies the stable locus at sufficiently small deficits.

[Symbolic checks](mid_radial.py) cover the identities behind the estimates.
The comparison argument is outside Lean. These exclusions leave the
transversality and component count of the full intermediate region open.

## 4. A global bound in canonical coordinates

Use the notation of section 1. The following result is independent
of the optimizations in sections 1 and 2. Set
\[
 z_*=\gamma^2,\qquad A_0=1/4-b^2/12,\qquad
 \alpha=m(3-b)/6=\frac{m(1-m)}{2-m}.
\]
The change of variables in [the finite-cut tests](MID_CONE.md#1-statement)
gives
\[
 M_{\rm can}=V/z_*,\qquad
 R_{\rm can}=\frac{e^{-(A_0 V+by)/2}}{\gamma}
                 (R-A_0p/2+bw/2).
\]
**Theorem.** At every cut of every nonconstant stable half-line,
\[
 \boxed{\qquad R_{\rm can}>-\exp(-\alpha M_{\rm can}).\qquad}     \tag{6}
\]
The coefficient \(\alpha\) increases from \(2/15\) to \(1/6\).
For example, \(R_{\rm can}\le-0.99947\) forces
\(M_{\rm can}<-(15/2)\log(0.99947)<0.004\) uniformly in the angle.

### A global supporting inequality for the curvature

Use \(F_A\) of section 1. Our auxiliary coefficient now is
\[
 \lambda=\alpha/z_*,\quad B=A_0+\lambda,\quad \sigma=2\lambda-A_0.
\]
For every \(V,y\) we claim
\[
 \boxed{\qquad F_B\le 2z_* e^{-\sigma V+by}.\qquad}              \tag{7}
\]
The difference between right and left has value and gradient zero
at the origin, by the computation for (2) and \(6\alpha=m(3-b)\).
In full it is
\[
 2z_*e^{-\sigma V+by}
 +(B-b/2)L_0 e^{V/2-3y}
 +(B+b/2)J_0 e^{V/2+3y}
 -(4B-2)-(6-6B-b)m e^{-V/2+y}.
\]
Here \(4B-2=(1-b)(5b^2+6b+9)/(3(5b-3))>0\), so \(B>b/2\).
If \(6-6B-b\le0\), convexity proves (7).

Suppose now that \(6-6B-b>0\). Both vectors \(O=(0,0)\) and
\(N=(-1/2,1)\) lie in the triangle with vertices
\[
 X=(-\sigma,b),\quad Y=(1/2,-3),\quad Z=(1/2,3).
\]
Indeed
\[
 \sigma-1+b/2
   =\frac{(1-b)(45-24b-5b^2)}{12(5b-3)}>0.
\]
In particular \(\sigma>1/2\). At abscissa \(-1/2\), the upper
edge reaches height at least \(1\) exactly if
\(\sigma\ge1-b/2\), while the lower edge is below \(b<1\).
At abscissa zero the upper edge is positive and the lower edge is
negative since \(\sigma>b/6\).

Apply Jensen's inequality to the exponential of the dot product
with \((V,y)\), first using the barycentric coordinates of \(O\)
and then those of \(N\). Multiply by the masses \(4B-2\) and
\((6-6B-b)m\), respectively, and add. The resulting three weights
at \(X,Y,Z\) are **exactly** the positive coefficients above.
Indeed the zero value and gradient say that these coefficients have
the same total mass and first moment. Three affinely independent
vertices determine their weights uniquely. This proves (7).
The inequality is strict for \(V>0\), by strict Jensen at the
interior point \(O\) or by strict convexity in the first case.

### The radial comparison and a weighted identity

Take \(A=A_0\) in the transformation of section 1. This is below
the range used in (2). Write
\[
 d\tau=e^{\chi/2}ds,\quad P_0=e^{-\chi/2}p,\quad
 Y_0=e^{-\chi/2}(w+bp/6),\quad g=\gamma e^{-\lambda V}.
\]
The volume equations and the energy \(2Rp=D+p^2/4+3w^2\) give
\[
 \frac{dW}{d\tau}+W^2=\tfrac12e^{-\chi}F_{A_0},\qquad
 2WP_0=e^{-\chi}D+3Y_0^2,\qquad
 F_{A_0}=F_B+\lambda D,\qquad \frac{dg}{d\tau}=\lambda P_0g.
\]
Consequently in the time \(d\theta=g\,d\tau\) the state
\(\rho=W/g=R_{\rm can}\exp(\alpha M_{\rm can})\) satisfies
\[
 \frac{d\rho}{d\theta}=1-\rho^2-\mathcal E,\qquad
 \mathcal E=1-\frac{e^{\sigma V-by}F_B}{2z_*}
                 +\frac{3\lambda}{2}(Y_0/g)^2>0
\]
by (7). The future extends to \(\theta=\infty\) with \(\rho\to1\).
Integrating the equation for \(\rho+1\) therefore yields
\[
 1+\rho(\theta)=
 \int_\theta^\infty e^{-2(t-\theta)}
      \left((1+\rho(t))^2+\mathcal E(t)\right)\,dt>0,             \tag{8}
\]
as required. The identity also bounds an exponentially weighted
future angular kinetic energy when \(\rho\) is near \(-1\).

A weaker form convenient for interval tests follows from
\(\lambda\ge1/4+A_0/2\), equivalent to \(\sigma\ge1/2\).
From (6), the expressions for \(G,L\) and weighted AM–GM,
\[
 \begin{aligned}
 R-A_0p/2+bw/2
 &>-\gamma e^{by/2-V/4}
 =-\gamma(G/m)^{(3-b)/4}(L/L_0)^{(1-b)/4}\\
 &\ge-\gamma\left(1+\tfrac{3-b}4(G/m-1)
                       +\tfrac{1-b}4(L/L_0-1)\right).
 \end{aligned}
\]
These are state and trajectory estimates. They do not control
variations in [the discriminant test](ADS_JACOBI.md).

## 5. A linear rate estimate and the exact comparison function

Use the [canonical variables](ADS_CANONICAL.md#1-coordinates-and-criterion),
writing \(M=M_{\rm can}, R_c=R_{\rm can}\),
\(p_c=p_{\rm can}, E_c=E_{\rm can}, Z_c=Z_{\rm can}\), and
\(D_c(M,E_c)\) for the canonical potential at \(U_{\rm can}=-M\).
In terms of the preceding notation
\[
 E_c=(y-bV/6)/z_*,\quad p_c=P_0/\gamma^3,\quad Z_c=Y_0/z_*,
 \qquad D_c=e^{-\chi}D/z_*^2 .
\]
Define \(X=(1-e^{-\alpha M})/\alpha\) in this section only, and retain
\(\rho=e^{\alpha M} R_c\). Then at every cut
\[
 \boxed{\qquad 0<p_c<(\rho+2)X .\qquad}                         \tag{9}
\]
In particular \(p_c/M\le 1+\epsilon\) when \(\rho\le-1+\epsilon\).
Unlike the logarithmic estimate (1), this estimate stays effective
even when the rate is only slightly above one near the negative end.

In fact (7) gives a global lower bound on the potential. At fixed
\(E_c\) we have
\[
 \partial_M D_c=-e^{-\chi}F_{A_0}/z_*,\qquad
 \partial_M D_c+\alpha D_c=-e^{-\chi}F_B/z_*
                    >-2e^{-2\alpha M}\quad(M>0).
\]
Multiply by \(e^{\alpha M}\) and integrate from zero to obtain
\[
 e^{\alpha M}D_c>D_c(0,E_c)-2X\ge-2X,                           \tag{10}
\]
since \(D(0,y)\ge0\). With prime denoting the derivative in \(\theta\)
from section 4, the canonical equations give
\[
 X'=-p_c,\qquad p_c'+\rho p_c=e^{\alpha M}D_c>-2X,
 \qquad \rho'=1-\rho^2-\mathcal E .
\]
Thus \(B_1=p_c-(\rho+2)X\) satisfies
\(B_1'>2B_1+(1+\rho)^2 X\). Since \(B_1\to0\), (9) follows.

The positive end also admits a linear test. For \(\rho\ge1\) use
the exact comparison below, which implies \(p_c<(\rho+3)X/2\).
More generally, for **every** \(\rho>-1\),
\[
 \frac{p_c}{X}<\mathcal L(\rho)=
 \begin{cases}
 \dfrac{\phi-\sin\phi\cos\phi}{\sin\phi-\phi\cos\phi},
       &\rho=\cos\phi,\quad 0<\phi<\pi,\\[6pt]
 2,    &\rho=1,\\[3pt]
 \dfrac{\sinh\psi\cosh\psi-\psi}{\psi\cosh\psi-\sinh\psi},
       &\rho=\cosh\psi,\quad \psi>0.
 \end{cases}                                                   \tag{11}
\]
For example, at a zero of \(R_c\), \(p_c/X<\pi/2\).

To prove (11) start \(\theta=0\) at the cut and let
\(r'=1-r^2,\ r(0)=\rho(0)\). Then \(r\ge\rho\) in the future by
scalar comparison, so \(X''+r X'-2X<0\) because \(X'<0\).
Let \(f\) be the positive solution of \(f''+r f'-2f=0\) decaying
at infinity and normalized to \(f(0)=X(0)\). Explicit formulas up to
a positive multiplier are
\[
 \begin{array}{c|c}
 r & f\\ \hline
 \cos\phi,\ \phi'=-\sin\phi & 1-\phi\cot\phi\\
 1 & e^{-2\theta}\\
 \cosh\psi,\ \psi'=-\sinh\psi & \psi\coth\psi-1 .
 \end{array}
\]
In the first and third cases positivity follows from differentiating
the numerators \(\sin\phi-\phi\cos\phi\) and
\(\psi\cosh\psi-\sinh\psi\). The difference \(X-f\) vanishes at
zero and at infinity and cannot have a negative minimum. Its initial
derivative is strictly positive, since a zero derivative would give
a negative second derivative. Thus \(p_c/X<-f'(0)/f(0)\), which is
(11). Finally \(L=-f'/f\) satisfies \(L'=L^2-rL-2\) with \(L\to2\).
For \(r\ge1\) the difference \(N=L-(r+3)/2\) satisfies
\(N'=3N+N^2+(r^2-1)/4\), so \(N\le0\).

The bounds (6) and (9)–(11) apply directly to the intermediate region
without any assumption on the size of the angular oscillation. As
with (1), they reject states incompatible with a stable continuation
and leave the derivative test on the surviving set open.

### A nonnegative potential in the new volume coordinate

One can also retain the full equations behind (9). Set
\[
 T_0=1-\alpha X=e^{-\alpha M},\qquad Y=Z_c/T_0,\qquad
 \mathcal P(X,E_c)=D_c(M,E_c)/T_0+2X.
\]
By (7) and (10), for \(X>0\),
\[
 \mathcal P>D_c(0,E_c)\ge0,\qquad
 \mathcal P_X=2-\frac{e^{\sigma V-by}F_B}{z_*}>0.
\]
In the same time \(\theta\), with the derivative of \(\mathcal P\)
taken at fixed \(E_c\), the exact system is
\[
 \begin{aligned}
 X'&=-p_c,& p_c'&=\rho p_c-3T_0Y^2,\\
 E_c'&=Y/\gamma,& (T_0Y)'&=-\rho T_0 Y-\mathcal P_{E_c}/(6\gamma),\\
 \rho'&=1-\rho^2-\mathcal E,&
 \mathcal E&=(\mathcal P_X+3\alpha Y^2)/2.
 \end{aligned}
\]
In particular
\[
 \mathcal H=X+\rho p_c=(\mathcal P+3T_0Y^2)/2>0,\qquad
 \mathcal H'=-p_c\mathcal E-3\rho T_0Y^2 .
\]
Thus \(\mathcal H\) decreases strictly on any part with \(\rho\ge0\).
At a cut with \(\rho\le0\) one has the direct test
\(D_c(0,E_c)+3Z_c^2/T_0<2X\), needing only the potential on
the zero-deficit slice.
