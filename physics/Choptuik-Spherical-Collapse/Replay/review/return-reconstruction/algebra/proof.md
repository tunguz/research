# A physical-coordinate comparison for the first return

[Exact identity checker](verify.py) · [Identity list](certificate.json) ·
[Controls](test_algebra.py) · [Radial enclosures](../bounds.hpp) ·
[Time comparison](../time/verify.py)

## Scope

The hypothesis is a regular RT reference wave satisfying the normalized Bondi
equation below, together with enclosures of its physical fields, clock and
central signs. The calculation concerns a single return on the core
\(0\le y\le1\), with the same prescribed incoming generator for both waves.
The perturbation satisfies \(w_{\rm in}(0)=w_*(0,0)=0\), where star denotes
the rising reference and the first argument is physical time \(s\).
A core \(C^k\) radius \(e\) bounds the sup errors in each derivative of
order 0 through \(k\), for \(k=1\) or 2.

This note derives the inequalities used in the numerical comparison,
including two simplifications. The local existence argument stays in
physical coordinates. The energy gain follows by removing a constant from
a square-integrable kernel, using only Cauchy–Schwarz. There is no spectral
count, gauge projection, retention or later-stage premise in either step.
The moving-section return and the graph theorem require their own
hypotheses.

## 1. Local flow and top derivatives

Use \(A_i f(y)=\int_0^1t^i f(ty)\,dt\). Put
\[
 \begin{gathered}
 n=A_1 w,\qquad g=\exp\!\left(\int_0^y 2z n(z)^2\,dz\right),
 \qquad G=g/\int_0^1g,\qquad b=A_0G,\qquad S=2A_2(Gn^2),\\
 D_b=\partial_s+(y-b)\partial_y,\qquad
 R=y(2n^3G-3Sn),\qquad D_b w=(2b_y-1)w+R .
 \end{gathered}
\]
Primes denote radial derivatives except where another variable is indicated.
Then \((y^2n)'=yw,\ (yb)'=G,\ G'=2yn^2G\). Differentiating \(y(G-b)\)
and integrating from zero gives \(G-b=y^2 S\), hence
\[
 b'=yS,\qquad b''=2n^2G-2S,\qquad
 R'=Z(w-2n)+2n^3G+4y^2n^5G-3b''n,\quad Z=6n^2G-3S.
\]
These identities hold directly for \(y>0\), and the right sides are
continuous down to zero even for continuous \(w\). A continuous function
whose derivative on \((0,1]\) has a continuous limit at zero has that
one-sided derivative at zero by the mean value theorem.
The average maps commute with differentiation by
\(\partial_y^j A_i=A_{i+j}\partial_y^j\). Thus, on a bounded \(C^j\)
ball of real inputs, the maps into \(b\in C^{j+2}\) and \(R\in C^{j+1}\)
are bounded and Lipschitz for \(j=0,1,2\). Indeed the displayed formulas
use bounded products, exponentials on bounded intervals and a denominator
\(\int g\ge1\).

Here is a direct short-time construction. Freeze the coefficients at a
continuous trial path \(v\) in a closed ball of the uniform path norm, of
radius \(B>\|w_{\rm in}\|_\infty\) centered at zero. Write \(b_v,R_v\)
for its fields and \(a_v=2b'_v-1\). Solve the backward characteristic
\(\dot X=X-b_v(\tau,X)\) from \(X(s)=y\). The foot remains in the core
because the backward velocity at zero is \(b_v(\tau,0)>0\) and
endpoint 1 is stationary by \(b_v(\tau,1)=1\). On \(0\le s\le h\), set
\[
 {\cal M}v(s,y)=E_v(0,s)w_{\rm in}(X(0))+
     \int_0^s E_v(t,s)R_v(t,X(t))\,dt,\qquad
 E_v(t,s)=\exp\int_t^s a_v(\tau,X(\tau))\,d\tau .
\]
For \(h\le1\) use a common bound \(C=C(B)\) for the coefficients,
their spatial Lipschitz constants and their Lipschitz constants in \(v\),
including the velocity. Grönwall gives a pathwise difference of feet
at most \(Ch e^{Ch}\|v-\tilde v\|_\infty\). It follows by the mean
value theorem that the difference of exponentials is bounded by
\(e^{Ch}Ch(1+Ch e^{Ch})\|v-\tilde v\|_\infty\).
The map takes values of size at most \(e^{Ch}(\|w_{\rm in}\|_\infty+h C)\),
and its Lipschitz constant is at most \(C'(B,\|w_{\rm in}\|_{C^1})h\),
by applying the foot estimate also to the input and integrand. For
small \(h\) it contracts into the ball.

At the fixed point, \(b\) is \(C^2\) and \(a,R\) are \(C^1\) in space,
continuously in time. The foot has continuous spatial derivatives
through order two by differentiating its integral equation. Its first
derivative is an exponential of an integral of \(1-b'\), bounded above
and away from zero on the slab. Thus the formula for \({\cal M}\)
first gives a continuous \(C^1\) path. For \(C^2\) input it now gives a
continuous \(C^2\) path since \(a,R\) gain another derivative.
One-sided derivatives at the endpoints follow by the same formulas
from interior feet. Differentiation in time gives the equation one
spatial level down. Uniqueness follows from the local contraction on
a ball containing any two proposed solutions. Restarting this
construction on uniformly bounded \(C^1\) data gives a uniform physical
lifespan, including for \(C^2\) data. A finite-time \(C^1\) bound
therefore suffices for continuation.

For \(w^{(k)}\) at the top available order, differentiate the integrated
equation in the initial position of a characteristic. Writing its spatial
Jacobian as \(J\), one has \(\dot J=(1-b')J\) and
\(\partial_s X_{\xi\xi}=(1-b')X_{\xi\xi}-b''J^2\) along that
characteristic. Apply the product rule to \(w'J\), then to
\(w''J^2+w'X_{\xi\xi}\). This gives
\[
 \begin{aligned}
 D_b w'&=(3b'-2)w'+2b''w+R',\\
 D_b w''&=(4b'-3)w''+R_2,\qquad R_2=5b''w'+2b'''w+R''.
 \end{aligned}
\]
They hold in integrated form up to an exiting endpoint by continuity.
No extra derivative of the perturbed data is used.

Choose a primitive \(h_y=w\). Fix its initial constant once and evolve
\(h_s(s,0)=b(s,0)w(s,0)\). Differentiation in \(y\) verifies
\(h_s=(b-y)w+(G-b)n\). Also \(yn=h-A_0h\) by integration by parts.

## 2. Initial error and normalized variations

Use subscripts 0 and 1 for the reference and perturbed solution, and
write \(\Delta f=f_1-f_0\).
Set
\[
 u=\Delta h,\quad q=u-A_0u=y\Delta n,\qquad
 (U,V,W,D,D_2)=(\|u\|_2,\|u\|_\infty,\|\Delta w\|_\infty,
                 \|\Delta w'\|_\infty,\|\Delta w''\|_\infty).
\]
Omit \(D_2\) throughout for \(C^1\) input. Set the initial mean of
\(u\) to zero. Initially \(|\Delta w(y)|\le e y\), hence
\(|u(y)-u(z)|\le e|y^2-z^2|/2\). Integrating the right side in \(z\)
gives \(e[1/3-(1-y)(4y^2+y+1)/6]\le e/3\).
Half the double integral of the squared difference bounds the variance
by \(e^2/45\). Thus
\[
 (U,V,W,D,D_2)(0)\le e(1/\sqrt{45},1/3,1,1,1).
\]
At every time \(|q|\le2V\), and \(\|q\|_2\le U\) by integrating
\((y(A_0u)^2)'=u^2-q^2\).

All coefficient estimates are used until possible first contact with
\(W=r\), where \(r=.002\). At fixed time let \(w=w_0+\theta\Delta w\),
\(0\le\theta\le1\). Unsubscripted fields refer to this chord. A dot
now denotes its \(\theta\)-derivative and brackets its uniform average.
Let \(N\) bound \(|n|\) on the chord throughout the slab.
Because \(\dot n=A_1\Delta w\), one has \(|\dot n|\le W/2\).
The oscillation of \(\dot{\log g}\) is at most
\(\int_0^1 4yN W/2\,dy=NW\). Subtracting its \(G\)-mean to normalize
gives
\[
 |\dot G|\le GNW,\qquad
 |\dot S|\le d_S W,\qquad
 d_S=2A_2(G(|n|+n^2N)).
\]
To enclose \(G\) itself, the oscillation of \(\log(g/g_0)\) is at most
\(\delta=\int_0^1 r y(2|n_0|+r/2)\,dy\).
Normalization by a weighted average of \(g/g_0\) gives
\(e^{-\delta}\le G/G_0\le e^\delta\).

We also need signed coefficients for \(\dot b,\dot G\). Write
\[
 F=yb,\quad L=nF,\quad M=n(1-F),\qquad
 A=\int_0^y Lq,\qquad B=\int_y^1 Mq .
\]
Since \(F'=G\), the function \(4[(F-1)A-FB]\) vanishes at both
ends and has derivative \(4G(A-B)\). Moreover
\((4(A-B))'=4nq=(\dot{\log G})'\). The normalization
\(\int\dot G=0\) fixes the additive constant in \(\dot{\log G}\).
Consequently
\[
 \dot G=4G(A-B),\quad y\dot b=4[(F-1)A-FB],\quad
 \dot b'=4[(b'+y^{-2})A-b' B].
\]
As \(y\to0\), \(L=O(y)\) and \(q=O(y)\), so \(A=O(y^3)\).
In particular \(\dot b(0)=-4b(0)B(0)\).

## 3. A kernel on one triangle

Subtract the primitive equations along the **perturbed** characteristics.
The source is \(w_0\Delta b+\Delta[(G-b)n]\). The preceding variation
gives
\[
 \begin{aligned}
 D_{b_1}u&=\langle b'u+Ku\rangle,\qquad
 Ku=aA+dB-b'A_0u,\\
 a&=4[nG-(w_0-n)(1-F)/y],\qquad
 d=-4[nG+(w_0-n)b].
 \end{aligned}
\]
Put \(P(z)=\int_0^z L(t)/t\,dt,\ Q(z)=\int_z^1 M(t)/t\,dt\).
Using \(q(z)=u(z)-z^{-1}\int_0^z u\) and integration by parts gives
the two pieces of the kernel on \(u(z)\),
\[
 K(y,z)=
 \begin{cases}
 a(y)[L(z)+P(z)-P(y)]-d(y)Q(y)-S(y),&z<y,\\
 d(y)[M(z)-Q(z)],&z>y .
 \end{cases}
\]
With \(y\) fixed and suppressed in coefficients, set
\(\ell^2=\int_0^y L^2,\ R_m=\int_y^1M^2,\ E=dQ(y)+S\).
On each piece \(K=(zf)'\), with \(f=a[P(z)-P(y)]-E\)
on the left and \(f=-dQ(z)\) on the right. From
\(K^2=(zf')^2+(zf^2)'\), the outer endpoints contribute zero
and the interface contributes \(y(E^2-d^2Q(y)^2)\). Thus
\[
 \|K(y,\cdot)\|_2^2=a^2\ell^2+d^2 R_m+yS^2+2d b'Q(y).
\]
On the first radial cell the bound
\(\sqrt{a^2\ell^2+d^2 R_m}+\sqrt y\,|S|\)
follows instead from \(Ku=aA+dB-b'A_0u\), disjoint supports in
\(q\), and the \(L^2\) contraction above. Use
\(a^2\ell^2=(ya)^2 y A_2((nb)^2)\), which is finite at zero.
In particular the kernel is square integrable. Let \(v\) bound the row
norm on the whole core.

For the symmetric part \(K_s=(K+K^\top)/2\), integrate on \(z<y\)
and reflect. Define \(g_m=M(y)-Q(y)\), \(\bar d=A_0d\), and
\(m_1=\int_0^y L(z)(d(z)-\bar d(z))\,dz\).
A single primitive removes the \(P\)-terms. With \(\chi=P(z)-P(y)\),
\[
 \begin{aligned}
 (K(y,z)+K(z,y))^2={}&a^2 L(z)^2+2a g_m L(z)(d(z)-\bar d(z))
                     +(g_m d(z)-E)^2\\
 &+\partial_z\left[z a\chi
       \{a\chi+2(g_m\bar d(z)-E)\}\right].
 \end{aligned}
\]
Indeed \(z\chi'=L(z)\) and \((z\bar d(z))'=d(z)\). The derivative
integrates to zero at the two endpoints. The squared Hilbert–Schmidt
norm is the integral in \(y\) of
\[
 \tfrac12\left((ya)^2\ell^2/y^2+
       y\left[g_m^2(A_0(d^2)-\bar d^2)+(g_m\bar d-E)^2\right]
       +2(ya)g_m\,m_1/y\right).
\]
Here \(m_1/y=yA_1(nb(d-\bar d))\). The mixed term keeps its sign.
For \(y\) in the first radial cell the triangle and its reflection
form a square. Symmetrization there is a contraction in \(L^2\), so
integrating the full row bound squared over that first cell suffices.
This avoids any evaluation of \(Q(0)\). Write \(H\) for the resulting
upper bound on \(\|K_s\|_{\rm HS}^2\).

For the constant function \(1\), \(q=0\) and \(K1=-b'\).
Hence \(\int K_s(y,z)\,dy\,dz=b(0)-1=-\alpha\), with \(\alpha\ge0\).
The constant kernel has norm one. Subtracting the mean gives
\[
 \|K_s+\alpha\|_{\rm HS}^2\le H-\alpha^2,\qquad
 \int u Ku
 =\iint u(y)(K_s(y,z)+\alpha)u(z)\,dy\,dz-\alpha\left(\int u\right)^2
 \le \sqrt{H-\alpha^2}\,U^2 .
\]
This is Cauchy–Schwarz on the square. It works even when \(u\) has
subsequently acquired a nonzero mean.

For the energy derivative, integration of the transport part by parts
gives zero flux at one and \(-b_1(0)u(0)^2/2\) at zero. The diagonal
rate is \((1-b'_1)/2+\langle b'\rangle\). At each radius,
\(\langle b'-b'_1\rangle\le r y d_S^+/2\), where \(d_S^+\) bounds the
whole chord locally. This follows by integrating the variation bound
times \(1-\theta\). Let \(k\) bound \(b'\), and take
\[
 \lambda\ge
 \sup_{y}\left(\frac{1+\sup_\theta b'(y)}2+
                         \frac{ry d_S^+(y)}4\right)
    +\sqrt{H-(1-b_{\rm ax}^+)^2}
\]
with a common upper axis lapse \(b_{\rm ax}^+\le1\) and all quantities
uniform on the slab. Then \(U'\le\lambda U\) and \(V'\le kV+vU\).
The first estimate follows for the square by integration, the second
from characteristics. Derivative inequalities for sup norms below
are likewise in integrated form.

## 4. Wave, slope and curvature estimates

For scalar coefficients \(a_1,b_1^*\) at the current point, put
\[
 {\cal C}(a_1,b_1^*)=4\sqrt{a_1^2\ell^2/y^2+(b_1^*)^2 R_m},\qquad
 {\cal B}(p,t)={\cal C}(-(1-F)p+y tG,-bp-tG).
\]
Then \(4(a_1 A/y+b_1^* B)\) is bounded in absolute value by
\({\cal C}(a_1,b_1^*)U\) using disjoint supports and \(\|q\|_2\le U\).
Consequently \(p\dot b+t\dot G\) costs \({\cal B}(p,t)U\).
In each price below take the supremum over the slab, all spatial
cells and the chord **after** grouping the coefficients as indicated.

### Wave

The difference transport equation for \(\Delta w\) has diagonal
\(2b'_1-1\) and source \(w'_0\Delta b+2w_0\Delta b'+\Delta R\).
With \(C=2w_0-3n\), its source is the chord average of
\[
 \begin{aligned}
 &4(a_1 A/y+b_1^* B)+Zq,\\
 a_1&=-(1-F)w'_0+C(y b'+1/y)+2y^2n^3G,\\
 b_1^*&=-bw'_0-C b'-2yn^3G.
 \end{aligned}
\]
This follows by varying \(R\) with \(\dot n=q/y\).
Away from zero one possible split uses
\(w_U={\cal C}(a_1,b_1^*)\), \(w_V=2|Z|\). The term \(C/y\)
in \(a_1\) can be priced entirely or partially against \(V\).
Indeed, with \(B_y=\sup_{[0,y]}|nb|\), Cauchy–Schwarz and
\(\int_0^y q^2\le\int_0^y u^2\) give
\(|A|\le B_y y^2 V/\sqrt3\).

There is a sharper estimate. Assume \(V>0\), since \(A=0\)
otherwise. For \(|a|,|b|\le V\),
\[
 |a-b|\le V-ab/V,\qquad
 (V-ab/V)^2-(a-b)^2=(V^2-a^2)(V^2-b^2)/V^2 .
\]
The identity \(zq(z)=\int_0^z(u(z)-u(t))\,dt\) gives
\[
 |A|\le B_y\int_{0<t<z<y}|u(z)-u(t)|\,dt\,dz
 \le\frac{B_y}{2}\left(y^2V-\frac{(\int_0^y u)^2}{V}\right)
 \le B_y y^2 V/2 .
\]
The middle estimate uses symmetry of the integrand over the square.

Thus, for any \(0\le\theta_c\le1\), the implemented choice
\(\kappa=1/2\) gives
\[
 w_U={\cal C}(a_1-\theta_c C/y,b_1^*),\qquad
 w_V=2|Z|+4\theta_c\kappa |C|B_y.
\]
On the first cell set \(\theta_c=1\) and cancel the singular part
symbolically. Set a common \(w_V\) to cover this value there and
\(2|Z|\) everywhere else. On each other cell choose a fraction
\(\theta_c\) whose additional charge fits in the remaining common
allowance. Zero always works, so the smaller \(w_U\) from this
choice and zero can be taken while keeping that same \(w_V\).

### Slope

Subtract the slope laws using \(D_{b_1}\). After diagonal
\(3b'_1-2\) the forcing is
\[
 w''_0\Delta b+3w'_0\Delta b'+
 2b''_1\Delta w+2w_0\Delta b''+\Delta R'.
\]
Separate \(2b''_1\Delta w\). Varying the other terms gives the
average of
\(w''_0\dot b+C_u\dot G+C_n\dot n+C_S\dot S+Z\Delta w\), with
\[
 \begin{aligned}
 C_u&=6n^2w-16n^3+4y^2n^5+4n^2w_0,\\
 C_n&=(12nw-48n^2+20y^2n^4+8nw_0)G+12S,\\
 C_S&=3yw'_0-4w_0-3w+12n .
 \end{aligned}
\]
The \(w\) in \(-3w\) is the chord field. Use \(d_U={\cal B}(w''_0,C_u)\)
and \(d_W=2|b''|+|Z|+|C_n|/2+|C_S|d_S\) with each summand
enclosed on the same cell over the whole chord, in particular at
endpoint 1 for \(b''\).

### Curvature

For \(C^2\) inputs let \(p=w'\) and \(m=n'=A_2p\). Differentiating
the averages gives \(S'=4A_3(Gn(m+yn^3))\). Regrouping the expression
for \(R_2\) from §1 gives
\[
 \begin{aligned}
 R_2&=G P_2+S Q_2+S'H_2,\qquad Q_2=12m-13p,\quad H_2=12n-7w,\\
 P_2&=16n^2p+(20nw-48n^2+20y^2n^4)m+20yn^4w-24yn^5+8y^3n^7 .
 \end{aligned}
\]
The forcing beyond diagonal \(4b'_1-3\) is
\(w'''_0\Delta b+4w''_0\Delta b'+\Delta R_2\). Only the reference
requires a third derivative.

First vary \(R_2\) with \(p,m\) held at their background values
\(p_0,m_0\) everywhere, including inside \(S'\). Then restore the
two derivatives at the perturbed endpoint. This is exact because
\(R_2\) is affine in the frozen inputs at fixed \(w,n,G,S\).
In the first step use
\[
 \begin{aligned}
 T_0&=4A_3(Gn(m_0+yn^3)),\\
 s_W&=4A_3\!\left(G\left[
   |m_0|(1/2+|n|N)+y|n|^3(2+|n|N)\right]\right),\\
 s_D&=(4/3)A_3(G|n|).
 \end{aligned}
\]
The bound \(|\dot T_0|\le s_W W\) follows by the product rule.
Restoring \(m\) at endpoint 1 changes this term by at most \(s_D D\)
since \(\|\Delta m\|_\infty\le D/3\). With \(P_2,Q_2\) and the
partial derivatives evaluated on the frozen chord, the coefficients are
\[
 \begin{aligned}
 t_U&={\cal B}(w'''_0,P_2),\\
 t_W&=G(|P_{2,n}|/2+|P_{2,w}|)+13|T_0|
       +|Q_2+4y w''_0|d_S+|H_2|s_W,\\
 t_D&=|16Gn^2-13S|+
       |(20nw-48n^2+20y^2n^4)G+12S|/3+|H_2|s_D .
 \end{aligned}
\]
Here \(|\dot H_2|\le13W\). The \(t_D\) coefficients need only cover
the perturbed endpoint and are enclosed on the whole chord as well.

## 5. Signed diagonal rates and the event

The pointwise diagonal upper bounds may be negative. On any prefix of a
slab let \(X\) be one of \(W,D,D_2\), \(a\) its diagonal upper
bound and \(f\) its nonnegative forcing bound. For every characteristic
ending at time \(s\) the entire backward segment lies on the core.
Variation of constants along that segment and then the supremum over
endpoints give
\[
 X(s)\le e^{a(s-s_0)}X(s_0)+\int_{s_0}^s e^{a(s-t)} f(t)\,dt.
\]
In particular damping applies even at the top derivative and on the
stationary characteristic. In the order \(U,V,W,D,D_2\) the comparison
matrix on each slab is
\[
 \begin{pmatrix}
 \lambda&0&0&0&0\\
 v&k&0&0&0\\
 w_U&w_V&2k-1&0&0\\
 d_U&0&d_W&3k-2&0\\
 t_U&0&t_W&t_D&4k-3
 \end{pmatrix}.
\]
Substituting the earlier row bounds in order is legitimate because
all off-diagonal entries and the scalar propagators are nonnegative.
The first four rows are independent of the fifth.

The [slab calculation](../bounds.hpp) uses the order
\(c,k,\lambda,v,w_U,w_V,d_U,d_W,A_b,|w'_0(0)|,t_U,t_W,t_D,\chi\)
where \(c=ds/d\sigma\) is the physical rate in optical phase and
\[
 A_b=4(\sup b(0))\sqrt{\sup R_m(0)},\qquad
 \chi=\sup_{0\le y<1}\frac{1-b(y)}{1-y}.
\]
The factor \(A_b\) bounds the axis lapse variation per unit \(U\)
by §2. The ratio in \(\chi\)
is the mean of \(b'\) over \([y,1]\), including its limit at one.
Hence \(1-\chi\) bounds \((b-y)/(1-y)\) from below. A signed
half-period reverses \(n,w\) and their spatial derivatives together.
In particular \(L,M,a,d\) all reverse, leaving the kernel unchanged.
Both arguments of \({\cal C}\) or \({\cal B}\) reverse together or
remain fixed, and all other absolute charges are unchanged. The same
table covers a further partial cycle.

Suppose the [propagation](../time/verify.py) bounds \(W<r\) strictly
on all prefixes and gives finite \(D\) through \(T+.08\). Then neither
a first equality \(W=r\) nor a finite end of existence can intervene,
by continuity and the continuation proof of §1. The computed bounds
apply to the actual solution. For the central signal \(n(s,0)\),
\[
 2n_s(s,0)=b(s,0)w'(s,0)-w(s,0),\qquad
 |\Delta n(s,0)|\le W/2,\qquad
 |\Delta n_s(s,0)|\le(D+W+A_b|w'_0(0)|U)/2,
\]
using \(b_1(0)\le1\). Subtract the last bound from the absolute slope
floors on the [departure and arrival windows](../axis/verify.py).
If they stay positive, the perturbed velocity increases strictly on
\([0,.08]\) from zero and decreases strictly on
\([T-.08,T+.08]\). Positivity on the intervening interval and opposite
arrival endpoint signs follow by subtracting \(W/2\) from the
corresponding margins. There is exactly one positive-time zero in the
comparison interval, and it is simple and falling.

For timing, let \(s_*>0\) lower-bound the magnitude of the **reference**
slope within \(10^{-4}\) of \(T\), and \(W_*\) bound \(W\) through
\(T+10^{-4}\). If \(\delta=W_*/(2s_*)<10^{-4}\), the reference
velocity at \(T\pm\delta\) has the two opposite weak margins
\(\pm W_*/2\) by integration. Thus the perturbed zero lies within
\(\delta\) of \(T\), including equality. The case \(W_*=0\) gives
a zero at \(T\) directly. The slope argument for uniqueness is
independent of this timing refinement.

## 6. Exact checks

[laurent.py](laurent.py) represents finite sums of Laurent monomials in
independent jet coordinates with rational coefficients. Exponents add
under multiplication. Only nonzero monomials admit negative powers.
The derivation on a monomial with exponents \(k_j\) sums the terms with
factor \(k_j\), exponent \(j\) reduced by one and multiplier equal to
the assigned derivative of coordinate \(j\). The radial relations in
§1 and the variations in §2 supply these assignments. Each tested
identity requires a zero coefficient difference at **every** monomial.
All divisions by radial coordinates in these computations are on the
open radial interval. The preceding analytic estimates supply their
limits.

[verify.py](verify.py) checks 65 identities, including the exact
initial integrals, the integrated covariance primitive and the curvature
variation with frozen derivatives. The six controls in
[test_algebra.py](test_algebra.py) use a separate univariate polynomial
representation for direct integrations and a formal nonconstant solution
of the lapse equation through order 26 for the curvature test. A
wrong-sign monomial and a missing product term are rejected. The
calculation uses the Python standard library only. It certifies algebraic
equalities, with the differential inequalities and continuation argued
above and the numerical enclosures supplied separately.

~~~sh
set -e
d=review/return-reconstruction/algebra
w=$(mktemp -d)
.venv/bin/python -E -B -S "$d/verify.py" --out "$w"
cmp "$d/certificate.json" "$w/certificate.json"
.venv/bin/python -E -B -S "$d/test_algebra.py" -v
~~~
