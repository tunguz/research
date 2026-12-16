# A positive mode integral near every homogeneous bifurcation

The response in the [sign question](README.md) has a signed integral
on every non-affine profile. Near **each** homogeneous seed both
individual jet contributions have pointwise positive densities
away from their isolated mode zeros. The argument gives explicit
bounds on the density factors on the seeds themselves. These are
independent of the [seed multiplier calculation](seed.md).
The [tilted resonance proof](jacobi_sign.md) uses the same
Wronskian identity with a modified comparison field at the affine
limit. Here the positive factors belong to the actual incoming
jet variations on the non-affine solutions.

The [multiple intersections](limit_sign.md) obstruct extending
positivity to the whole parameter range. Section 3 describes the
cancellations using a single monotone variable on each half lobe.

## 1. Exact integral with a moving singular endpoint

Take a regular non-affine solution on \([0,\ell]\) in volume
coordinate, with \(Q_x(0)=1,\ Q_x(\ell)=-k\). Use
\[
 q=\sqrt Q,\quad dx=q\,ds,\quad r=Q_x/q,\quad 0\le s\le T,\qquad
 W=G_{xxx}/G,\quad Z=q^{7/2}W .
\]
Here \(q\) denotes the square root of \(Q\).
Use \(g=G(0),\ p=P(0),\ D=K/(2gp)\). Differentiate the incoming shot
at **fixed proper distance \(s\)** under either of the two
variations \(\delta_p=p\partial_p,\ \delta_D=D\partial_D\),
holding the other two initial jets fixed. For either field put
\[
 H=\delta G,\quad X=\delta r,\quad M(s)=\int_0^s q(u)^2H(u)\,du,\qquad
 B=H-\frac{3q_s M}{q^3}=q\left(\frac{M}{q^3}\right)_s .
\]
These are first variations on an open interval. No condition is
imposed on the outgoing field.

Use a star for measurements from the **right** axis in its own
unit inward normalization. Thus \(W_*=-k^3 W(\ell)\), and
\(\dot I_{L,*},\dot I_{J,*}\) are the derivatives of the two
integrals under the right variation of the [response rule](README.md).
Then
\[
 \boxed{\begin{aligned}
 -W_*(\dot I_{L,*}-\dot I_{J,*})&=\frac{35}{2k}\int_0^T Z^2 B_p\,ds,\\
 -W_*\,\dot I_{J,*}&=\frac{35}{2k}\int_0^T Z^2 B_D\,ds .
 \end{aligned}}                                                    \tag{1}
\]
The sum gives the desired response. The factor \(B\) can be
computed from \(H\) by one quadrature. Equivalently
\(B=H-rX/4\).

**Derivation.** Vary \(r_s=6G-2-r^2/2\), using \(q_s/q=r/2\).
Then \((q^2X)_s=6q^2 H\) and \(X=6M/q^2\). In the
[mode equation](../../../UNIFORM_SHOT.md#4-an-explicit-time-bound)
\(Z_{ss}+VZ=0\) we have
\[
 V=\tfrac{35}2G-\tfrac52-\tfrac{35}{16}r^2,\qquad
 \delta V=\tfrac{35}2 B,\qquad
 \int_0^T Z^2\delta V\,ds=[Z_s\delta Z-Z\delta Z_s]_0^T .
\]
There is no term at zero. To evaluate the other end use \(z=T-s\).
At the regular reference solution \(q\sim kz/2,\ \ell-x\sim kz^2/4\).
Writing \(\tau\) for the right cap angle gives
\[
 Z=c z^{7/2}+o(z^{7/2}),\qquad
 \delta Z=d z^{-5/2}+o(z^{-5/2}),\qquad
 c=(k/2)^{7/2}W(\ell),\quad
 d=-2(4/k)^3(k/2)^{7/2}\delta\tau/\sqrt3 .
\]
Indeed \(\delta\log G\) has the term
\(\delta\tau\log(\ell-x)/\sqrt3\) in the translated cap coordinate.
The third derivative in the increasing \(x\) orientation gives
\(-2\delta\tau/(\sqrt3(\ell-x)^3)\) in \(\delta W\).
Changing the proper length contributes only \(O(z^{5/2})\)
to the derivative of the reference \(Z\). The differentiated
[cap expansions](support.md#three-weights-for-a-single-potential-variation)
justify the powers also after one \(z\partial_z\). Passing to
proper distance uses the integrable expansion of \(1/\sqrt Q\)
in the translated coordinate with analytic parameter dependence.
Consequently the boundary term is
\(-6cd=2\sqrt3\, k^4 W(\ell)\delta\tau\).
Apply the [three jet derivatives](variation.md#all-three-derivatives-from-one-opposite-end-field)
and divide their common-volume integrals by \(k\) to obtain the
starred ones. This gives (1).

## 2. Pointwise positivity of both factors near every seed

Put \(l=n+3,\ \lambda=l(l+1),\ b=10/(3\lambda-8),\
m=(1-b)/3\). On the homogeneous profile \(G=m\),
\(Q=x(1-bx),\ p=2m(1-m),\ D=p(1-2m)\), use
\[
 \theta=\sqrt b\,s,\quad y=\cos\theta=1-2bx,\quad
 t=\lambda(1-y)/2,\quad q=\sin\theta/(2\sqrt b),\quad 0<\theta<\pi .
\]
The density factors on this profile satisfy the bounds
\[
 \boxed{\quad B_p\ge C_p\,t/2320,\qquad
 B_D\ge C_D\,t\min(t,1)/320,\quad
 C_p=\frac{4(1-m)p}{b^2\lambda(\lambda-2)},\quad
 C_D=\frac{2D}{b^2\lambda(\lambda-2)} .\quad}                        \tag{2}
\]
Although \(Z\) vanishes identically at the seed, \(B_p,B_D\) are
well defined. Strict positivity persists on the entire open interval
for all nearby regular solutions, with a neighborhood allowed to
depend on the order. Hence (1) gives **two** strictly positive
integrals on every nearby non-affine solution. In particular
\(0<\dot I_{J,*}/\dot I_{L,*}<1\) there.

**The two tangents.** Use \(P_l(1)=1\) for the Legendre polynomial.
The linearization gives
\[
 H_p=C_p(1-P_l(y)+a t),\qquad
 H_D=C_D(P_l(y)-1+t),\qquad a=\frac{\lambda-6}{4(\lambda-1)}.
                                                                    \tag{3}
\]
In fact the reference \(G\) is constant, so the warp variation at
fixed \(s\) equals that at fixed \(x\). The axis values for
\((H,H_x,H_{xx})\) are \((0,p,-2(1-m)p)\) and \((0,0,D)\),
respectively. Their second derivatives solve
\(Q H_{xxxx}+3Q_x H_{xxx}+10m H_{xx}=0\) by the
[scalar jet equations](../../../UNIFORM_SHOT.md#1-bounds-on-the-two-input-jets).
The regular solution for \(H_{xx}\) is proportional to \(P_l''(y)\)
by twice differentiating the Legendre equation, since \(10m/b=\lambda-6\).
Use \(P_l'(1)=\lambda/2,\ P_l''(1)=\lambda(\lambda-2)/8\) to
recover (3).

**One estimate for every \(l\ge5\).** For \(0\le y\le1\), set
\(u=2P_l'(y)/\lambda\). Then
\[
                  u>-1/5,\qquad
              1-u\ge\tfrac1{10}\min(t,1).                         \tag{4}
\]
Here are details of the finite algebra behind this uniform estimate.
In \(t\) the expansion is
\[
 u=\sum_{j=0}^{l-1}
 \frac{(-t)^j}{j!(j+1)!}\prod_{i=1}^j(1-i(i+1)/\lambda).
\]
On \(0\le t\le6\) the partial sums to powers 7 and 8 are lower
and upper bounds by alternating tails. Terms beyond termination
are zero. This also bounds \(u_t\) at \(t=6\) by the respective
derivatives, since the tail terms still decrease in magnitude.
The [rational check](pencil_sign.py) in the Bernstein basis
on \(0\le t/6,30/\lambda\le1\) gives
\(u\ge-103/625,\ u\le1-t/10\) on this rectangle at the allowed
indices, and \(|u(6)|\le1/6,\ |u_t(6)|\le1/70\).
For \(6\le t\le\lambda/2\), use
\[
 E=u^2+\frac{(1-y^2)u_y^2}{\lambda-2},\qquad
 E_y=\frac{6y\,u_y^2}{\lambda-2}\ge0 .
\]
At \(t=6\), \(E\le1/36+6(15/14)/70^2<1/25\). This proves (4).

**From tangents to the positive integrand.** For
\(0<\theta\le\pi/2\) the factor \(B\) is
\[
 H(\theta)-\frac{3\cos\theta}{\sin^3\theta}
                  \int_0^\theta \sin^2 v\, H(v)\,dv .
\]
For nonnegative nondecreasing \(H\), replacing \(\cos\theta\)
under the integral by \(\cos v\) gives a lower bound. Subtract
inside the resulting normalized average and retain just
\(0\le v\le\theta/2\). The mass there is at least \(1/8\) and
\(t(\theta/2)\le t(\theta)/2\). Thus
\[
 B\ge \tfrac18\big(H(t)-H(t/2)\big)
\]
where the arguments on the right now use \(t\).
For \(H_D\) its normalized derivative is \(1-u\). The second
bound of (4) also holds for \(l=3,4\), directly from
\(u=(5y^2-1)/4,(7y^3-3y)/4\), respectively. This proves the
second bound in (2). For \(H_p\) its normalized derivative is
\(a+u\ge 6/29-1/5=1/145\) for \(l\ge5\). This proves the
first bound in (2) in this case.

For \(l=3,4\), \(a+u\ge1/145\) on \(1/2\le y\le1\) directly.
For \(0\le y\le1/2\), \(H_p/C_p\) lies in \([7/4,9/4]\)
and \([2,5/2]\), respectively, by the two polynomials in the
rational check. The same upper bounds apply all the way to \(y=1\)
by the preceding monotonicity. The mass of the subtracted term
in \(B\) is no more than \(3y/(1+2y)\le3/4\), since
\[
 \int_0^\theta \sin^2 v\,dv\le \frac{\sin^3\theta}{1+2\cos\theta}
\]
by differentiation. Thus \(B_p/C_p\ge1/16\), enough as \(t\le10\).
On the other half \(y\le0\) we have \(t\ge6\) and
\(|P_l(y)|\le1\), so (3) gives \(H_p/C_p\ge a t\),
\(H_D/C_D\ge t-2\). Both are positive. The integral correction
in \(B\) adds a nonnegative quantity there, finishing (2).

**Persistence to the axes.** At the initial axis,
\(H_p=p s^2/4+O(s^4)\) and \(H_D=D s^4/32+O(s^6)\)
also hold on nearby profiles by the regular equations. Indeed
\(x=s^2/4+O(s^4)\), and varying \(D\) at fixed \(g,p\)
first affects \(Q\) at order \(x^4\). For either leading
term \(c s^d\), \(B\sim dc s^d/(d+3)\) uniformly.
At the opposite axis, \(H=O(1+|\log z|)\) uniformly by the
same cap argument as in §1. Thus \(M(T)\) is continuous, and
strictly positive at the seed by (3) and the preceding bounds.
It follows that \(z^3 B\to 12 M(T)/k^2>0\) uniformly after
shrinking the neighborhood. On the remaining compact middle
interval use continuous dependence and (2). This proves the
local assertion without assuming a sign for any matching derivative.

## 3. Exact cancellation test beyond the positive region

For radial differentiation take \(B=B_p+B_D\) in (1).
Set \(S=Q^3W,\ Y=G_{xx}\). In proper distance
\[
                S_s=-10q^5Y,\qquad Y_s=(G/q^5)S .
\]
On each nodal interval of \(S\), including the cap intervals,
\(Y\) is strictly monotone, and \(S\) vanishes at both ends.
Hence \(|S|\) has just one maximum there. Write \(m_j\) for its
height and \(s_j^-(v)<s_j^+(v)\) for the two points with
\(S^2=v\), \(0<v<m_j^2\). Then
\[
 -\frac{2k}{35} W_* \dot I_{L,*}
   =\sum_j\int_0^{m_j^2}
        \left(\int_{s_j^-(v)}^{s_j^+(v)}\frac{B(s)}{q(s)^5}\,ds\right)dv .
                                                                    \tag{5}
\]
This follows by integrating the indicators of \(0<v<S^2(s)\),
since \(Z^2=S^2/q^5\). Absolute integrability follows from §1,
even at the moving cap. Thus nonnegative integrals between equal
heights, with at least one strict, suffice for the sign. A reversal
requires a negative integral on one of these paired intervals,
even if the sign is positive near both axes. The test applies
separately to \(B_p\) and \(B_D\) as well.

**Consequence for detachment.** At a maximum of \(g\) on a
detached component the two sums must vanish **separately** by
the [support test](support.md). In particular the plane curve
\((B_p(s),B_D(s))\) must enter both open sides of **every**
line through the origin, with the same assertion for the two
paired inner integrals in (5) as \(j,v\) vary. For the plane
curve this follows from (1), since no nonzero linear combination
vanishes identically by the distinct initial powers \(s^2,s^4\).
For the paired integrals, take \(v\downarrow0\) on the first
lobe. At its initial end \(S^2\sim c s^{12}\), \(c>0\), and
\(B_p/q^5\) and \(B_D/q^5\) have positive leading terms of
orders \(s^{-3},s^{-1}\), respectively. If there is an interior
zero terminating that lobe, the other limit is regular. Thus
the two inner integrals have distinct divergences, a power
and a logarithm. This proves linear independence, so vanishing
of the two sums forces both signs for every nonzero combination.
The paired assertion here only needs orders \(n\ge1\), which
include all remaining possible detached orders. These conditions
have not been excluded in general.

Run the exact checks with Python and SymPy from the project root.

~~~sh
python3 -B research/detached/general/pencil_sign.py
~~~

With the additional flag **--numerical**, the script runs a
floating-point check using NumPy, SciPy and the stored census. It
reconstructs \(S\) independently of third derivatives from the
[cubic pencil determinant](../../../ADS_PENCIL.md#2-the-cubic-pencil-and-its-roots)
\[
 S=2QG(R-2A)-\det\mathcal M
\]
and integrates the two right sides of (1) to the cut \(r=-100\).
For the two signs at each order 0–5 with \(g=0.21,\ K=0.024\),
the 24 comparisons with the
[interior alternating form](variation_numerical.py) had maximum
relative error below \(6.2\cdot10^{-9}\). All of those integrals
were positive, though the radial factor \(B_p+B_D\) was below
\(-0.001\) at some quadrature point on six of the twelve profiles.
These are diagnostics without error enclosures. The differential
and global arguments above are written proofs outside Lean.
