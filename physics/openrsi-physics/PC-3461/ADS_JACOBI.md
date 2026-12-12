# A Jacobi field test for changes in the additional high-order circles

Use the normalized equations with \(\Lambda=-1,\ c=1\), and fix
\(0<K<32/729\). In this note a stable shot means a regular half-line,
with \(x=0,\ Q_x=1\) at its initial axis, tending to \(E_+\) in
[the long-interval equations](FIXED_K_TAIL.md#1-the-middle-of-a-long-profile).
Write
\[
 U=\log(G^2P),\quad h=-\tfrac12\log P,\qquad
 u=U_x,\quad w=h_x/u,\qquad
 V=6-8G+2\left(Q(\log((e^U)_x))_x\right)_x .
\]
Use \((U_L,h_L)\) as coordinates at the left axis. Work on **nonconstant**
stable shots. In particular \(u>0\) as shown below.
Let \(\Phi\) be the analytic stable graph test from
[the fixed-level analysis](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n)
on a local incoming cut, positive for excess \(p=U_s\).
Let \(R\) denote its limiting log slope offset as in the same analysis.

**Theorem.** Solve just one scalar Jacobi equation from the axis,
\[
 (Q e_x)_x+V e=0,\qquad e(0)=1,\qquad e\ \text{regular}. \tag{1}
\]
Then
\[
 \begin{aligned}
    \partial_{h_L}\Phi=0
        &\quad\Longleftrightarrow\quad e(x)=O(x^{-5/2})\quad(x\to\infty),\\
    d_{(U_L,h_L)}\Phi=0
        &\quad\Longleftrightarrow\quad
             e(x)=O(x^{-5/2})\quad\text{and}\quad
             \int_0^\infty w_x e\,dx=0 .
 \end{aligned} \tag{2}
\]
In the first case there is an exact formula for the convergent moment,
\[
 6\int_0^\infty w_x e\,dx
       =-\partial_{h_L}R
       =\frac{q_\infty c}{\gamma}
            \lim_{s\to\infty}e^{-\gamma s}\partial_{U_L}p(s).
 \tag{3}
\]
Here \(c\ne0\) is a fast decay coefficient defined in section 2, and the
last limit is a strictly positive factor times \(\partial_{U_L}\Phi\).

**Consequence.** If \(m_+(K)+m_-(K)>0\) in the
[stabilized high-order count](TAIL_STABILIZATION.md), then at
some \(K'\in[K,32/729)\) a nonconstant stable shot satisfies **both**
conditions in the second row of (2). It is enough to exclude those
simultaneous conditions on a band to prevent changes of the two
integers there. Neither condition alone is used as a transversality
test. In fact by [the end oscillations](ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines)
the first condition holds infinitely often at every \(K\).

We do not know here whether the second row can occur. The
[algebra checks](verify_ads_jacobi.py) concern the reduction to a
single scalar equation and its companion identities.

## 1. Reduction at fixed \(U\)

Use
\[
 \begin{gathered}
 q=\sqrt Q,\quad dx/ds=q,\quad r=Q_x/q,\quad p=U_s,\quad y=h_s,\\
 G=e^{U/2+h},\qquad L=e^{-U/2-3h},\qquad J=K e^{-U/2+3h},\qquad
 D=6G+L+J-4 .
 \end{gathered}
\]
The equations and the energy in volume coordinate are
\[
 \begin{aligned}
 U_{xx}&=-u^2/4-3h_x^2,&
 (Qh_x)_x&=-D_h/6,\\
 (Qu)_x&=D,& Q_{xx}&=6G-2,&
 Q_x u-Q(u^2/4+3h_x^2)&=D .
 \end{aligned} \tag{4}
\]
As \(s\to+\infty\) we have \(q\sim q_\infty e^{\gamma s}\) with
\(q_\infty>0\), \(x\sim q/\gamma\), \(p=O(e^{-\gamma s})\), and
\(y\) is a nonzero sinusoid times \(e^{-\gamma s/2}\) up to
\(O(e^{-\gamma s})\), by
[the stable half-line expansion](ADS_VARIATION.md#a-half-line-formula).
Here \(\gamma,\omega>0\) are the same decay and frequency parameters
as there. Since \(u=p/q\to0\), integration of the first equation
shows that \(u>0\) everywhere and
\[
 u\asymp x^{-2},\qquad w=O(x^{1/2}),\qquad w_x=O(x^{-1/2})
        \quad(x\to\infty).
 \tag{5}
\]
For the lower bound integrate \(3y^2/q\) over one full period
in \(s\). The derivative bound follows from (4). Also
\(Q\asymp x^2,\ Q_x=O(x),\ h_x=O(x^{-3/2}),\ h_{xx}=O(x^{-5/2})\)
and \(V=O(1)\), again from (4) and (5).

Take the variation \(v\) in \(h_L\) with \(U_L,K\) and initial
slope fixed, defined at each finite \(x\) by the regular initial
value problem. Use \(\delta\) for this variation at fixed \(x\).
Put
\[
 T=\delta U/u,\qquad e=\delta h-h_x T .
\]
In particular \(e\) is the variation in \(h\) measured at fixed \(U\),
and is unchanged if the variation is taken at fixed \(s\) in this
formula for \(e\). Initially \(e=1,\ T=0\).
The flux of [the variational identity](ADS_VARIATION.md#pointwise-first-variation)
vanishes for \(v\), since it equals \(-\delta U_L\).
Substituting the above variables in that flux and then varying the
first equation of (4) gives, respectively,
\[
 \delta Q=Q_x T-2Q T_x-6Qwe,\qquad T_{xx}=-6w e_x . \tag{6}
\]
The initial slope condition is \(T_x(0)=-6w(0)e(0)\). Thus
\[
                   (T_x+6we)_x=6w_x e . \tag{7}
\]

To verify (1), vary the \(h\) equation in (4). The variation of
\(Qh_x\) is
\[
   -\tfrac16 D_h T - Qh_x T_x + Q e_x -6Q h_x w e .
\]
After differentiation the terms in \(T\) cancel against the
variation of the source, as do the terms in \(T_x\). Finally
(6) cancels the extra term in \(e_x\). This gives (1) with
potential
\[
 \frac{D_{hh}}6-6(Qh_x w)_x
   =6-8G+2\big(Q(u+u_x/u)\big)_x=V .
\]
Here \(D_{hh}/6=6-8G+3D/2\) and \(u+u_x/u=3u/4-3h_x w\).
The regular solution is unique by integrating (1) twice from zero
using \(Q=x+O(x^2)\), which gives a contraction on a short interval.
One related exact identity is
\[
                  (Qw)_{xx}+V w=-G . \tag{8}
\]
Indeed \(Qu w_x=-D_h/6-Dw\). Differentiating, using (4) and
\(D_{hU}=6G-D_h/2,\ D_U=6G-2-D/2\), gives (8).

## 2. Stable and fast fields at infinity

Work now with variations at fixed proper time \(s\) measured from
the initial axis. On a late cut the regular energy coordinates are
\((r,p,\Gamma)\) with
\(\Gamma=(q^2G_{xx}/G,q^3 G_{xxx}/G)\). The scale \(q>0\) evolves
separately by \(q_s=rq/2\).
Call a variation stable if its value on the cut is tangent to the
analytic stable graph \(p=P_s(r,\Gamma)\) for these coordinates.
Here \(P_s\) denotes the graph, not a derivative. For the axis
variations this is equivalent to annihilation of \(d\Phi\).

For a stable variation the derivatives of the asymptotic coefficients
in the half-line expansion are well defined by varying the cut data
within the stable graph, without any assumption on smoothness of its
intersection with regular axis data. Write the leading \(h-h_0\) term as
\(\rho e^{-\gamma s/2}\cos(\omega s+\varphi)\), \(\rho>0\).
The flux at infinity on such variations is
\[
    \mathcal F=\frac{6\omega^2}{\gamma}\,q_\infty\rho^2
                       (d\log\rho+\gamma\,d\varphi/(2\omega))
 \tag{9}
\]
by [the half-line calculation](ADS_VARIATION.md#a-half-line-formula).
Its evaluation needs only the stable trajectory from the cut onwards.

Suppose first that \(v\) is stable. Since \(\mathcal F(v)=0\),
subtract a multiple of time translation \(\partial_s\) from \(v\)
to kill both leading oscillator variations \(d\log\rho,d\varphi\).
Indeed \(\partial_s\) changes these coefficients by
\(-\gamma/2,\omega\). Then add a multiple of the scaling field
\(\mathcal D=q\partial_q\), with \(r,p,\Gamma\) unchanged, to kill
the variation of \(\log q_\infty\). Denote the resulting field by
\[
               v_f=v-\tau\partial_s+\beta\mathcal D .
\]
The time shift is constant and the scale acts at fixed \(s\).
Thus
\[
       \beta=-d\log q_\infty(v)+\gamma\,d\varphi(v)/\omega
             =-\partial_{h_L}R . \tag{10}
\]
For the last equality one can use the definition of the offset by
the stable incoming propagation. Its differential on tangent vectors
to the stable graph agrees with that of
\(\log q_\infty-\gamma\varphi/\omega\) by
[the slope formula](ADS_VARIATION.md#relation-to-the-slope-offset).
Explicitly, the incoming data in this propagation retain \(r,\Gamma,q\)
and replace \(p\) by \(P_s\), which leaves a tangent vector unchanged.
The divided mode differs from the true mode by a scalar of locally
fixed sign, so its phase differential is unchanged. The cut time and
all terminal constants are fixed here.

We claim
\[
 \begin{aligned}
  dr(v_f)&=c e^{-2\gamma s}+o(e^{-2\gamma s}),\qquad c\ne0,\\
  d\Gamma(v_f)&=O(e^{-5\gamma s/2}),\qquad dp(v_f)=O(e^{-3\gamma s}),\\
  dU(v_f)&=O(e^{-3\gamma s}),\qquad
  dh(v_f),dy(v_f)=O(e^{-5\gamma s/2}),\qquad
  d\log q(v_f)=O(e^{-2\gamma s}).
 \end{aligned} \tag{11}
\]
To verify this let \(\xi,\eta,\zeta\) be the variations of
\(r,p,\Gamma\) respectively, \(B=e^{-\gamma s/2}\), and
\(N=|\xi|+|\eta|+|\zeta|\).
From [the evolution in the energy coordinates](FIXED_K_TAIL.md#one-long-side-or-two)
and the stable estimates,
\[
 \begin{aligned}
 \xi_s+2\gamma\xi&=O(B|\xi|+|\eta|+|\zeta|),\\
 \eta_s-\gamma\eta&=O(B^2|\xi|+B(|\eta|+|\zeta|)),\\
 \zeta_s-M_+\zeta&=O(BN).
 \end{aligned} \tag{12}
\]
In fact \(G=m,\ y=0\) on \(p=\Gamma=0\) for all nearby \(r\), and
\(p_s=rp/2-p^2/4-3y^2\). The constant matrix \(M_+\) has exponential
equal to a fixed conjugate of a rotation times \(B\).
Initially \(N=O(B)\) from the stable estimates. The free vector
\(\lim_{s\to\infty}e^{-M_+s}\zeta\) vanishes by cancellation
of the oscillator variations, using the invertible limiting
linear correspondence in the same energy coordinates.

Integrate the last two rows backwards from infinity. If \(N=O(B^a)\)
then \(\eta,\zeta=O(B^{a+1})\). Integrating the first row forwards
gives \(N=O(B^{\min(a+1,4)})\), allowing a factor \(1+s\)
at \(a=3\). Iterating from \(a=1\), using \(a=7/2\) after that
possible loss, gives \(N=O(B^4)\). Thus
\(\zeta=O(B^5)\) and then \(\eta=O(B^6)\) from the sharper second
row. The first row now gives a limit \(c=\lim e^{2\gamma s}\xi\).
If it vanished the three rows could all be integrated backwards,
giving the zero solution. In detail, on \(s\ge s_0\) use
\(D_4=\sup N/B^4\). The last two rows give
\(|\eta|+|\zeta|\le C D_4 B^5\), then the first with zero limit gives
\(|\xi|\le C' D_4 B^5\). Taking \(s_0\) large forces \(D_4=0\).
The remaining variation of \(\log q\) would be zero also by its
normalization. That would make \(e=0\) since time translation and
scaling leave \(e\) unchanged, contradicting \(e(0)=1\).
Hence \(c\ne0\). Integrating \(U_s=p,\ (\log q)_s=r/2\) from
infinity gives the remaining \(U,q\) bounds in (11). The \(h,y\)
bounds follow by analytic recovery in the energy coordinates,
since their \(r\)-derivatives are \(O(B)\).

In particular \(e=dh(v_f)-w\,dU(v_f)=O(x^{-5/2})\).
To identify the moment, \(\delta U/u=T\) at fixed \(x\) must
account for the variation of \(x\) at fixed \(s\).
Since \(dx/ds=q\), the decomposition of \(v\) gives
\[
       dx(v)=\tau q-\beta x+b_*+O(x^{-1})
\]
with some constant \(b_*\). Indeed the remaining integrand is
\(q\,d\log q(v_f)=O(e^{-\gamma s})\). Thus
\[
 T=\frac{dU(v)}u-dx(v)
        =\beta x-b_*+O(x^{-1}),
\]
using \(dU(\partial_s)=p=qu\) and (5), (11).
Since \(w e=O(x^{-2})\) and \(w_x e=O(x^{-3})\), equation (7)
gives existence of \(\lim T_x\), which must be \(\beta\). This
proves the first equality in (3).

## 3. Necessity and sufficiency of the two tests

We first check the converse in the first row of (2). Suppose
\(e=O(x^{-5/2})\). Then \(e_x=O(x^{-7/2})\) by (1). Indeed \(Qe_x\)
has a finite limit by integrability and \(V=O(1)\), and a nonzero
limit would give a nonzero term of order \(1/x\) in \(e\).
By (5) and (7),
\[
 T_x=b_1+O(x^{-2}),\qquad T=b_1x+b_2+O(x^{-1}),\qquad
 T_{xx}=O(x^{-3}) .
\]
It follows from (6) that \(\delta Q=O(x^2),\ (\delta Q)_x=O(x)\).
Also \(\delta U=O(x^{-1}),\ \delta h=O(x^{-1/2})\), with their
\(x\)-derivatives bounded by \(O(x^{-2}),O(x^{-3/2})\) respectively.
Hence at fixed \(x\) the variation of the energy state
\((r,U,h,p,y)\) is bounded. The variation of proper time
\(s(x)=\int_0^x 1/q\) is \(O(1+\log x)\), since the varying
integrand at infinity is \(O(1/x)\) and the initial regular germ
makes the integral of its variation finite near zero.
Thus even at fixed \(s\) the energy variation is at most
\(O(1+s)\), also in the coordinates \((r,p,\Gamma)\).

By the [stable difference equation](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n)
the linearized difference from the stable graph is a scalar satisfying
\[
             \partial_s d(p-P_s)=(\gamma+\chi)\,d(p-P_s)
\]
along the stable orbit, where \(\chi\) is integrable at infinity.
It cannot grow at most linearly unless it vanishes identically.
Thus \(v\) is stable. This completes the first equivalence.

For the final identity use a second axis variation \(z\), now in
\(U_L\) at fixed \(h_L,K\) and fixed initial slope. Then
\[
  dp(z)=C_* e^{\gamma s}+o(e^{\gamma s}),\qquad
  dU(z)=(C_*/\gamma)e^{\gamma s}+o(e^{\gamma s}), \tag{13}
\]
with \(C_*\) a strictly positive factor times
\(\partial_{U_L}\Phi\). To justify the estimates, the linearized
state equations tend exponentially to their constant limits. Their
constant propagator on positive time is bounded by \(C e^{\gamma s}\)
since the eigenvalues are \(-2\gamma,\gamma,-\gamma/2\pm i\omega\).
Variation of constants and Gronwall give this same bound on the
state variation and on \(d\log q(z)\). Now \(dP_s\) has coefficients
tending to zero since the stable graph has vanishing derivative at
\(E_+\). In the scalar difference equation integration gives
\(C_*=\exp(-\gamma s_i+\int_{s_i}^\infty\chi\,ds)
\partial_{U_L}\Phi\) for the test at fixed cut time \(s_i\).
This proves the \(p\) estimate, then integration gives the \(U\)
estimate.

On the fixed-\(K\) energy space with the scale included, consider
the conserved one-form
\[
           \mathcal F=q\,[2\,dp+6y\,dh-(r-p/2)\,dU].
\]
Its conservation for families implies conservation of its exterior
derivative by pullback under the local flow. Also
\(\mathcal F(\partial_s)=0\) by the equations, so
\(d\mathcal F(\partial_s,\cdot)=0\), by the identity for the Lie
derivative of a one-form. Directly
\[
 d\mathcal F=d\log q\wedge\mathcal F
          +q[6\,dy\wedge dh-(dr-dp/2)\wedge dU].
 \tag{14}
\]
On the two-parameter surface of regular shots with unit initial
slope the one-form pulls back to \(-dU_L\), so
\(d\mathcal F(v,z)=0\) even when neither variation is tangent to
a smooth family of stable shots. Also
\(d\mathcal F(\mathcal D,z)=\mathcal F(z)=-1\).
Consequently, whenever \(v\) is stable,
\[
                   d\mathcal F(v_f,z)=-\beta .
\]
At infinity the first term in (14) on this pair tends to zero
because \(\mathcal F(v_f)=0\) and \(d\log q(v_f)\to0\).
In the second term all products tend to zero by (11) and (13)
except \(-q\,dr(v_f)dU(z)\), whose limit is
\(-q_\infty c C_*/\gamma\). This gives (3).
Since \(c\ne0\) and the factor relating \(C_*\) to
\(\partial_{U_L}\Phi\) is positive, the second equivalence in
(2) follows.

## 4. Consequence for components

Take any closed angular interval inside \((0,32/729)\).
If the second row of (2) never occurs there, then the stable
test has nonvanishing gradient in the two axis variables at every
limiting point of the positive extreme on the interval.
At the constant upper shot this follows directly from the
[transverse affine intersection](TAIL_STABILIZATION.md#counting-components-and-reassembling-the-fiber).
All other limiting points are nonconstant stable shots.

By compactness and the uniform \(C^1\) estimates of
[the band test](TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme)
the exact positive extreme at every sufficiently large order also
has nonzero gradient in the axis variables. Otherwise a sequence of
zeros with vanishing gradient would limit to a point just excluded.
The negative extreme is its reflection, and the intervening region
has regular coordinates \(K,\mathfrak r\) at each sign.
Thus projection to \(K\) on the whole compact order surface is a
submersion on this interval, including at the boundary fibers
in the sense of smooth extension across the two levels. The fibers
are diffeomorphic along the interval by lifting the unit vector
in \(K\). Equivalently one can lift on the positive extreme cut
at a fixed large negative offset, tangent to its two boundary
curves by the transverse interior parametrization. The number of
additional positive-end circles of each sign is constant, since
these circles never reach an affine point by the uniqueness of
the affine resonance on that side.

If either integer is positive at the chosen \(K\), extend the
interval from \(K\) to a fixed larger value sufficiently close to
\(32/729\) that the two integers vanish by
[the near-extremal classification](NEAR_EXTREMAL.md).
The preceding constancy would contradict this. Thus the two
Jacobi conditions must hold simultaneously somewhere on that
interval.

## 5. A second moment for the full gradient

At a shot satisfying both conditions of the second row of (2), put
\[
      b_0=-6\int_0^\infty (x w)_x e\,dx .
\]
We have the additional identity
\[
 \boxed{\displaystyle
        \frac{q_\infty c}{\gamma}
           \lim_{s\to\infty} e^{-\gamma s}\partial_{\log K}p(s)
                  =\frac23 b_0 .} \tag{15}
\]
The variation fixes both axis coordinates and the unit slope.
As in (13) the limit is a strictly positive factor times
\(\partial_{\log K}\Phi\).
Thus vanishing of the full gradient in \((U_L,h_L,\log K)\)
is equivalent to the decaying regular Jacobi solution with **both**
moments zero.

Indeed \(\beta=0\) gives \(T_x=-6\int_x^\infty w_x e-6we\) by (7).
The bounds at infinity give absolute convergence including the
first moment. Integrating from zero gives \(T(\infty)=b_0\).
Thus in the notation of section 2, \(b_*=-b_0\), and
\(dx(v_f)\to-b_0\) in proper time when we include \(x\) as one
more state evolving by \(x_s=q\).

Write
\[
 \mathcal A=Q(\log(GP))_x-\tfrac23(Q_x-x)
           =q(p/2-y-2r/3)+2x/3 .
\]
The log equations give \(\mathcal A_x=J\).
Consequently on the space including \(x,K\) the one-form
\[
            \overline{\mathcal F}
                  =\mathcal F-\mathcal A\,d\log K
\]
is conserved by [the pointwise variation](ADS_VARIATION.md#pointwise-first-variation).
Its pullback to the axis data is \(-dU_L+\tfrac23 d\log K\) and
it annihilates time translation. Thus for \(z_K\) the indicated
variation in \(\log K\) we have
\(d\overline{\mathcal F}(v_f,z_K)=0\), since now
\(v_f=v-\tau\partial_s\).

The state variations in \(z_K\) are \(O(e^{\gamma s})\) and (13)
holds with \(z_K\) and the corresponding limit \(C_K\). For this
extension, in the variational equation the explicit parameter
forcing is bounded in the same energy coordinates, giving the
same exponential upper bound by variation of constants. The
stable graph depends analytically on \(K\) near the incoming
cut and vanishes at \(\Gamma=0\) for every nearby \(K\).
Its parameter derivative therefore tends to zero at infinity.
Differentiate the scalar stable difference equation in the
parameter along the original orbit. Since the original difference
is zero, there is no extra forcing in that equation. This proves
the asserted formula for \(C_K\), exactly as in (13).

Now \(d\mathcal A(v_f)\to-2b_0/3\) by (11).
In (14) we have \(\mathcal F(z_K)=O(e^{\gamma s})\) by conservation
of \(\overline{\mathcal F}\) and the bound on \(\mathcal A\).
Thus the first term still tends to zero, and
\(d\mathcal F(v_f,z_K)\to-q_\infty c C_K/\gamma\).
Subtracting \(d\mathcal A(v_f)\) gives (15).
