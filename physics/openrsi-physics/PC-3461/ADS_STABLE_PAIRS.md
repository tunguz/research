# Pairs of stable half-lines with the same asymptotic data

Consider the open angular range \(0<K<32/729\), and simple left axes
with inward slope one at \(x=0\). Use \(t=\log K\) and the initial
coordinates \((t,U_L,h_L)\) of the [stable test](ADS_JACOBI.md), with
the left axis regular. We consider the three-dimensional parameter
space, allowing \(K\) to vary. This note gives an obstruction to
compact components of the regular section of the stable spheres.
In particular this supplies a test for the two possible sources of
closed high-order surfaces in the [band formula](ADS_BAND_TOPOLOGY.md).

Write
\[
 \begin{gathered}
 G=e^{U/2+h},\qquad P=e^{-2h},\qquad L=P/G,\qquad J=K/(GP^2),\\
 q=\sqrt Q,\quad dx/ds=q,\quad r=Q_x/q,\quad p=U_s,\quad y=h_s,\\
 \gamma=\sqrt{3m-1},\quad \omega=\sqrt{6-8m-\gamma^2/4},
 \qquad K=8m^3(1-m)^2(1-2m),\quad 1/3<m<1/2 .
 \end{gathered}
\]
Here a stable half-line tends to the upper state in proper time
\(s\to+\infty\). For a nonconstant such half-line fix the origin of
\(s\) by the first of
\[
       q\sim e^{\gamma s},\qquad
       h=h_++\rho e^{-\gamma s/2}\cos(\omega s+\theta)
                                +O(e^{-\gamma s}),\quad \rho>0 .
\]
We use the actual angle, with a continuous real lift specified on each
component as in section 1. Put \(I=\rho^2\).

**Theorem.** Suppose there is a compact component of the regular
stable section, including the possible double ends in forming that
section, in the open angular range. It cannot meet the affine locus.
One of the following occurs.

* The full gradient of the stable test vanishes at a nonconstant
  regular stable half-line. Then the variation \(\Delta=\partial_{h_L}\)
  at fixed \(U_L,t\) on that half-line has \(\Delta I=\Delta\theta=0\).
* There are two distinct nonconstant regular stable half-lines on this
  component with the same \(t,I,\theta\). Use \(\Delta\) for the
  first minus the second.

In **either** case, with \(s\) fixed in the chosen normalization,
\[
                     \lim_{s\to\infty}\Delta x(s)=0 .
                                                               \tag{1}
\]
At common volume coordinate \(x\) one has, for some \(C\ne0\),
\[
 \begin{aligned}
  \Delta Q &=C+O(x^{-1/2}),& \Delta Q_x&=O(x^{-3/2}),\\
  \Delta G,\ \Delta L,\ \Delta J&=O(x^{-5/2}),&
                \Delta U&=O(x^{-3}).
 \end{aligned}                                                  \tag{2}
\]
In particular the following absolutely convergent moment conditions
hold, on the volume half-line for the first row. For the remaining
rows use the angular variable \(v(x)=\int_0^x L\) on each shot and
take \(\Delta\) at **fixed \(v\)**, with
\(f=6G/L,\ j=J/L,\ d=1/L\).
\[
 \boxed{\begin{aligned}
  \int\Delta G&=\int\Delta L=\int\Delta J=0,\qquad
                                      6\int x\Delta G=-C,\\
  \int\Delta f&=\int\Delta j=\int\Delta d=0,\\
  \int v\Delta f&=-(L_++J_+)C,\qquad
                           \int v\Delta j=J_+ C ,
 \end{aligned}}                                                  \tag{3}
\]
where \(L_+=2(1-m),\ J_+=2(1-2m)\).

If the full gradient never vanishes on the component, there is
a family of pair requirements strengthening the second alternative.
For every \(\lambda\ge0\) there must be two distinct points on
the component with identical
\[
                 t,\qquad I,\qquad B,\qquad \theta-\lambda U_L ,
                                                               \tag{4}
\]
where \(B\) is defined by the variation formula in section 1. For
\(\lambda=0\) this gives the pair in (1)–(3). Unless some such pair
has both \(U_L\) and \(\theta\) equal, there must be uncountably many
pairs with identical \((t,I,B)\).

In particular a proof that neither type of difference in (1)–(3)
can occur would rule out compact stable components and both sources
of closed high-order surfaces on every compact interior angular
band. This does not on its own give a uniqueness theorem for the
asymptotic data or a count of the regular circles in a fixed plane.
The [symbolic checks](verify_ads_stable_pairs.py) verify algebra in
the projection, the fast decay coefficients and the angular moments.

## 1. A projection to four asymptotic parameters

The only affine members of the regular section are the two pole
curves \(A(K),D(K)\) of the [sphere construction](ADS_SPHERE.md).
Each runs through the entire open angular range, excluding the
possibility of either on the compact component. Away from them,
use the local analytic equation \(\Phi=0\) for the section in
\((t,U_L,h_L)\).

There is a real lift of \(\theta\) on the component. For instance
start the clockwise angle of the divided vector
\((q^2 G_{xx}/G,q^3G_{xxx}/G)/G_{xx}(0)\) at zero at the left axis.
This vector never vanishes in the interior and \(G_{xx}(0)\) has
constant nonzero sign there. Use the fixed change of basis near
the limiting state to the rotating coordinates, then subtract
\(\omega s\) and take the limit as in the
[stable phase calculation](TAIL_STABILIZATION.md). The linear
map to the leading oscillator of \(h-h_+,y\) is invertible, carries
the linear flows to one another, and varies with \(K\) on an interval.
Its angle shift can therefore also be given a real lift, including
the sign of \(G_{xx}(0)\). Equivalently, the angle at every fixed
positive distance from the axis has a real lift, and on the compact
component the rotating angles after subtraction converge uniformly
on sufficiently late cuts. Their limits have real lifts too by
using the unique small angle difference. The shift to the specified
proper-time origin is a single-valued real function. These lifted
angles are smooth locally on smooth sections, by the same integrable
rotation estimates.

Use the conserved form on the extended system with \(x,t\)
included, as in [the second moment calculation](ADS_JACOBI.md#5-a-second-moment-for-the-full-gradient),
\[
 \overline{\mathcal F}=q[2\,dp+6y\,dh-(r-p/2)dU]-\mathcal A\,dt,
 \qquad
 \mathcal A=q(p/2-y-2r/3)+2x/3 .
\]
First restrict to the **ambient** stable family of simple caps,
which allows singular left axes, normalized to inward slope one
and axis position zero. This family is smooth locally with \(t\)
a coordinate by the analytic stable graph, finite transport and
the simple-cap inverse. The [stable form](ADS_SPHERE.md#the-flux-at-a-singular-cap)
at fixed \(t\) gives, for some unique smooth \(B\),
\[
           \overline{\mathcal F}=a\,dI+3\omega I\,d\theta+B\,dt,
               \qquad a=3\omega^2/\gamma .                      \tag{5}
\]
In particular \(B\) can be evaluated using any local variation of
this ambient family with \(dt=1\), subtracting the first two terms.
The normalization of proper time is harmless since this conserved
form vanishes on the time direction.

On the regular section \(\overline{\mathcal F}=-du\) with
\(u=U_L-2t/3\). Thus with
\[
       Z=-u-aI,\qquad P_1=3\omega I>0,\qquad P_2=B-a_t I ,
\]
we have
\[
                      dZ=P_1\,d\theta+P_2\,dt .                 \tag{6}
\]
These formulas apply to variations tangent to the ambient stable
family and the regular axis conditions to first order, even at
a singular section.

Suppose first the full differential of \(\Phi\) is nonzero everywhere
on the compact component. It is a smooth closed surface. The map
to \((\theta,t,P_1,P_2)\) is an immersion. To see this take a vector
\(v\) in its kernel. Then \(dt=dI=d\theta=dB=0\) on \(v\),
hence \(dU_L(v)=0\) by (6). If nonzero, \(v\) is a multiple of the
regular \(h_L\) variation. On the ambient stable family
\(d\overline{\mathcal F}(v,\cdot)=0\) by (5).
At the cap,
\[
 \overline{\mathcal F}
  =-\cos\tau\, dU_L+\sin\tau\, d(2\sqrt3\,h_L+4\tau)
                -(1-\cos\tau-\sin\tau/\sqrt3-2/3)\,dt ,
\]
using the constant terms in the singular expansion for the two
axis values. Taking the exterior derivative gives
\(-2\sqrt3\,dh_L(v)\,d\tau\) upon insertion of \(v\) there.
Consequently \(d\tau\) would vanish on the entire tangent space
of the ambient stable family. This says the stable hypersurface
in the four cap variables is tangent to \(\tau=0\), contrary to
the nonzero differential on the regular plane.

For \(\lambda\ge0\) replace the map by
\[
 \left(\theta+\lambda Z,\ t,\
       \frac{P_1}{1+\lambda P_1},\ \frac{P_2}{1+\lambda P_1}\right).
\]
The canonical form still pulls back to \(dZ\) by (6).
A vector in the kernel must first kill \(Z\) and \(P_1,P_2,t\),
and thus belongs to the kernel of the original map. This proves
that each map is an exact Lagrangian immersion into \(\mathbb R^4\).
By the [closed exact Lagrangian obstruction](ADS_LAGRANGIAN.md#2-a-family-of-exact-immersions),
each has a double point. Reading the equalities gives (4). A pair
serving two different \(\lambda\)'s has identical \(U_L,\theta\).

## 2. The remaining constant at infinity

Assume first that we have the double point at \(\lambda=0\).
The two normalized tails have equal \(t,\rho,\theta\).
Let \(\epsilon=e^{-\gamma s/2}\). At fixed proper time one obtains
\[
 \begin{aligned}
  \Delta r&=c\epsilon^4+O(\epsilon^5),&
  \Delta U,\ \Delta p&=O(\epsilon^6),\\
  \Delta h,\ \Delta y&=O(\epsilon^5),&
  \Delta\log q&=-\frac{c}{4\gamma}\epsilon^4+O(\epsilon^5),
 \end{aligned}                                                   \tag{7}
\]
with \(c\ne0\). Here are details allowing finite differences as
well as infinitesimal ones. Use the energy coordinates
\(r,p,\Gamma\) of [the fast variation estimate](ADS_JACOBI.md#2-stable-and-fast-fields-at-infinity).
Writing \(\xi,\eta,\zeta\) for the three differences, the same
bounds hold as for variations, by integration of the derivative
of the vector field on the segment between the two states.
With \(N=|\xi|+|\eta|+|\zeta|\) these are
\[
 \begin{aligned}
 \xi_s+2\gamma\xi&=O(\epsilon|\xi|+|\eta|+|\zeta|),\\
 \eta_s-\gamma\eta&=O(\epsilon^2|\xi|+
                                 \epsilon(|\eta|+|\zeta|)),\\
 \zeta_s-M_+\zeta&=O(\epsilon N).
 \end{aligned}
\]
The limiting oscillator in the last row has zero difference by
the equal leading coefficients. Integration of the last two rows
from infinity therefore improves a bound \(N=O(\epsilon^k)\),
\(k\ge1\), to \(\eta,\zeta=O(\epsilon^{k+1})\). Forward integration
of the first then gives \(N=O(\epsilon^{\min(4,k+1)})\), allowing
an extra \(1+s\) at \(k=3\). Starting with \(k=1\) and taking
\(k=7/2\) after that possible loss gives \(N=O(\epsilon^4)\).
The last two rows now give \(\zeta=O(\epsilon^5),\eta=O(\epsilon^6)\).
The first gives the asserted expansion for \(\xi\).
If \(c=0\), integrate all three rows backwards to bound
\(\sup_{s\ge s_0}N/\epsilon^4\) by itself times \(O(\epsilon(s_0))\).
This forces equality on a tail, hence everywhere by uniqueness
and the scale and cap normalization. Analytic recovery of \(h,y\)
has \(r\)-derivatives \(O(\epsilon)\), as they are constant for
\(p=\Gamma=0\). Integration of \(U_s=p,\ (\log q)_s=r/2\)
now gives (7).

The difference in \(x\) has a limit \(b\), since
\(\Delta q=O(\epsilon^2)\). We claim
\[
                         \Delta B=-2b/3 .                       \tag{8}
\]
To evaluate (5), take variations with \(dt=1\) on the two ambient
stable families that keep the leading \(\rho,\theta\) fixed.
For this step one may freely vary the overall scale and the
location of the simple cap away from the base point. More
explicitly, on a late cut use \(t,r,\Gamma\) on the stable graph
with \(q,x\) free. At fixed \(r,t\), the derivative from the
two \(\Gamma\) variables to the leading oscillator is invertible
near the upper state by the invertible limiting linear transfer.
Choose \(q\) for the prescribed \(q_\infty\), and \(x\) arbitrarily
at the cut, equal to its actual value at the base point. These
variations may thus be used in (5). Indeed a pure change of scale
or translation of volume contributes zero to
\(\overline{\mathcal F}\) at \(dt=0\), and to
\(a\,dI+3\omega I\,d\theta\) as well. For the latter, on changing
scale by \(e^\sigma\) the time normalization gives
\(I\mapsto e^\sigma I,\ \theta\mapsto\theta-\omega\sigma/\gamma\).
Thus (5) gives the same coefficient \(B\) at each base point.

With these choices the variation of the bracket
\(2\,dp+6y\,dh-(r-p/2)dU\), meaning its evaluation on the chosen
\(t\) direction, differs between the shots by \(o(\epsilon^2)\).
For clarity, the coefficients of \(h-h_+,y\) at order \(\epsilon\)
agree. Those of \(p,U-U_+\) through order \(\epsilon^2\) agree
because \(p_s-\gamma p=-3y^2+O(\epsilon^3)\) and \(U_s=p\),
integrated from infinity. Those expansions are differentiable in
\(t\) with remainders \(O((1+s)\epsilon^2)\) for \(h,y\) and
\(O((1+s)\epsilon^3)\) for \(p,U\). To see the parameter bounds,
on a sufficiently late stable graph the system for
\(r-2\gamma,\Gamma\) has a linear part with propagator
\(O(e^{-\gamma s/2})\) and a quadratic remainder. The parameter
derivative has a bounded linear forcing coefficient times the
state and an integrable perturbation of the linear part. Variation
of constants gives \(O((1+s)\epsilon)\) for these derivatives.
The leading oscillator integral, with its quadratic remainder,
can then be differentiated from infinity with error
\(O((1+s)\epsilon^2)\). For \(p\), use \(p=O(\epsilon^2)\)
on the graph and differentiate the displayed backward integral,
giving the cubic remainder bound. In particular the common leading
terms, including their derivatives, cancel. The undifferentiated
factors \(r,p,y\) in the bracket already satisfy (7).
Since \(q\sim\epsilon^{-2}\) and \(\Delta q=O(\epsilon^2)\),
the difference of the first term of \(\overline{\mathcal F}\)
therefore tends to zero. By (7) the difference of \(\mathcal A\)
tends to \(2b/3\), proving (8). Equality of \(B\) gives (1).

If instead the full gradient vanishes, the two first-order tests
in [the Jacobi criterion](ADS_JACOBI.md) say the specified
\(h_L\) variation is tangent to the ambient stable family and
kills the slope offset. The offset at \(q_\infty=1\) is
\(-\gamma\theta/\omega\) up to an additive function of \(t\),
so \(d\theta=0\). Equation (5) at \(dt=dU_L=0\) gives \(dI=0\).
The [second moment](ADS_JACOBI.md#5-a-second-moment-for-the-full-gradient)
gives (1) in exactly this time normalization. Equation (7)
holds by the fast variation estimate, or by the same argument as
for finite differences. In this case \(c=0\) would imply the zero
state variation after the change of time origin, contradicting
the initial \(h_L\) variation by the cap inverse.

Now in both cases integrate \(\Delta x_s=\Delta q\) from infinity
using (1), with the expansion \(q=\epsilon^{-2}(1+O(\epsilon))\).
At fixed \(s\),
\[
 \Delta x=\frac{c}{4\gamma^2}\epsilon^2+O(\epsilon^3),\qquad
 \Delta Q=-\frac{c}{2\gamma}+O(\epsilon).
\]
To compare at fixed \(x\) subtract the displacement times \(Q_x\),
which is \(2\gamma\epsilon^{-2}(1+O(\epsilon))\) locally, with
\(Q_{xx}\) bounded. This gives \(C=-c/\gamma\ne0\) in (2).
The change in proper time is \(O(\epsilon^4)\). With
\(y=O(\epsilon),\ p=O(\epsilon^2)\), this preserves the indicated
bounds in (7) for \(h,U\), proving (2) for \(G,L,J,U\), since
\(x\sim\epsilon^{-2}/\gamma\). Finally \(\Delta Q_{xx}=6\Delta G\)
is integrable on a tail and \(\Delta Q\) is bounded. Thus
\(\Delta Q_x=O(x^{-3/2})\).

## 3. Moment conditions and high orders

Integrating \(\Delta Q_{xx}=6\Delta G\) directly gives the two
\(G\) moments of (3), using \(\Delta Q(0)=\Delta Q_x(0)=0\).
For the \(L,J\) moments use
\[
   (Q(\log G)_x)_x=2G-2+L,\qquad
   (Q(\log(GP))_x)_x=4G-2+J .
\]
Both flux differences vanish at zero and tend to zero at infinity.
Indeed they are differences of \(q(p/2+y)\) and \(q(p/2-y)\).
At matched \(s\) these differences are \(O(\epsilon^3)\) by (7),
and changing to matched \(x\) costs at most \(O(\epsilon^2)\)
by bounded flux derivatives. This proves the first row of (3).

The volume-to-angular maps satisfy \(\Delta v=O(x^{-3/2})\) by
that row and (2). Their derivatives tend to \(L_+>0\), so
\(\Delta x(v)=O(v^{-3/2})\). In particular
\(\Delta f,\Delta j,\Delta d=O(v^{-5/2})\) since the derivatives
of \(G,L,J\) are \(O(x^{-3/2})\). Integrating the densities to
a common angular cut and using the first row therefore gives the
second. In this coordinate set
\[
 Y=QL,\qquad N(v)=\int_0^v j,\qquad M(v)=\int_0^v f .
\]
Direct differentiation using the log equations gives
\[
             Y_v=1+M+N-2v,\qquad (Yj)_v=(1+v-2N)j .
\]
Thus \(\Delta Y_v=O(v^{-3/2})\), and
\(Yj=(1+v)N-N^2-\int_0^v N\). At common \(v\) the limits
of \(\Delta Y,\Delta(Yj)\) are \(L_+ C,J_+ C\) by (2).
Indeed the coordinate displacement of order \(O(v^{-3/2})\)
acts on functions with volume derivatives \(O(v)\).
Integrating \(Y_{vv}=f+j-2\) against \(v\), and taking the
difference in the displayed formula for \(Yj\), now gives
\(\int v\Delta(f+j)=-L_+ C,\ \int v\Delta j=J_+ C\).
This proves (3).

Finally consider a band as in [the high-order formula](ADS_BAND_TOPOLOGY.md).
If there is a bounded component of the complement strictly between
the faces, it meets the stable section since its boundary is there.
The connected component of that section through such a point stays
in the bounded component. Indeed in the interior strip the stable
section lies in the complement, and reaching or crossing a face
would connect that component to the unbounded one. Compactness
follows by closedness in the band. If there is instead a component
of the open recollapse domain missing both faces, its closure might
touch a face. To claim compactness strictly inside the open angular
range, one may enlarge the band slightly. In the enlarged open
strip this is still a component, since a path of recollapse points
leaving it would have to cross an original face through the original
component. Its closure is compact by the uniform angular bounds,
and its boundary is in the stable section. If the full differential
vanishes at any of these boundary points we have the first
alternative, whether or not the stable component itself is compact.
Otherwise the boundary is locally the stable zero surface,
by the implicit theorem and the unique adjacent negative side.
At the possible double-end pole this uses the transverse \(C^{1,1}\)
graph of the [sphere construction](ADS_SPHERE.md#4-the-missing-pole).
It is then both open and closed relative to the stable section.
Each of its components is a compact stable component. This proves
the asserted obstruction to either source of closed high orders.
