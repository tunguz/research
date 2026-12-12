# A rank obstruction to compact AdS components of any order

Work in the ordered-axis convention \(\Lambda=-1,\ c=1\), with
unit inward slope on the left. Let \(n\) be the number of interior
zeros of \(W=G'''/G\) on a non-affine regular profile. Use
\(t=\log K,\ U=\log(G^2P),\ h=-\log P/2\). On the open
recollapse domain of [the reflection theorem](ADS_REFLECTION.md)
the left axis is regular, and the right cap may be singular.
Write \(\tau,\kappa,\ell\) for the right angle, positive right
slope and total volume length. Thus \(\tau=0\) is precisely the
regular matching condition. Subscript \(h\) on an endpoint map
means variation in the **left** parameter \(h_L\) at fixed
\(t,U_L\), keeping the initial slope one.

**Theorem.** Suppose a connected component of the non-affine
regular profiles of order \(n\) is compact in the open range
\(0<K<32/729\), away from the affine locus. Then a shot with the
same sign of \(W(0)\) and \(K\) between the minimum and maximum
on the component satisfies
\[
                   \tau_h=\kappa_h=\ell_h=0 .                 \tag{1}
\]
One of the following holds.

1. There is such a **regular** shot on the component itself.
2. The component is a smooth embedded closed surface, bounding
   a region with a connected open set of **singular** shots of
   one fixed order, either \(n\) or \(n+1\), adjacent to the
   component. There is a shot satisfying (1) in this open set.
   In fact a two-parameter family of derivative tests on that set
   is surjective, as specified in (4) below.

Here order on a singular shot still counts only interior zeros
of \(W\). The first alternative applies whenever the gradient
of the regular matching condition vanishes anywhere on the
component. In either alternative, (1) forces **at least six
combined sign changes** of two specified variations on the same
interval, by section 3.

There is a version for a compact component at just **one fixed
\(K\)**. Then replace (1) by \(\tau_h=\kappa_h=0\), and in the
second alternative use a closed curve enclosing a planar region.
The six-sign-change assertion requires all three equalities of
(1) and is not claimed from this weaker test. In particular the
planar obstruction applies to each additional high-order circle
of [the stabilized count](TAIL_STABILIZATION.md).

These are necessary conditions. They neither assert that all
the derivative tests are impossible nor count the components.
The argument uses singular trajectories inside a region bounded
by an assumed component. No additional smooth-horizon conditions
are imposed on those trajectories.
[Symbolic checks](verify_ads_isolas.py) accompany the proof.

## 1. The rank equations

Use \(U_R,h_R\) for the constant terms at the right cap in its
unit inward normalization. Put
\[
   p=\tan\tau,\qquad H=2\sqrt3\,h_R+4\tau,\qquad
   B=1-\cos\tau-\sin\tau/\sqrt3-2/3 ,
\]
\[
     A=\frac1{\kappa\cos\tau},\qquad
     Z=A\left[\tfrac23(\ell+1)-\kappa B\right].
\]
Here \(p\) is a cap coordinate. In this note it does not denote
a derivative of \(U\). The
[two-cap variation](ADS_LAGRANGIAN.md#1-a-variation-on-both-sides-of-the-regular-surface)
on the whole three-dimensional regular shooting domain is
\[
               dU_R=p\,dH-A\,dU_L+Z\,dt .                     \tag{2}
\]
The map to \((t,U_R,H,p)\) is an immersion, since reflection
is a diffeomorphism of all simple caps, also with \(K\) retained.
In particular if \(p_h=0\) then \(H_h\ne0\) by (2).
Taking the exterior derivative of (2) gives, at \(p_h=0\),
\[
           A_h=-p_{U_L}H_h,\qquad Z_h=p_t H_h .               \tag{3}
\]
Thus (1) is equivalent to \(dp=0\), including at a singular cap.
Indeed for \(p_h=0\), the two remaining equalities are
equivalent to \(A_h=Z_h=0\). In the plane \(t=\mathrm{const}\)
one likewise has \(\tau_h=\kappa_h=0\) exactly when the
two-variable differential vanishes. This proves the first
alternative when the corresponding gradient fails.

Suppose that gradient never vanishes on the component. Then in
the open shooting coordinates it is a compact connected smooth
embedded hypersurface without boundary. Indeed near a non-affine
regular shot, all nearby regular shots have the same order by
smooth endpoint continuation, nonzero endpoint values of \(W\)
and simplicity of its interior zeros. The matching coordinates
identify the local profile topology with the initial values by
the [cap inverse](ADS_SPHERE.md#existence-uniqueness-and-local-coordinates).
The bounded complementary region exists by separation of
Euclidean space by a compact connected embedded hypersurface.
We do not require that this region lie entirely in the
recollapse domain.

## 2. A bounded nodal chamber

Denote the bounded region by \(\mathcal D\). Its closure lies
within the same closed \(t\)-range as the component, and in
\(g=e^{U_L/2+h_L}<1\), since these are bounds by affine functions
of the shooting coordinates. The affine curve in each regular
shooting plane \(t=\mathrm{const}\) is
\[
        P_L=\frac{g+\sqrt{g^2+K/[g(1-g)]}}{2},\qquad 0<g<1.
\]
This is the zero set of the initial \(W\) in the indicated
strip by [the jet formula](COMPACTNESS.md#4-fixed-k-slices).
The curve is connected, unbounded in the log coordinates, and
disjoint from the component, so misses all of \(\overline{\mathcal D}\).
Thus \(W(0)\) has fixed nonzero sign there. In particular no
affine double-end point \(D\) of the stable sphere lies in this
closure.

Inside \(\mathcal D\) there is a connected collar of the component
consisting of shots with \(p\ne0\), because \(p\) cuts out the
component transversely. Let \(\mathcal V\) be the connected
component containing the collar in the open set of recollapsing
shots in \(\mathcal D\) with \(p\ne0\).
At every point of \(\partial\mathcal V\) one has \(p\to0\)
from \(\mathcal V\). In the open recollapse domain this follows
by continuity and the definition of the component. Outside it
the strict escape test is open, so any boundary limit must lie
on the stable sphere by
[the trichotomy](ADS_REFLECTION.md#1-a-trichotomy-in-the-whole-cap-strip).
The double-end point has already been excluded. At all other
sphere points the opposite cap tends to that double-end cap
by [the boundary passage](ADS_REFLECTION.md#3-the-fixed-interval-and-the-boundary-limit),
whose angle is zero. The same argument applies for varying \(K\)
converging in the compact interior range, since the limiting cut
is a fixed finite segment followed by the stable passage with
estimates uniform near the limiting \(K\).

In particular \(|p|\) attains a positive maximum in \(\mathcal V\).
This proves (1) there by section 1. More generally for **any**
real \(c_1,c_2\) maximize
\(|p|\exp(c_1U_L+c_2t)\). At that point \(p_h=0\),
\(p_{U_L}=-c_1p,\ p_t=-c_2p\). By (2), \(U_{R,h}=p H_h\ne0\).
Thus (3) gives the simultaneous equalities
\[
     \boxed{\displaystyle
       p_h=0,\qquad
       \frac{A_h}{U_{R,h}}=c_1,\qquad
       -\frac{Z_h}{U_{R,h}}=c_2 .}                              \tag{4}
\]
For the planar assertion omit the \(t\) derivative and use
\(c_1\) alone. The same open set \(\mathcal V\) works for all
choices of weights.

### Nodal count in \(\mathcal V\)

At a singular cap with inward distance \(\xi=(\ell-x)/\kappa\),
the exponents of \(G,P\) respectively are
\[
     a=1-\cos\tau+\sin\tau/\sqrt3,\qquad
     b=-2\sin\tau/\sqrt3,\qquad 0<|\tau|<\pi/6 .
\]
Thus \(W\sim-a(a-1)(a-2)(\ell-x)^{-3}\) has fixed sign near
the cap, locally uniformly on singular shots. This follows by
differentiating the asymptotics in
[the cap construction](ADS_SPHERE.md#2-singular-cap-coordinates),
or by using the equations for \(Q,F=\log G,\log P\).
In detail, the remainders after subtracting the log and constant
terms have order \(O(\xi^\eta)\) through three derivatives in
\(\xi\partial_\xi\), since that operator preserves the remainder
order in the equations for the fluxes and \(Q/\xi\).
The leading coefficient is nonzero throughout the singular
range. Consequently the number of zeros is locally constant
there by simplicity in the interior and regularity on the left.

For approach to a regular cap, use the scalar equation
\[
 Y''+\left(\frac{16G-2}{Q}-2(Q'/Q)^2\right)Y=0,\qquad
                    Y=Q^2 W ,
\]
from [the mode computation](ADS_PENCIL.md#4-a-test-on-infinitesimal-profile-variations).
The coefficient is strictly negative in a common short terminal
interval by the cap estimates \(G=O(\xi^{-1+\eta})\),
\(Q\asymp\xi,\ |Q'|\asymp1\). There can be at most one zero
there, by integrating between any two alleged zeros against \(Y\).
All \(n\) interior simple zeros persist away from this interval,
and there are no others outside it by compact convergence and
the regular left germ. Thus the collar has order \(n\) or
\(n+1\), and so does all of \(\mathcal V\) with one fixed choice.

## 3. A six-sign-change condition

Consider a shot satisfying (1), either regular or singular. Set
\(L=P/G,\ J=K/(GP^2)\) and use the increasing coordinate
\[
           v(x)=\int_0^x L,\qquad v_*=\int_0^\ell L .
\]
On its open range define
\[
           f(v)=6G/L,\qquad g(v)=J/L .
\]
In the following variations \(\delta=\partial_{h_L}\) hold
\(v\) fixed. Then \(\delta f,\delta g\) each start positive.
Their signs at the other end are the same, namely
\(\operatorname{sgn}h_{R,h}\), and nonzero near that end.
If the common sign is negative they each have at least three
sign changes. If positive they each have at least two, and
one has at least four.

### Moment equations

Use the monic polynomials \(u,u_1,u_2\) of
[the cubic pencil](ADS_PENCIL.md#2-the-cubic-pencil-and-its-roots).
They satisfy
\[
       u_v=f u_1,\qquad (u_1)_v=u_2,\qquad (u_2)_v=g .
\]
Their coefficients at the two endpoints all have zero first
variation. On the left the initial slope is fixed. On the
right the endpoint values depend only on \(\ell,\kappa,\tau\),
since \(G,P\) enter those coefficients through the fluxes
\(Q(\log G)_x,\ Q(\log(GP))_x\), with limits
\(-\kappa a,-\kappa(a+b)\), and through \(QL,QJ\) which tend
to zero by the strict cap gaps. This follows also from the
explicit three polynomial formulas in
[the angular calculation](ADS_ANGULAR.md#1-the-six-fixed-integrals).
Thus (1) fixes the endpoint coefficients to first order.

Integrate the three equations successively and compare
coefficients as for [the six integrals](ADS_ANGULAR.md#1-the-six-fixed-integrals).
It follows that \(v_*\) is stationary and
\[
 \int \delta f=\int v\,\delta f=\int \delta g=\int v\,\delta g=0 ,
                                                                    \tag{5}
\]
\[
 \int C_g\,\delta f+\int C_f\,\delta g=0,\qquad
 C_g(v)=\int_0^v(v-u)g(u)\,du,\quad
 C_f(v)=\int_v^{v_*}(u-v)f(u)\,du .                             \tag{6}
\]
All single integrals are in \(v\) over \((0,v_*)\).

For justification at a singular end, one can first normalize
\(v\) by dividing by \(v_*\) on the varying family. The integrated
equations give stationarity of \(v_*\) by the linear coefficient
of \(u_1\), so first variations agree with those at fixed \(v\).
The densities have exponents strictly greater than \(-1\) in
\(v_*-v\), because
\[
 v_*-v\asymp \xi^{1+b-a},\qquad
 f\asymp \xi^{2a-b},\qquad g\asymp \xi^{-3b},
\]
and \(1+b-a,\,1+a,\,1-a-2b\) are positive. These estimates
come from expansions with analytic positive leading coefficients
and positive-power remainders locally uniform with parameter
derivatives after removing the powers. Taking one parameter
derivative in the normalized variable loses at most a logarithm,
by implicit differentiation of the integrated expansion for
\(v_*-v\). This gives integrable domination for (5)–(6), also
when differentiating through a regular cap.

### End signs and the two convex weights

At the left \(\delta\log G=1,\ \delta\log P=-2\), hence
\(\delta\log f=4,\ \delta\log g=6\). At the right write
\(C=\cos\tau,\ S=\sin\tau,\ e=h_{R,h}\). By (1)–(2),
\[
    e\ne0,\qquad \delta U_R=2\sqrt3(S/C)e,\qquad
    \delta(\tfrac12 U_R+h_R)=(1+\sqrt3 S/C)e.
\]
At fixed \(v\), \(\delta\log\xi\) tends to
\((3+\sqrt3 S/C)e/(1+b-a)\). Indeed the leading coefficient
of \(v_*-v\) is
\(\kappa\exp(-U_R/2-3h_R)/(1+b-a)\), whose other parameters
are stationary by (1). Therefore
\[
 \begin{aligned}
    \delta\log f&\ \longrightarrow\
       \frac{2(3C+\sqrt3 S-1)}{C(C-\sqrt3 S)}\,e,\\
    \delta\log g&\ \longrightarrow\
       \frac{6}{C(C-\sqrt3 S)}\,e .
 \end{aligned}                                                    \tag{7}
\]
Both multipliers are positive throughout \(|\tau|<\pi/6\).

Each variation has at least two sign changes by its first two
zero moments (5), since otherwise an affine function could be
used to make the product one-signed with positive integral.
The number is finite by the endpoint signs and analyticity in
the interior. Thus for \(e<0\) each has at least three.
For \(e>0\) the counts are even. If both counts were two, then
\(\int C_g\,\delta f>0\) by subtracting from \(C_g\) the line
joining its values at the two sign changes. Indeed \(C_g\)
is strictly convex, and the difference from that line is
positive outside the two changes and negative between them.
Similarly \(\int C_f\,\delta g>0\), because \(C_f\) is strictly
convex as well. This contradicts (6) and proves the assertion.
