# Escape at the other end and the complementary components

Keep the normalized AdS equations and a unit inward left slope.
Take any simple left cap, allowing the singular cap parameters
of [the sphere theorem](ADS_SPHERE.md). By
[the trichotomy](ADS_REFLECTION.md#1-a-trichotomy-in-the-whole-cap-strip)
a cap lies on the unbounded side of the sphere exactly when
it strictly escapes, that is, at some interior point
\[
                      G>1,\qquad G_x>0,\qquad Q_x>0 .
\]
Use
\[
   L=P/G,\quad J=K/(GP^2),\quad F=\log G,\quad
   U=\log(G^2P),\quad h=-\tfrac12\log P,\quad t=\log K .
\]

**Theorem.** Every escaping shot is defined for all \(x>0\).
There are positive real analytic functions \(C,b\) of the
initial cap and \(K\) such that
\[
             G\sim Cx,\qquad Q\sim Cx^3,\qquad L\to b .
\]
For each \(K\) the unbounded side in the full three-dimensional
cap strip is analytically diffeomorphic to \(\mathbb R^3\) minus
a point, by the asymptotic coordinates \(X,Y,Z\) of section 2.
Here \(X=\log b\). The contact form \(dY-Z\,dX\) in those
coordinates pulls back at fixed \(K\) to \(C\alpha\), where
\(\alpha\) is the simple-cap form in
[the reflection theorem](ADS_REFLECTION.md).
On the open set of regular initial data one has the full identity
\[
       dY-Z\,dX=-C\,d(U_L-\tfrac23 t)+I\,dt,\qquad
       I=C\left(\int_0^\infty J\,dx-\tfrac23\right).            \tag{1}
\]

At stable boundary points except the affine double end, \(C\to0\)
and the coordinates converge to the missing point, where \(b=1\).
These limits hold also for \(K\) converging in the open range.

There is a consequence for [the high-order band formula](ADS_BAND_TOPOLOGY.md).
Let a bounded component of the complement in that formula be
given. If it contains any escaping shot, it contains a regular
left cap in the strict escape region with \(b\ne1\) and
\[
         dX=0\quad\Longleftrightarrow\quad
                b_{h_L}=C_{h_L}=I_{h_L}=0 .                    \tag{2}
\]
The differential is in all three initial variables \(U_L,h_L,t\),
and the indicated partial derivatives keep \(U_L,t\) fixed.
If the component contains only stable shots, it requires the
[full stable gradient failure](ADS_JACOBI.md#5-a-second-moment-for-the-full-gradient)
at every point. At fixed \(K\) the analogous assertions for
bounded components of the complement of \(\mathcal U_K\) use
just the planar differential, omitting \(I_{h_L}=0\).

There is also a scalar version of (2). Use the regular Jacobi
solution \(e(0)=1\) from [the stable test](ADS_JACOBI.md) on
the escaping background, and write \(w=h_x/U_x\). Then the
three conditions equivalent to (2) are
\[
 \boxed{\displaystyle
 e=O(x^{-2}),\qquad \int_0^\infty w_x e\,dx=0,\qquad
      -6\int_0^\infty(xw)_x e\,dx=C\lim_{x\to\infty}x^2e(x).}    \tag{3}
\]
For the fixed-\(K\) condition omit the third test.
The proof does not exclude these simultaneous conditions.
[Algebra checks](verify_ads_escape.py) verify the local identities.

## 1. Growth and monotone energy

From any point of strict escape the three inequalities persist
by the log equations. The ratio \(L\) has the energy
\[
 \begin{aligned}
   E&=\tfrac12 Q(\log L)_x^2+2L-2\log L+J/2,\\
   E_x&=-\tfrac12 Q_x(\log L)_x^2-\tfrac32 J F_x<0 .
 \end{aligned}                                                   \tag{4}
\]
Indeed \((Q(\log L)_x)_x=2+J-2L,\ J=K/(G^3L^2)\).
Thus \(L\) stays bounded above and away from zero. Also \(e^{U/4}\)
is concave, since \(U_{xx}=-U_x^2/4-3h_x^2\). Its upper tangent
bound and \(e^U=G^3L\) bound \(G\) on finite intervals. Since
\(Q\) is increasing and all the flux derivatives are bounded
there, continuation gives an infinite volume interval.

In fact \(G\to\infty\). If bounded, \(Q=O(x^2)\), whereas
\((QF_x)_x=2G-2+L\) has a positive lower bound on the tail,
contradicting boundedness of \(F\).
Put
\[
 R=Q_x,\qquad
 A=QF_x-R/3,\qquad D=Q(\log(GP))_x-2R/3 .
\]
In this note \(D\) is a flux. Then
\[
     R_x=6G-2,\qquad A_x=L-4/3,\qquad D_x=J-2/3 .               \tag{5}
\]
In particular \(A,D=O(x)\), and \(R/x\to\infty\). Hence
\(QF_x\ge R/4\) eventually, so \(G\gtrsim Q^{1/4}\).
Integration of \(Q_{xx}\gtrsim Q^{1/4}\) against \(Q_x\)
and then once more gives \(Q\gtrsim x^{8/3}\).
Both
\[
          (\log(G/Q^{1/3}))_x=A/Q,\qquad
          (\log L)_x=(D-2A)/Q
\]
are integrable on the tail, so \(G/Q^{1/3}\to c>0,\ L\to b>0\).
Now \(Q_{xx}\sim6c Q^{1/3}\) gives \(Q_x\sim3\sqrt c\,Q^{2/3}\)
by the same integration, and \(Q^{1/3}\sim\sqrt c\,x\).
This proves the asymptotics with \(C=c^{3/2}\).
In particular \(\int J\) converges on the tail.

## 2. Coordinates at infinity

Normalize instead by rescaling \(x\) by \(C\) and \(Q\) by
\(C^2\), so the left slope becomes \(C\) and \(G/x\to1\).
At first the origin of \(x\) need not be specified. Use
\[
       v=Q^{-1/3},\qquad
       g=vG,\qquad r=v^2 R,\qquad a=v A,\qquad d=v D .
\]
Here \(v\) decreases to zero and \(r\) is a rescaled flux,
distinct from the proper-time coordinate \(Q_x/\sqrt Q\).
The system, with subscripts \(v\) denoting differentiation, is
\[
 \begin{aligned}
  \tfrac23r^2+vra-v^2(a^2-ad+d^2)&=6g+v(L+J-4),
                  &J&=Kv^3/(g^3L^2),\\
    g_v&=-3ga/r,& L_v&=3L(2a-d)/r,\\
    v a_v &=a-3(L-4/3)/r,& v d_v&=d-3(J-2/3)/r,\\
      x_v&=-3/(r v^2).
 \end{aligned}                                                   \tag{6}
\]
The first row is the energy, solving analytically for \(r\)
near its limit 3. Conversely (6) recovers (5) there by
differentiating the energy, whose partial derivative in \(r\)
tends to 4. It therefore gives the original equations.
The remaining limits are
\[
        g\to1,\qquad L\to b,\qquad
          a\to a_0=b-4/3,\qquad d\to d_0=-2/3 .
\]

### Log terms and two free constants

For \(b>0\), two free real constants \(A_*,D_*\) give precisely
one germ at this end, up to translation of \(x\).
In detail,
\[
 \begin{aligned}
     g&=1+g_1v+O(v^2|\log v|),&
     L&=b+L_1v+O(v^2|\log v|),\\
     r&=3+r_1v+O(v^2|\log v|),\\
     a&=a_0+v(a_1\log v+A_*)+O(v^2|\log v|),&
     d&=d_0+v(d_1\log v+D_*)+O(v^2|\log v|),
 \end{aligned}                                                    \tag{7}
\]
where
\[
       g_1=-a_0,\quad L_1=2b(b-1),\quad r_1=2(1-b),
       \quad a_1=-L_1+a_0r_1/3,\quad d_1=d_0r_1/3 .
\]
To verify necessity, the second row of (6) first gives
\(g=1+O(v),\ L=b+O(v)\), hence \(r=3+O(v)\) by energy.
The last two state equations give
\(a-a_0,d-d_0=O(v|\log v|)\) by integrating after division
by the linear homogeneous solution \(v\). This yields the
first-order formulas for \(g,L,r\) with the stated errors.
Substitution back gives
\[
       ((a-a_0)/v)_v=a_1/v+O(|\log v|),\qquad
       ((d-d_0)/v)_v=d_1/v+O(|\log v|),
\]
so both finite parts in (7) exist.

For sufficiency prescribe \(a,d\) by the right sides of (7),
replacing their remainders by \(v u(v),v z(v)\) for a trial
pair continuous and small on \([0,v_0]\). Solve for \(g,L\)
by the ordinary equations from \(1,b\) at zero, recovering
\(r\) from energy. The update for \(u,z\) integrates from zero
\[
 \frac{a_0-3(L-4/3)/r-a_1v}{v^2},\qquad
 \frac{d_0-3(J-2/3)/r-d_1v}{v^2}.
\]
Both are \(O(1+|\log v|)\) by the same first-order expansions.
For two trial pairs the differences of \(g,L,r\) are at most
\(Cv^2\) times the sup distance by integration and the explicit
factor \(v\) on \(a,d\) in energy. Thus the update is a contraction
on a fixed small closed ball for sufficiently small \(v_0\).
The estimates hold on small complex neighborhoods of the
parameters, using real \(\log v\). This proves analytic parameter
dependence and the error bounds with parameter derivatives.
Integration of the last equation in (6) gives
\[
                   x=v^{-1}+\tfrac13 r_1\log v+x_*+
                                        O(v|\log v|).           \tag{8}
\]

These are genuine local coordinates for the state modulo time
and positive scale. To check this, temporarily allow a further
rescaling \(x\mapsto\sigma x,\ Q\mapsto\sigma^2 Q\). On a fixed
small \(v\)-cut the previous parameter of the expansions is now
\(\sigma^{2/3}v\). The values \(g,L,a,d\) at that parameter are
multiplied respectively by \(\sigma^{-2/3},1,\sigma^{1/3},
\sigma^{1/3}\). The upper \(g,L\) block of the Jacobian with
respect to \(\sigma,b\) tends to the diagonal with entries
\(-2\sigma^{-5/3}/3,1\). Its remaining two columns are \(O(v^2)\)
by the construction. The lower \(a,d\) block in the \(A_*,D_*\)
columns is \(\sigma v\) times a matrix tending to the identity,
with its other columns bounded. This proves invertibility for
small positive \(v\). The estimates for the derivative of the
argument of the expansions follow directly from (6).
Since changing scale preserves the trajectory modulo scale, this
also gives analytic coordinates on that quotient.

### Global coverage

Every germ constructed above strictly escapes and has \(U_x>0\)
on the tail, by \(QU_x=R+A+D\). Following it backwards, \(U_x\)
remains positive by concavity. The lower volume endpoint is finite
by the upper tangent bound for \(e^{U/4}\). By the
[finite inward-end argument](ADS_REFLECTION.md#1-a-trichotomy-in-the-whole-cap-strip)
it is a simple cap, except possibly a double endpoint, which
forces the entire trajectory to be affine. In this application
one uses just the local argument for positive \(U_x\) out of the
finite end, which also allows a double zero without a prescribed
cap on the opposite side. In the normalization \(G/x\to1\),
the only such affine solution, up to translation, is
\[
          G=m+x,\qquad Q=x^2(3m-1+x),\qquad
          P=G+(1-2m)m^2/G,\qquad x>0,                          \tag{9}
\]
where \(m\) is the upper homogeneous root. Its limiting \(b\)
is one. This proves that just one triple \(b,A_*,D_*\) is
missing among the escaping simple caps. In the other direction
section 1 and uniqueness of the germ give injectivity.
Finite transport and the local cap and infinity inverses show
that the bijection is an analytic diffeomorphism, also locally
with \(K\) varied. This proves in particular the asserted
analyticity of \(C,b\) in the initial unit normalization.

### The variation form

Put
\[
     X=\log b,\qquad
     Y=A_*/2+2D_*+2b^2/3-5b/3,\qquad Z=A_*-2D_* .
\]
This is an analytic change to coordinates ranging over all of
\(\mathbb R^3\) before removal of (9). Use the variation form
\(\mathcal F\) of [the two-cap calculation](ADS_LAGRANGIAN.md#1-a-variation-on-both-sides-of-the-regular-surface),
whose derivative in \(x\) is \(J\,dt\). At a fixed \(v\)-cut
the variation of \(Q\) is zero. The fixed-\(Q\) expression is
\[
       \mathcal F=2\,d(R+A+D)-(R-3D)d\log g-(A-2D)d\log L,
                                                                  \tag{10}
\]
where \(d\) in a differential denotes exterior differentiation.
It follows by substituting \(QU_x=R+A+D\) and
\(Qh_x=-R/6+(A-D)/2\) in that form.

At infinity (10) tends to \(dY-Z\,dX\). To give the calculation,
write the next terms of \(g,r\) as
\(v^2(g_2\log v+g_*)\), \(v^2(r_2\log v+r_*)\), respectively.
Substitution in (6) gives
\[
 \begin{aligned}
 g_2&=-a_1/2,&
 2g_*&=-A_*+a_0^2+a_0r_1/3-g_2,\\
 r_2&=-3a_1/2,&
 4r_*&=6g_*+L_1-3A_*-r_1 a_0-2r_1^2/3+a_0^2-a_0d_0+d_0^2 .
 \end{aligned}
\]
The remainders are \(o(v^2)\) with first parameter derivatives
by integration of (6) with (7). The terms in \(1/v,\log v\)
in (10) cancel. The finite part is
\[
     \tfrac12 dA_*+2dD_*+
               \left(\frac{-A_*+2D_*}{b}+\frac{4b-5}{3}\right)db .
\]
At the simple cap in the same normalization the form is
\(C\alpha\) by the [cap flux](ADS_SPHERE.md#the-flux-at-a-singular-cap).
These endpoint evaluations allow variations of \(K\), since
all expansions do and both the flux and its limit at a simple
cap are unchanged by including this parameter. In particular
\(\alpha=-dU_L\) on the regular left data.
Using the integral of \(J\) and restoring the original unit-slope
normalization gives (1). A useful second expression for \(I\)
follows in the \(G/x\to1\) normalization with \(x=0\) at the
left cap. The primitive \(D+2x/3\) of \(J\) starts at \(-2C/3\)
on a regular shot, so
\[
                        I=D_*+2x_*/3                            \tag{11}
\]
by (7)–(8).

## 3. Boundary limit and critical points

At a stable shot other than the affine double end, use a
sufficiently late incoming cut near \(E_+\). The signed graph
test \(\Phi=p_i-P_s(r_i,\Gamma_i)\) is positive on the escape side
by [the orientation argument](ADS_SPHERE.md#5-which-side-and-how-to-cut-off-d).
Here \(p_i=U_s\) and \(r_i=Q_x/\sqrt Q\) in the proper-time
notation of that passage. The outgoing reference trajectory
is (9) instead of the affine wing to a simple cap. Take the
terminal section \(p=p_0>0\) sufficiently small on it. This is
transverse since \(p_s/p\to\gamma=\sqrt{3m-1}\) towards the
double end.

The [mixed boundary problem](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n)
and its scalar difference formula apply with terminal \(p_0\)
in place of \(-p_0\), giving, at passage time \(T\),
\[
       \Phi=e^{-\gamma T} c_1,\qquad
            q_{\rm terminal}=q_i e^{\gamma T} c_2 ,
\]
where both factors \(c_i\) have strictly positive limits.
Indeed the contraction uses only the absolute size of the
terminal \(p\). The limit at the terminal cut has zero mode
by the exponential bound, and the affine formula from the
double end uniquely selects (9) by the new sign. The scalar
difference at the cut tends to \(p_0\), and integrating its
linear equation and the log scale gives the two estimates.
A large time is obtained by bracketing \(e^{-\gamma T}\)
between fixed multiples of \(\Phi\). This is the actual passage
by uniqueness. All assertions are uniform near a limiting
interior \(K\) by the same passage estimates.

Thus at that section the state up to scale tends to (9), while
\(q_{\rm terminal}\to\infty\) in the unit initial normalization.
The state of (9) at the section is strictly escaping in forward
time and has a local analytic chart of the infinity data by
section 2, including the scale. Therefore \(X,Y,Z\) tend to the
coordinates of (9). Restoring \(G/x\to1\) keeps the terminal
\(q\) finite and positive, so the required scale \(C\) tends
to zero. In fact \(C/\Phi\) has a positive finite limit.

Now consider a bounded component of the complement of the
interior of the three-dimensional domain on a compact band, as
in [the band formula](ADS_BAND_TOPOLOGY.md#4-interpreting-the-two-obstructions).
It is compact and misses both end planes. It also misses the
whole regular affine locus. At fixed \(K\) the affine curve
\(0<g=G(0)<1\) meets the open recollapse domain precisely
in the open segment between the two sphere points by
[the planar theorem](ADS_SPHERE.md#6-planar-topology-including-nongeneric-sections).
Each remaining arm continues through the complement to infinity
in log coordinates. The region \(g\ge1\) also belongs to the
unbounded component by the strict escape test, using the initial
derivative of \(G\).

If the component contains a strictly escaping shot, take the
connected open escape component through it. Its closure is in the
given compact component. Its boundary consists of stable points
by the trichotomy, since recollapse and strict escape are open.
All of these boundary points admit the preceding limits. Thus
\(C\) and \(X\) extend to this closure by zero on its boundary.
In particular \(X\) is not identically zero on the open component.
Otherwise (1) and its exterior derivative give
\(C_{h_L}=0\) throughout it, impossible on any bounded open
interval in \(h_L\) with \(t,U_L\) fixed because \(C>0\)
inside and tends to zero at its ends. Hence \(|X|\) attains
a positive maximum in the interior. The same reasoning in a
fixed plane applies to a bounded complementary component there.

Write \(u=U_L-2t/3\), and continue to vary \(h_L\) at fixed
\(u,t\). By the exterior derivative of (1),
\[
                 dZ\wedge dX=dC\wedge du-dI\wedge dt .
\]
At \(X_{h_L}=0\) we have \(Y_{h_L}=0,\ Z_{h_L}\ne0\) by
(1) and the diffeomorphism of section 2. Evaluation on this
variation and the variations in \(u,t\) proves (2), or its
two-dimensional version.

If the bounded component contains no escaping point then all
its shots are stable. At any point with nonzero differential
of the stable test in the variables under consideration, a
short segment would join the shot to an escaping point in
that same component. Hence the differential vanishes throughout,
and the appropriate [stable Jacobi test](ADS_JACOBI.md) follows.
The two excluded affine points cannot intervene.

## 4. Jacobi tests at the escaping end

Use unit initial slope and \(x=0\) at the axis. Here \(U_x>0\)
everywhere and at zero, since it decreases strictly and has
positive values on the tail. Put
\[
 \begin{aligned}
    V&=6-8G+2\left(Q(\log((e^U)_x))_x\right)_x,\qquad
    w=h_x/U_x,\\
    \delta&=\partial_{h_L}\quad\text{at fixed }U_L,t,\qquad
    T=\delta U/U_x,\qquad e=\delta h-h_x T .
 \end{aligned}
\]
As in [the fixed-\(U\) reduction](ADS_JACOBI.md#1-reduction-at-fixed-u),
\[
     (Qe_x)_x+V e=0,\qquad e(0)=1,\qquad
     (T_x+6we)_x=6w_x e,\quad T(0)=T_x(0)+6w(0)e(0)=0.        \tag{12}
\]
These identities use only regular initial variation and \(U_x>0\).

For the end expansions, temporarily use the \(G/x\to1\)
normalization of section 2, denoting the volume variable there
by \(\widehat x=Cx\) and the associated \(T\) by \(\widehat T\).
The quantities \(w,e\) are invariant at corresponding points
because \(e\) measures variation at fixed \(U\), and
\[
                        T=\widehat T/C+x\,\delta\log C .        \tag{13}
\]
By \(U=3F+\log L,\ h=-U/6-(\log L)/3\),
\[
 e=-\tfrac13\delta\log L\big|_{U},\qquad
 w=-\tfrac16+O(x^{-1}),\quad w_x=O(x^{-2}).
\]
At fixed \(v\), \(U=3\log(g/v)+\log L\), so
\(U_v=-3/v+O(1)\) and \(\delta U|_v=O(1)\).
Consequently \(e\to-\tfrac13\delta X\).
If \(\delta X=0\), the variations from (7) satisfy
\[
 \begin{aligned}
 \delta\log g\big|_v&=-\tfrac12\delta A_*\,v^2+o(v^2),\\
 \delta\log L\big|_v&=\tfrac12(2\delta A_*-\delta D_*)v^2+o(v^2).
 \end{aligned}
\]
The second follows by integrating the \(L\) equation in (6).
In this case the change from fixed \(v\) to fixed \(U\) costs
only \(O(v^3)\) in \(\delta\log L\). Also
\(\delta Y=0\) by (1), so \(\delta A_*=-4\delta D_*\). Thus
\[
       e=O(x^{-2})\quad\Longleftrightarrow\quad X_{h_L}=0,
       \qquad
           \lim\widehat x^2 e=\tfrac32\delta D_*
                       \quad\text{when these hold}.             \tag{14}
\]
The limit in (14) is nonzero since \(\delta Z\ne0\).

Assume henceforth these equivalent conditions. At fixed \(U\)
the variation of \(\widehat x\) tends to \(\delta x_*\) by
(8), since \(\delta r_1=0\) and \(\delta v|_U=O(v^3)\).
Thus \(\widehat T\to-\delta x_*\).
Equations (12) and (14) give a limit of \(T_x\), necessarily
\(\delta\log C\) by (13). Integrating (12) proves
\[
                     6\int_0^\infty w_x e\,dx=\delta\log C .
\]
If this vanishes, \(T_x=-6we-6\int_x^\infty w_x e\), and
integration gives
\[
             -6\int_0^\infty (xw)_x e\,dx
                     = T(\infty)=-\delta x_*/C .
\]
Both moments converge absolutely by the displayed decay estimates.
Finally (11) gives \(\delta I=0\) exactly when
\(-\delta x_*=\tfrac32\delta D_*=\lim\widehat x^2 e\).
With (13) this proves the last equality in (3) and completes
the equivalence.
