# A spacelike end with an explicit large-radius contraction

[Checker](spacelike_end.py) · [Record](spacelike_end.json) ·
[Tests](../../../tests/test_reduced_spacelike_end.py) ·
[Full spacelike argument](spacelike_proof.md)

The exterior construction below uses only the prescribed outgoing cone
and its short regular past near one incoming ray. The [earlier
construction](../../../plan/centre_cone/bondi_stage4_spacelike_family.md)
left the radius needed for contraction implicit. Here the choice
\(V=1024\) works under the [uniform initial bounds](window_taper.md).
We also compute the spacelike curvature directly from the spacetime
connection and control the difference between the ADM mass and the
initial Bondi mass.

## 1. Data in the collar

Use initial radius units \(R_0=1\), \(F=r\psi\), with scalar
normalization \(\mathrm{Ric}=4\,d\psi\otimes d\psi\). Use \(v\) for the
incoming label equal to the initial radius. Suppose a smooth compact
parameter family satisfies \(F(0,v)=C_p\) for \(v\ge e^5\) and
\[
 D\ge1,\qquad |C_p|\le D,\qquad 0\le m(0,v)\le M_B(0)\le D .
\]
All choices below are common to the parameter interval. Take
\(V\ge1024D\) *before* constructing the finite collar. Use the time
label \(s=\sigma=r(u,V)-V\) from that collar, where \(2u\) is central
proper time. The label \(s\) increases into the past.

Prescribe \(r(s,V)=V+s\) for \(s\ge0\). Write \(f_p(s)=F(s,V)\)
for the original trace on its common short interval. Use a fixed
smooth cutoff \(\chi\) with \(0\le\chi\le1\), equal to one on
\([0,1/2]\), zero on \([1,\infty)\). With \(L\) a uniform bound for
\(|f_p'|\) on the short interval, choose \(\eta>0\) there with
\(\eta(1+L)^2<1\). The extension
\[
 F_b(s)=C_p+\int_0^s\chi(t/\eta)f_p'(t)\,dt
\]
uses only this short trace. Thus \(\|F_b'\|_1,\|F_b'\|_2^2\le1\),
\(\|F_b\|_\infty\le2D\), and all derivatives agree on
\([0,\eta/2]\). The continuation off the original cone is free data.
Nothing is changed on the cone itself.

Put \(a=r_s,\ \lambda=r_v,\ d=1-2m/r,\ Y=F_v\), and
\[
 Z=F_s-aF/r,\qquad \vartheta=Y-\lambda F/r,\qquad
 H=\frac{2a\lambda m}{r^2d}.
\]
The metric is \(+\Omega^2 ds\,dv+r^2d\omega^2\), with
\(\Omega^2=4a\lambda/d\). Our equations are
\[
 r_{sv}=H,\quad F_{sv}=HF/r,\qquad
 m_v=d\vartheta^2/\lambda,\qquad m_s=d Z^2/a.                 \tag{1}
\]
At \(v=V\) the last equation is the linear ODE
\[
 m_b'=(1-2m_b/(V+s))(F_b'-F_b/(V+s))^2,\quad m_b(0)=m(0,V).
\]
Nonnegativity follows from the integrating factor. While \(d>0\),
\[
 m_b/D\le 1+2/D+8D/V\le385/128 .
\]
This keeps \(d>.99\), closing continuation. The coefficient square
and all its parameter derivatives are integrable, with
\(O((V+s)^{-2})\) tails. The integrating factor therefore gives
smooth dependence in the sup norm on the infinite trace. Bounds on
the higher derivatives can depend on \(V,\eta\).

## 2. Fixed point on the entire quadrant

On \(s\ge0,\ v\ge V\) take the maximum norm on bounded continuous
\((a,\lambda,F/D,m/D)\), in the radius-\(1/4\) ball about
\((1,1,F_b/D,m_b/D)\). For a trial quadruple define
\[
 r=v+\int_0^s a(t,v)\,dt,\qquad
 Y=\int_0^s(HF/r)(t,v)\,dt.
\]
The map uses the old fields to determine each new component by
\[
 \begin{aligned}
 a^+&=1+\int_V^v H(s,x)\,dx,&
 \lambda^+&=1+\int_0^s H(t,v)\,dt,\\
 F^+&=F_b+\int_V^v Y(s,x)\,dx,&
 m^+&=m_b+\int_V^v (d/\lambda)\vartheta^2(s,x)\,dx .
 \end{aligned}                                                   \tag{2}
\]
Here are explicit estimates for the operator, using rational arithmetic
only. Let \(S=v+s,\ R=r/S,\ q=1/1024\). A pair \([A,L]\) bounds an
absolute value and its Lipschitz constant on the trial ball. Add pairs
componentwise, use \([A,L][B,K]=[AB,AK+BL]\), and for a positive
lower bound \(\delta\) use the reciprocal pair
\([1/\delta,L/\delta^2]\). All following expressions on pairs are
majorants. The trial \(a,\lambda,R\) have the same pair \(P=[5/4,1]\)
and lower bound \(3/4\), since \(|\Delta r|\le s\|\Delta a\|_\infty\).
Write \(R_i=P^{-1}\), \(f=[9/4,1]\), and \(m_*=[385/128+1/4,1]\)
for the reciprocal and the two remaining trial prices. Use
\[
 \Delta=2q m_* R_i,\quad D_0=[1,0]+\Delta,\qquad
 d\ge1-\Delta_1=1-139/16384>.99 ,
\]
where \(\Delta_1\) denotes the first entry. In particular the
Lipschitz cost of \(d\) comes from \(R\) as well as \(m/D\).
In the inequalities below \(D_0^{-1}\) uses this lower bound.

| Quantity | Pair |
|---|---|
| \(S^2 H/D\) | \(h=2P^2m_*R_i^2D_0^{-1}\) |
| \(v^2 Y/D^2\) | \(j=h f R_i/2\) |
| \(v\vartheta/D\) | \(n=q j+P f R_i\) |
| \(v^2 d\vartheta^2/(\lambda D^2)\) | \(b=D_0 R_i n^2\) |

The factor \(1/2\) follows from
\(\int_0^\infty(v+t)^{-3}\,dt=1/(2v^2)\).
Each integral of \(S^{-2}\) in (2) is at most \(1/V\). The same
holds for the integral of \(v^{-2}\) from \(V\) to infinity.
After scaling by \(D\) in the last two components, displacement and
Lipschitz estimates are thus given by \(q(h,h,j,b)\). The maxima
from the [rational computation](spacelike_end.json) are
\[
 \mathrm{displacement}\le695/25992<.027,\qquad
 \mathrm{Lip}\le189125/1111158<.171 .
\]
This proves global existence and uniqueness in the ball by contraction.
All maps are smooth on a neighborhood of the fixed point in this
space. Indeed the normalized radius \(R\) is affine with bounded
linear part, products and reciprocals act on uniformly bounded functions
with positive denominator margins, and the remaining weighted integrations
are bounded linear maps by the same integrals. Subtracting (2) from
the identity gives an invertible derivative by the geometric series.
This proves smooth dependence on \(p\) in the sup norm.

## 3. Equations, uniqueness and matching

At the fixed point, put \(U=(a,F,m),\ W=(r,\lambda,Y)\). Then
\[
 U_v=(H,Y,d\vartheta^2/\lambda),\qquad W_s=(a,H,HF/r),
\]
with traces \(U(s,V)=(1,F_b,m_b),\ W(0,v)=(v,1,0)\).
Integrating \(a_v=\lambda_s\) also gives \(r_v=\lambda\).
On any compact rectangle two regular solutions of this first-order
system with the same traces agree. To see this, the rational right
sides have a common Lipschitz bound \(C\) there, since \(r,\lambda\)
and \(r-2m\) have positive minima. In the norm weighted by
\(e^{-K(|s|+v-V)}\) each Volterra integral costs at most \(1/K\).
Choose \(K>C\). This gives uniqueness even for a competing regular
solution for which the global trial ball has not been proved.

The known \(W_s,U_v\) give the missing derivatives by differentiating
the \(U\) equation in \(s\) and the \(W\) equation in \(v\). The two
resulting linear integral systems have continuous coefficients and
known inhomogeneous terms. Difference quotients converge by the
same weighted estimate on compact rectangles. At each higher order
the mixed derivatives reduce to the first-order equations, and
the two pure missing derivatives again enter linearly. This proves
smoothness up to the traces, including mixed parameter derivatives.

The remaining mass constraint propagates. In fact
\(Z_v=-a\vartheta/r,\ \vartheta_s=-\lambda Z/r\), hence
\[
 E=m_s-dZ^2/a,\qquad E_v=-2\vartheta^2 E/(r\lambda),\qquad E(s,V)=0 .
\]
This proves (1), so \(m\ge0\) and then \(H\ge0\), \(a,\lambda\ge1\).
The checker computes the four-dimensional connection using the
coordinates \((s,v,\xi=\cos\theta,\varphi)\), with off-diagonal
metric entry \(B=2a\lambda/d\) and angular entries
\(r^2/(1-\xi^2),r^2(1-\xi^2)\). It verifies
\[
 (\log B)_s=a_s/a+2Z^2/(ra),\quad
 (\log B)_v=\lambda_v/\lambda+2\vartheta^2/(r\lambda),\qquad
 (\log B)_{sv}=-2H/r-4Z\vartheta/r^2 .
\]
Using the full Christoffel formula with these jets, the calculation
checks all sixteen Ricci entries against \(4\psi_i\psi_j\), the
wave equation and \(g^{ij}r_i r_j=d\). Coordinate poles are removable
by the round metric. In particular the sign of the null metric here
accounts for \(s\) increasing to the past.

On \(s=0\), \(F=C_p,\ r=v,\ \lambda=1,\ Y=0\), so the radial mass
equation solves \(m_v=d C_p^2/v^2\) with precisely the original corner
value. For the original Bondi average \(\bar g\),
\((\log a)_v=2m/(r^2d)=(\log\bar g)_v\) on that cone. Consequently
\(a(0,v)=\bar g(0,v)/\bar g(0,V)\), matching the derivative of the
chosen time change. This also fixes the lapse there. For
\(0\le s\le\eta/2\), the finite collar satisfies the same system
on the common rectangle near \(V\), with the same data on the two
characteristics. Compact uniqueness proves equality on an overlap.
The first-order system with both traces continued smoothly across
the corner gives smooth matching through \(s=0\) at every finite
\(v\). One can solve on a short two-sided strip for each fixed
finite \(v\)-range by continuous dependence on the regular initial
values and compactness. The same uniqueness applies on the future side
while the radial chart is regular. No common positive future strip
length at all radii is needed for this matching.

## 4. The null end before the prescribed cone

The trial estimates give \(2<\Omega^2<7\). At constant \(s\) the
outgoing radial affine differential is proportional to \(\Omega^2dv\),
so every outgoing generator has infinite physical length toward
infinity. To see smoothness there fix any bounded \(s\)-interval.
Use
\[
 z=1/v,\quad R_1=r-v,\quad P=1+zR_1,\quad J=Y/z^2,\quad
 h=2a\lambda m/(P^2d),\qquad d=1-2mz/P .
\]
Now the bounded variables satisfy
\[
 (a,F,m)_z=(-h,-J,-d(zJ-\lambda F/P)^2/\lambda),\qquad
 (R_1,\lambda,J)_s=(a,z^2h,zhF/P).
\]
Their traces at any finite outer anchor \(z=z_0>0\) and at
\(s=0\) are smooth, with \((R_1,\lambda,J)=(0,1,0)\) at \(s=0\).
All denominator margins remain uniform on the closed range of
values, including \(P\ge3/4\). The differentiated integral argument
of §3 gives derivative bounds independent of a lower cutoff on \(z\),
since the lengths of both intervals stay bounded and all the right
sides are regular at zero. Next-order bounds give continuous limits
and smooth one-sided extension. The same equations also match the
transverse jets of the future compactification at zero. More directly,
one can solve on a short interval of negative \(s\) starting with the
same smooth traces at \(s=0\) and \(z=z_0\), using boundedness and
regular denominator margins on this compact domain.

The conformal metric for factor \(z\) is
\(-\Omega^2ds\,dz+P^2d\omega^2\). At the end \(P=1,\lambda=d=1\).
Thus \(dU_B=-2a_\infty ds\) is the normalized affine retarded time
there, with \(a_\infty\) the limit of \(a\). This adds only earlier
cones. The geodesic equation used in the
[full spacelike argument](spacelike_proof.md) follows from the same
connection as in §3. With angular momentum magnitude
\(J_\omega=r^2|\dot\omega|\),
\[
 \ddot v=-(\log\Omega^2)_v\dot v^2+
                  2a J_\omega^2/(\Omega^2 r^3).
\]
Smoothness in \(z\) gives \((\log\Omega^2)_v=O(v^{-2})\) for bounded
\(s\), uniformly down to \(s=0\).

## 5. A spacelike graph and its asymptotic derivatives

Continue the small positive constant slope of the cap near \(V\).
Assume \(0<b(V)<\eta/2\), where the slice is \(s=b(v)\).
Use a fixed smooth function \(\gamma(v)\) equal to zero near \(V\),
one for \(v\ge V+1\), with values in \([0,1]\). For the initial
constant slope \(\beta>0\), solve
\[
 b'=(1-\gamma)\beta+\gamma\,\lambda(b(v),v)/a(b(v),v).
\]
The ratio is in \([3/5,5/3]\). The graph is global and increasing,
with \(dr/dv=a b'+\lambda>0\) and \(s\asymp v\asymp r\) on the end.
It is spacelike since its radial squared length per \(dv^2\) is
\(\Omega^2 b'>0\). The two future null derivatives of \(r\)
have opposite signs. This persists on the unchanged overlap through
the transition to the central cap.

The following details control derivatives at infinity, where smoothness
on compact rectangles alone would not suffice. Write \(S=v+s\).
From (1) and (2),
\[
 \begin{split}
 a-1&=O((V+s)^{-1}),\quad \lambda-1=O(v^{-1}),\\
 F_s-F_b'&=O((V+s)^{-2}),\qquad F_v=O(v^{-2}),\\
 m_s&=O((V+s)^{-2})\quad(s>\eta),\qquad m_v=O(v^{-2}).
 \end{split}
\]
For example \(F_s-F_b'=\int_V^v HF/r\,dx\). The mass estimates
then use (1). They give limits \(m_\infty,F_\infty\) along the
increasing graph with errors \(O(1/r)\). All these bounds persist
under any fixed number of parameter derivatives at fixed labels.
The sup-norm result in §2 first bounds parameter derivatives of
\(a,\lambda,F,m\), and bounds the derivatives of \(r\) by \(O(S)\).
Substituting in the same integrals proves the displayed rates.

For pure derivatives take \(x=s,\ y=v,\ A=V+s,\ P_x=a,\ P_y=\lambda\)
on \(s>\eta\), or \(x=v,\ y=s,\ A=v,\ P_x=\lambda,\ P_y=a\)
on the entire quadrant. The integration edge \(y=y_0\) is respectively
\(V\) or 0. There \(P_x=1,\ F\) is constant in \(x\). For \(j\ge1\),
\[
 \partial_x^j(P_x,F,m)=O(A^{-1-j}),\qquad
 \partial_x^jP_y=O(S^{-2}A^{1-j}).
\]
To verify these simultaneously, \(r_x=P_x\) gives
\(\partial_x^j r=O(A^{1-j})\) from lower orders. Differentiate
\(H\) and \(HF/r\) only \(j-1\) times to obtain
\(O(S^{-2}A^{1-j})\) and \(O(S^{-3}A^{1-j})\), respectively.
This gives the asserted derivative of \(P_y\) directly and of \(F\)
by integration in \(y\). Now differentiate
\(m_x=d(F_x-P_xF/r)^2/P_x\) \(j-1\) times. Each differentiated
parenthesis of order \(i\) costs \(O(A^{-1-i})\). This proves the
mass estimate. Finally the \(j\)-th \(x\)-derivative of
\[
 (\log P_x)_y=2P_y m/(r^2d)
\]
is \(O(S^{-2}A^{-j})\) with all needed derivatives already bounded.
Integration gives the desired estimate on \(P_x\). Parameter
derivatives satisfy the same induction, with constants depending
on their order. Where \(s\asymp v\), the estimate \(O(r^{-1-j})\)
for mixed derivatives of order \(j\) of \(a,\lambda,F,m\) follows
from \(a_v=\lambda_s=H\), \(F_{sv}=HF/r\) and either mass
constraint, in that order at each total degree.

In this region \(\partial_s(\lambda/a)=O(v^{-2})\) and positive
parameter derivatives of \(\lambda/a\) at fixed labels are \(O(v^{-1})\).
Hence derivatives \(\partial_p^i b\), \(i\ge1\), grow at most like
\(1+\log v\). Indeed the leading coefficient in the differentiated
graph equation is integrable, and every lower term involving a
derivative of the argument gains a factor \(v^{-1}\) beyond the
\(O(v^{-1})\) bound. Finite powers of the logarithm times this extra
factor are bounded. The same estimates apply to
\(\partial_p^i r(b(v),v)\) by integrating \(a-1\), then to the inverse
label at fixed areal radius since \(dr/dv=2\lambda\) on the end.
Spatial derivatives of the graph and inverse follow by their first-order
equations. Each parameter derivative of either argument in a composed
field brings an extra spatial derivative of that field, absorbing the
logarithms. Thus the decay orders are preserved in fixed areal
coordinates, also after parameter differentiation.

## 6. Induced data, ADM mass and radiation

On the terminal part of the graph use areal tangent and future normal
\[
 T=\tfrac12(a^{-1}\partial_s+\lambda^{-1}\partial_v),\qquad
 N=\tfrac{\sqrt d}2(-a^{-1}\partial_s+\lambda^{-1}\partial_v).
\]
They obey \(Tr=1,\ Nr=0,\ g(T,T)=d^{-1},\ g(N,N)=-1,\ g(T,N)=0\).
The induced metric is \(d^{-1}dr^2+r^2d\omega^2\). The scalar
obeys \(\psi=F_\infty/r+O(r^{-2})\),
\(\Phi=T\psi=O(r^{-2})\) and
\(\Pi=N\psi=(NF)/r=O(r^{-3})\) since \(Nr=0\).
Use \(K(X,Y)=g(N,\nabla_X Y)\). The angular eigenvalues vanish
and the radial eigenvalue from direct differentiation is
\[
 d\,g(N,\nabla_T T)
 =\frac{\sqrt d}{2r}(Z^2/a^2-\vartheta^2/\lambda^2)
 =-2r\Pi\Phi=O(r^{-4}).
\]
The symbolic check also gives \(Tm=r^2(\Pi^2+d\Phi^2)\).
The slice satisfies the constraints as smooth induced data.
The end has infinite radial distance and, with the regular cap,
gives a complete one-ended slice. In Cartesian coordinates its
metric is \(\delta_{ij}+f(r)n_i n_j\) with \(n_i=x_i/r\) and
\(f=d^{-1}-1\). The ADM integrand contracted with \(n\) is exactly
\(2 f/r\), so the mass surface integral is \(rf/2=m/d\).
It tends to \(M_{\rm ADM}=m_\infty\), with \(d^{-1}=1+2M_{\rm ADM}/r+
O(r^{-2})\). The momentum vanishes in the limit by the decay of \(K\).
The bound on the trace mass plus the radial flux of §2 yields
\(M_{\rm ADM}<3.03D\).

In fact there is a quantitative comparison with the mass on the given
cone. Use \(F_{\mathcal I}(s)=F(s,\infty)\) and \(M(s)=m(s,\infty)\).
Section 4 and \(m_s=d Z^2/a\) give
\(M'(s)=F_{\mathcal I}'(s)^2/a_\infty(s)\). The radial remainder
\(|M(s)-m(s,v)|=O(1/v)\) holds uniformly for all \(s\) by §2.
Taking the limit on the graph gives
\[
 M_{\rm ADM}-M_B(0)=\int_0^\infty F_{\mathcal I}'(s)^2/a_\infty(s)\,ds\ge0.
\]
Since the first entry of the pair \(j\) is below 28,
\[
 |F_{\mathcal I}'-F_b'|
 \le 28D^2/(V+s)^2,\qquad
 (M_{\rm ADM}-M_B(0))^{1/2}
 \le \|F_b'\|_2+\frac{28D^2}{\sqrt3\,V^{3/2}},
\]
using \(a_\infty\ge1\). Optionally shorten the common collar further
so \(\eta(1+L)^2<2^{-24}\). The right-hand side is then below
\(10^{-3}\sqrt D\) for \(V\ge1024D\). In particular the extra mass
can be kept below \(10^{-6}\) at \(D=1\). This optional estimate
concerns the past radiation alone. All later Bondi masses are those
of the original cone by the matching and global identification.

## Replay and scope

~~~sh
.venv/bin/python -B output/verification/reduced/spacelike_end.py
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_spacelike_end.py
~~~

The checker recomputes the rational bounds and 46 symbolic identities,
including the full Ricci calculation, then compares the saved report.
The analytic fixed point, smoothness and decay proofs require
mathematical review. This exterior result draws no conclusion about
the maximal Cauchy future on its own.
