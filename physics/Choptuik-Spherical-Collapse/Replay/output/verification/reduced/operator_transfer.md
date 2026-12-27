# From the radial estimates to the physical evolution

See the [independent continuum reconstruction](continuum_proof.md)
for the regularity and center arguments, the [spectral proof](continuum_spectral.md)
for the integrated trace and two new contour bounds, and the
[physical section](section_proof.md) for exact gauge identities
and a fixed-collar proof.

This is a conditional proof of the operator and local dynamical implications
in [dominant](dominant.md), [local](local.md) and the first part of
[entry](entry.md). The mass argument uses §§1–4 and §7. The local graph
also uses §§5–6. In particular, the family estimate in §7 is independent
of the contour count and of any invariant manifold.

Assume the regular real RT solution and optical chart, with positive radial
Jacobian, the oriented two simple axial turns, the signed half-period
and the short analytic continuation across the past cone. Assume the
quoted **continuum** source and finite evolution enclosures, and the
signed trial and normalization bounds used by the checkers. A digest or
a finite determinant alone cannot supply these hypotheses. Below, the
forward estimates use the joint source bound. Only §5 uses the separate
high logarithmic norm, finite index and twisted Green bounds. This note
stops before the quantitative small return and makes no assertion about
the trapping or exterior enclosures.

## 1. Two clocks and the radial gain

Use the fixed generator's log-radius clock \(s\), physical radius \(y\)
in its current unit, and the wave \(w\) in [the family convention](../../../plan/centre_cone/bondi_stage4_smooth_family.md#initial-cone).
Write \(A_i u(y)=\int_0^1 t^i u(ty)\,dt\). The equations on \(0\le y\le1\) are
\[
 \begin{split}
 n=A_1w,\quad g=\exp(2y^2A_1(n^2)),\quad
 G=g/(A_0g)(1),\quad b=A_0G,\quad R=2yn^3G-3b_y n,\\
 (\partial_s+(y-b)\partial_y)w=(2b_y-1)w+R .
 \end{split}                                                     \tag{1}
\]
The generator is characteristic at 1. At 0 the velocity is negative,
so the backward characteristics remain in the core. At any integer
regularity \(i\ge0\), \(b,R\) are locally analytic from \(C^i\) into
\(C^{i+2},C^{i+1}\), respectively, near real profiles. Indeed
\[
 yn_y=w-2n,\qquad G_y=2yn^2G,\qquad
 b_y=2yA_2(n^2G),\qquad b_{yy}=2n^2G-4A_2(n^2G).
\]
In \(R_y\), every occurrence of \(n_y\) has a factor \(y\). These formulas
give continuous derivatives up to the axis by integration from the open
interval and give the asserted analytic bounds by products and bounded
averages. This proves the gain also at \(i=0\).

Use the optical time \(\tau\) of the comparison matrices, with
\(L=2\pi,\ \nu=\mu_{\rm RT},\ \rho=e^{-\nu L}\). The moving-label
equations in [the graph construction](../../../plan/centre_cone/explicit_algebra_wave_stable.md#1-the-optical-evolution-is-analytic-in-its-data)
use half this time and twice this dilation rate. Below both calculations
use \(\tau\). The characteristic label \(x\) runs from the generator at
0 to the axis at 1. Set \(Iu(x)=\int_x^1 u\) and use the state \(z=(U,j)\),
\(U(0)=0\), in \(X^i\subset(C^i)^2\). Define
\[
 \begin{split}
 J=e^U/\int_0^1 e^U,\quad Y=IJ,\quad n=I(JYj)/Y^2,\quad
 B=\nu J(1)\exp(2I(JYn^2)),\\
 K=I(JB)/Y,\qquad c=K(0),\qquad H_b=2I(JBY^2 n^2)/Y^3,\qquad F=YH_b,\\
 (\partial_\tau+\nu x\partial_x)(U,j)=
 \big(F(0)-F,\ (2F-c)j+(2Bn^2-3H_b)Yn\big)=:\mathcal G(z).
 \end{split}                                                     \tag{2}
\]
On the right of (2), \(n\) is in label coordinates. The right hand side
is analytic on a neighbourhood of each real state in \(X^i\), including
\(i=0\). Factor \(Y=(1-x)\int_0^1J(1+t(x-1))\,dt\). Each normalized
integral then uses a bounded average, with denominator separated from
zero. The map \(U\mapsto Y\) gains a derivative.

For \(D_a u=u(a\,\cdot)\), solve
\[
 z(\tau)=D_{e^{-\nu\tau}}z(0)+
 \int_0^\tau D_{e^{-\nu(\tau-r)}}\mathcal G(z(r))\,dr.
\]
Dilations are strongly continuous contractions. On a sufficiently short
time interval this is a contraction on continuous paths in a small complex
tube about a fixed solution, with contraction constant bounded by the
interval length times a uniform derivative bound. Its iterates converge
locally uniformly, giving analytic dependence on the data. Subdivision
applies on a fixed regular slab. For initially smooth data, a bounded
real \(C^0\) tube suffices to propagate every finite regularity. Once the
lower norms are bounded, the differentiated products and averages give
\(\|\mathcal G(z)\|_{C^i}\le C_i(1+\|z\|_{C^i})\). Grönwall bounds the
next norm through the slab. At a putative earlier endpoint the mild
formula has a limit in that norm by strong continuity and dominated
convergence, allowing a restart.

For real \(C^1\) states \(ds/d\tau=c>0\), \(w(s,Y)=j\) give (1).
Indeed \(B=cG,\ K=cb,\ F=cb_y\) in the corresponding coordinates.
Differentiating the normalization of \(J\), using
\(\int_0^1 JF=c-\nu J(1)\), gives
\((\partial_\tau+\nu x\partial_x)\log J=c-\nu-F\), hence
\((\partial_\tau+\nu x\partial_x)Y=cY-K\).

Conversely, for a classical solution of (1) with initial labels
\(Y_{\rm in}\), let \(\phi_s(y)\) be the backward foot at time zero
and \(\xi=Y_{\rm in}^{-1}(\phi_s(y))\). This solves homogeneous
transport, with \(\xi(s,1)=0,\ \xi_y<0\). The axis value
\(a(s)=\xi(s,0)>0\) satisfies \(a'=b(s,0)\xi_y(s,0)<0\).
Set \(x=\xi/a(s),\ \tau=-\nu^{-1}\log a(s)\). For the inverse
radius \(Y\), this gives \(ds/d\tau=\nu J(1)/b(s,0)=c\) and
\((\partial_\tau+\nu x\partial_x)Y=cY-K\). Differentiating and
putting \(U=\log(J/J(0)),\ j=w(s,Y)\) recovers (2), including the
axis normalization. This identifies the same moving labels under
successive restarts. Physical uniqueness also follows directly by
subtracting (1) along one solution's characteristics. The velocity
difference multiplies the other solution's bounded slope and the radial
maps are locally Lipschitz in sup norm, so Grönwall gives equality.
On a moving outer boundary this argument applies wherever the backward
feet stay inside the earlier domains and each domain contains 1.
The radius of the chosen generator is \(R_0e^{-s}\). At RT the chart
repeats after \(L\), \(s\) advances by \(T\) and the wave changes sign.

## 2. The linear equation and the one boundary trace

Along the smooth base, let \(u\) be a fixed-\(s\) variation of \(w\).
Besides transport and multiplication by \(2b_y-1\) it has source
\[
 \mathcal L u=(Db\,u)w_y+2(Db_y\,u)w+DR\,u.
\]
This gains one derivative by §1. In the **background** labels write
\(\mathcal J_\tau u=J^2 u(Y)\). Differentiating with (2) gives velocity
\(\nu x\), scalar growth \(c-2\nu\), and source
\(N=c\mathcal J_\tau\mathcal L\mathcal J_\tau^{-1}\).
The source repeats after \(L\) by the scalar symmetry of (1).
Removing the scalar growth and using an additional weight \(e^{-\lambda\tau}\)
gives generator \(\mathscr D+N-\lambda\) with
\(\mathscr D=-\nu x\partial_x\). Its signed endpoint at one period
is multiplied by \(-q_0e^{\lambda L}\), \(q_0=e^T\rho^2<.9\).
The fixed-clock signed return at the rising turn is denoted by \(A\),
and \(\mathcal J=\mathcal J_0\) there.

Use \(H=\{f\ {\rm absolutely\ continuous},\ f'\in L^2\}\), with
\(\|f\|_H^2=|f(0)|^2+\|f'\|_2^2\), complexified for spectral arguments.
The dilations are strongly continuous contractions on \(H\) by substitution
and density. The source is bounded there through \(H\hookrightarrow C^0\)
and the gain into \(C^1\). The mild evolutions on these spaces agree by
uniqueness. At weight zero, variation of constants gives
\[
 A=W+\mathcal K,\qquad W=-q_0 D_\rho,\qquad
 \mathcal K:C^i\longrightarrow C^{i+1}\quad(i\ge0).
                                                               \tag{3}
\]
Indeed each source insertion in the endpoint integral acts on an
evolution bounded at level \(i\), and subsequent free transport is
bounded at level \(i+1\). Strong continuity at the latter level for
each input suffices. Thus \(\mathcal K\) is compact on each \(C^i\) and
on \(H\), using the compact embedding \(H\hookrightarrow C^0\) from
the \(1/2\)-Hölder estimate.

Let \(P=P_{80}\) be the orthogonal projection in \(H\) onto polynomials
through degree 80, \(Q=1-P\), and \(B_f P\) the finite comparison source.
For the contour use \(\widetilde N=B_f P+\sigma(N-B_f P)\),
\(0\le\sigma\le1\). For forward columns take \(\sigma=1\).
The finite source also has the gain in (3), since each coefficient
\(\int f' p_k\) against a shifted orthonormal Legendre polynomial
is bounded in \(C^0\) by integration by parts. Piecewise continuity in
time suffices throughout. Split a weighted solution into \(p,h\) in
\(PH,QH\) and set \(g=\sigma(N-B_f)p\). Then
\[
 \begin{split}
 p'&=(\mathscr D_P+B_f-\lambda)p+Pg+\sigma PNh-\nu e h_x(1),\\
 h'&=(Q\mathscr D Q+\sigma QNQ-\lambda)h+Qg,\qquad
 e=(0,1,\sqrt3,\ldots,\sqrt{159})^t,\\
 \tfrac12(\|h\|_H^2)'&=
 -(\lambda+\nu/2)\|h\|_H^2-\tfrac\nu2|h_x(1)|^2+
 \operatorname{Re}\langle h,\sigma Nh+Qg\rangle_H .
 \end{split}                                                     \tag{4}
\]
For smooth states, \(h(0)=h(1)=0\) by orthogonality. In
\(\langle p_k,(-\nu x h_x)_x\rangle_{L^2}\) the bulk term vanishes
because \(xp'_k\) has degree at most 79. The boundary is
\(-\nu p_k(1)h_x(1)\). Dilation preserves \(PH\), and integrating
\(-\nu\operatorname{Re}\int\overline{h_x}(xh_x)_x\) gives the energy row.

For general initial data the spatial derivative trace is an **integrated**
trace. The free high evolution is \(Q D_{e^{-\nu t}}|_{QH}\), a semigroup
by invariance of the low polynomials. Add the bounded high perturbation
by the mild formula. Approximate initial high states in \(H\) and high
forces in \(L^2(H)\) by smooth projected ones. The resulting solutions
converge uniformly in \(H\) by Grönwall. Their differences satisfy (4),
which after integration makes their traces Cauchy in time \(L^2\).
Smooth solutions here exist by the same formula at higher regularity,
since \(P,Q\) are bounded at each positive integer level. This proves
the integrated energy identity and uniqueness of the limiting trace.
Approximating the full equation too gives both rows of (4) in integral
form for arbitrary \(H\) inputs. No spatial trace bound on the initial
unit ball of \(H\) is required.

## 3. Forward columns from the true turn

Assume the [three uniform full-output discrepancies](../../../plan/centre_cone/bondi_dilation_signed_source.md)
\(\|(N-B_f)\Pi_i\|\le\epsilon_i\) on the orthogonal input bands
ending at 48, 64 and 80, and the [joint bound](../../../plan/centre_cone/bondi_dilation_joint_source.md)
\(\|NQ\|\le\zeta\). Use the finite [forward Grams](../../../plan/centre_cone/bondi_dilation_signed_green.md)
at \(\lambda=.715\). For each band these supply an initial observation
bound \(o_i=\sqrt{\|O_i\|}\) and two causal gains
\(\Gamma_{ij}=\sqrt{H_{ij}}+\sqrt{K_{ij}}\), for bulk and scalar
forcing along \(e\). This follows from the Hilbert–Schmidt bound for
earlier blocks and the maximum local bound for the direct sum of
same-block operators. At the endpoint the corresponding gains after
projection \(M\) are the square roots of \(\|MC_j M^*\|\), by
congruence of upper control Grams. These uses require upper bounds in
quadratic form order for the Grams. Only forward kernels enter.

In (4) take the exact weighted path starting at \(d\) after the binary
phase and first stop at \(L\). Split the high solution linearly into its
free part and its part forced by the **actual** \(Qg\) with zero initial
value. For either part separately use \(X=\|h\|_{L^2(H)}\),
\(Y_b=\sqrt\nu\|h_x(1)\|_2\) and
\[
 \theta=\max(0,\operatorname{Re}\langle h,Nh\rangle_{L^2(H)}/X^2)
\]
with value zero at \(X=0\). By orthogonality and Cauchy–Schwarz,
\(\|PNh\|_{L^2(H)}\le\sqrt{\zeta^2-\theta^2}\,X\). The two parts can
have different \(\theta\). Write \(\alpha_0=\lambda+\nu/2\),
\(a=\alpha_0-\zeta>0,\ j_0^2=\alpha_0^2-\zeta^2,\ f_0=(\alpha_0+j_0)/2\)
with \(j_0>0\). For unit free input (4) gives
\(2(\alpha_0-\theta)X^2+Y_b^2\le1\). For forced input the right hand
side becomes \(2X\|Qg\|_{L^2(H)}\).

With any pair of gains \(b,v_b\), the free low response costs
\(H_c(b,v_b)\), and the forced low response **including** direct
\(Pg\) costs \(C_c(b,v_b)\|g\|_{L^2(H)}\), where
\[
 \begin{split}
 H_c^2&=(b\zeta)^2/(2f_0)+\nu v_b^2,\\
 C_c^2&=b^2+(s_b+\sqrt{s_b^2+\nu v_b^2/(2a)})^2,\qquad
 s_b=\zeta b/(2j_0).
 \end{split}
\]
Indeed maximize \(b\sqrt{\zeta^2-\theta^2}X+v_b\sqrt\nu Y_b\) on
the free ellipse, or complete the square on the forced ellipse and
combine with \(b\|Pg\|\) by orthogonality. Use the two ratio
inequalities in [dominant](dominant.md#turn-and-forward-comparison).
The pointwise homogeneous high rate is at most \(-a\) by (4).
Consequently the high endpoint costs at most
\(e^{-a(L-d)}\|h(d)\|+\|g\|_{L^2(H)}/\sqrt{2a}\) by convolution.

For the finite weighted propagator \(U_f\), write \(F_f=U_f(L,0)\).
Only \(p(d)\) needs a backward lift, of norm at most
\[
 B_\ell=\exp[d_t(\|\mathscr D_P\|+\lambda+259+\sum_i\epsilon_i)],
 \qquad 0\le d\le d_t .
\]
Here \(\|N\|\le259\) uses \(|f(x)|^2\le(1+x)\|f\|_H^2\).
The Frobenius bound on \(\mathscr D_P\) in the checker follows since
the derivative-space column \(k\) of \(-\mathscr D_P/\nu\) has diagonal
\(k+1\) and entries \(p_i(1)p_k(1)\) for \(i<k\), by integration by
parts, with all other entries zero. Extend all controls by zero before
\(d\) and restrict observations to \([d,L]\). Set
\(b=\sum_i\epsilon_i\Gamma_{i0}\), \(v_b=\sum_i\epsilon_i\Gamma_{i1}\).
Then \(\|g\|\le\sum_i\epsilon_i\|\Pi_i p\|\), with time \(L^2\) norms,
gives
\[
 \|g\|\le
 \frac{B_\ell\|p(d)\|\sum_i\epsilon_i o_i+
 H_c(b,v_b)\|h(d)\|}{1-C_c(b,v_b)} .
\]
The denominator is positive by the checker. The same comparison for
\(Mp(L)\) uses the endpoint gains with free low cost
\(B_\ell\|MF_f\|\|p(d)\|\). Thus feedback is paid once using the
actual error. There is no inversion of the infinite-dimensional flow.

Finally evolve over \([L,L+d]\). Put \(G_t=e^{259d_t}\),
\(u_t=259d_t G_t\), \(a_t=(\|\mathscr D_P\|+\lambda)d_t+u_t\).
Free weighted dilation is contractive. Duhamel bounds growth by \(G_t\)
and the change due to the source by \(u_t\) per unit input. A low input
has free drift at most \((\|\mathscr D_P\|+\lambda)d_t\) by integrating
its generator. Charge the full growth of a high input in both projected
rows. If \(L_I,L_\perp,H_e\) bound the low, orthogonally projected low
and high endpoints at \(L\), take \(R_e=G_t\sqrt{L_I^2+H_e^2}\).
For a unit low or unit high initial column the full and projected
costs before multiplying by \(q_0e^{\lambda L}\) are at most
\[
 R_e,\quad
 L_\perp+a_t L_I+G_t H_e+\delta_u R_e,\quad
 u_t L_I+G_t H_e+\delta_u R_e .
\]
Here \(d_0\in PH\) is the unit anchor,
\(\ell=\langle d_0,\cdot\rangle_H\), and
\(\Pi_u=1-u\ell,\ \ell u=1,\ \|u-d_0\|\le\delta_u\).
The orthogonal projection \(1-d_0\ell\) commutes with \(P,Q\).
Changing it costs at most \(\delta_u\) in operator norm.
The elapsed time is \(L\) and the sign is common to the rows.
This proves the column interpretation used by [the checker](dominant.py).

## 4. A line and the two exact gauges

Let \(D=\mathcal J W_1,\ r=(A-m)D,\ c_D=\ell D>0,\ u_0=D/c_D\).
For each allowed \(u\) write \(B_u=\Pi_u A|_{\ker\ell}\). The positive
two-by-two majorant in [dominant](dominant.md#from-the-columns-to-the-eigenpair)
controls the two component norms of every iterate of \(B_u\) by induction.
The resolvent bounds follow by summing that comparison, also for complex
parameters. For real \(z\in[100,101]\) put
\[
 w_z=(z-B_{u_0})^{-1}\Pi_{u_0}r,\qquad
 \Phi(z)=m+(\ell r+\ell A w_z)/c_D .
\]
The verified normalization bounds give
\(\|u_0-d_0\|^2=(\|D\|^2-c_D^2)/c_D^2\) within the tilt allowance.
On the orthogonal decomposition with axis \(d_0\),
\(\|\Pi_u\|=\sqrt{1+\|u-d_0\|^2}=\|u\|\).
The scalar and resolvent comparisons place \(\Phi\) strictly inside
the interval. Its continuous real fixed point \(\mu\) gives
\(v=D+w_\mu,\ Av=\mu v\), by applying \(\Pi_{u_0}\) and \(\ell\).
The checked tangent error keeps \(u=v/c_D\) in the allowed tilt.
In \(\mathbb C u\oplus\ker\ell\) the diagonal blocks of \(A\) are now
\(\mu,B_u\) with zero lower off-diagonal block. Hence \(\mu\) is simple,
and
\[
 \Lambda=\big(\ell+\ell A(\mu-B_u)^{-1}\Pi_u\big)/c_D
\]
satisfies \(\Lambda v=1,\ \Lambda A=\mu\Lambda\). The restriction to
\(\ker\Lambda\) is similar to \(B_u\) by \(\Pi_u\), giving the stated
complementary bound. This step uses no other spectral information.

Let \(f=w_*(0,\cdot)\), \(a_*=\partial_s w_*(0,\cdot)\) and
\(b_*=f+yf'\). The physical return
\(P_*=\mathcal J^{-1}A\mathcal J\) fixes \(a_*\) by autonomy. A change
of initial generator radius by a factor \(1+\varepsilon\) has initial
variation \(b_*\). In background units the ray solves \(y_s=y-b\),
so at fixed background endpoint its relative variation is \(\rho^{-1}\)
by the backward foot derivative at 1. At fixed perturbed log-radius
duration the endpoint radius must instead vary by 1 in relative units.
The background time adjustment is therefore \(\rho^{-1}-1\).
With the endpoint sign,
\[
 P_* b_*=\rho^{-1}b_*+(\rho^{-1}-1)a_* .
\]
This uses the analytic collar to vary the ray in both directions.
The lines \(a_*,a_*+b_*\) are independent since
\(a_*(0)>0,\ b_*(0)=0,\ b_*'(0)=2f'(0)>0\).
The section direction \(Z\) in the [prescribed family](../../../plan/centre_cone/bondi_stage4_smooth_family.md#initial-cone)
subtracts a combination of these gauges from \(W_1\). Consequently
\[
 \eta=\Lambda\mathcal J Z=\Lambda D,\qquad
 |\eta-1|\le\|\Lambda\|\|D-v\|_H<1.6\,10^{-14}.
                                                               \tag{5}
\]

## 5. The inner circle and moving labels

### The count

For the homotopy in §2 the signed endpoints depend continuously on
\(\sigma\) in operator norm on \(H\), by subtracting the mild formulas.
They all satisfy (3) with the same \(W\). At \(\sigma=0\) the polynomial
space is invariant, and the quotient is the compression of \(W\).
Its norm is at most \(q_0\). The finite seed count and the strict
resolvent comparison in [local](local.md#count-on-the-anchored-space)
give exterior rank three for the continuous finite restriction, hence
for the model. For \(|z|=.9\), \(z-W\) is invertible and the compact
perturbation has Fredholm index zero after subtraction from \(z\).
Thus it suffices to exclude eigenvectors.

For such an eigenvector use (4) at \(\lambda=9/200\). Its twisted
condition is \(u(L)=-ze^{-\lambda L}u(0)/q_0\), so the endpoint high
energy does not decrease. The upper bound \(-.055920796\) for the
factored high bulk rate at \(\sigma=1\) applies also at \(\sigma=0\)
since \(-\nu/2\) is smaller. Affinity of the form gives it throughout.
Thus \(X=\|h\|_{L^2(H)}\), \(Y_t=\nu\|h_x(1)\|_2\) satisfy
\[
 \alpha X^2+Y_t^2/(2\nu)\le X\|Qg\|,\qquad
 \alpha=\lambda+.055920796 .
\]
With \(b,d_b\) the error-weighted **twisted** Green gains in the
two finite channels, (4) gives
\(\|g\|\le b\|Pg\|+b\zeta X+d_bY_t\).
Here the finite twisted problem is invertible by the same finite
comparison, since reweighting multiplies both endpoint terms by the
same scalar. Completing the square and combining the orthogonal parts
as in §3 gives exactly the [checked cost](local.py) below .824.
Thus \(g=0\), then \(h=0\), and finally \(p=0\). The exterior Riesz
rank is constant by norm continuity, using a common large outer circle.

Moving from the binary cut to the true turn interchanges two bounded
segment factors of the exact return, with the sign absorbed into one.
For \(UV,VU\), the nonzero resolvent sets agree by the identity
\((z-UV)^{-1}=z^{-1}(1+U(z-VU)^{-1}V)\) and its reverse. Each
intertwiner is injective on generalized eigenspaces at nonzero \(z\)
since the corresponding product is invertible on that space.
Hence the three dimensions at the true turn are exhausted by §4.
They are simple. On each \(C^i,\ i\ge1\), (3) again gives Fredholm
index zero outside \(q_0\). Eigenvectors in \(H\) there lie in \(C^1\)
by \(u=(z-W)^{-1}\mathcal K u\), using the dilation series, and the
same argument bootstraps to every finite level. Conversely all chains
on these spaces inject into \(H\). The remaining spectrum on each
space lies strictly inside .9. The dilation-series regularity argument
for \(v\) alone uses just (3) and §4.

### The core derivative

Let \(\mathcal E_t\) be (2)'s evolution, \(\mathcal S(U,j)=(U,-j)\)
and \(\mathcal F=\mathcal S\mathcal E_L\). On \(X^i,\ i=1,2\), this
is analytic near the compact curve of fixed states \(z_\theta\) of
the echo. The curve has period \(2L\). The only state on it equal to
\(z_0\) is at phase zero modulo \(2L\), by the central turns and their
opposite orientations. Its tangent projects to \(c(0)a_*\) in the
physical variables. At \(z_0\) define the split surjection
\[
 \mathcal Q(\delta U,\delta j)=
 [(\delta j-(f'\circ Y_0)\delta Y)\circ Y_0^{-1}]
          \ \in C^i/\mathbb R a_*,
\]
where \(Y_0\) denotes the initial RT radius function. A right inverse
uses zero \(\delta U\) and a bounded choice of representative.
This intertwines \(D\mathcal F\) with \(P_*\) modulo phase. To see
this, differentiate (1)–(2) for smooth variations at fixed \(s\).
The change of the final \(s\) contributes only a multiple of \(a_*\).
Such differentiation is legitimate on smooth paths by working one
order higher in (2) and differentiating the inverse radius relation.
Both sides are bounded linear maps at level \(i\), so density suffices.

For clarity, the kernel action can be computed without a physical
return derivative on a neighbourhood. Relabel \(z_\theta\) by an
increasing \(C^{i+1}\) diffeomorphism \(\varphi\) fixing both endpoints,
replacing \(j,U\) by \(j\circ\varphi,\ U\circ\varphi+
\log(\varphi'/\varphi'(0))\). These tangents together with phase give
the kernel. Indeed, after subtracting phase the physical variation is
zero, so \(\delta Y=Y_0'h,\ \delta j=j_0'h\) for a unique endpoint-zero
\(h\in C^{i+1}\), with bounded inverse by the radial gain.
At elapsed time \(t\) the state is the relabelled RT state at phase
\[
 \theta-\nu^{-1}\log\varphi(e^{-\nu t}),\qquad
 \varphi_t(x)=\varphi(e^{-\nu t}x)/\varphi(e^{-\nu t}).
\]
Indeed the phase speed is \(\varphi_t'(1)\). The transported label
satisfies \((\partial_t+\nu x\partial_x)\varphi_t=
\nu\varphi_t'(1)\varphi_t\), the extra log derivative has zero
characteristic derivative, and the radial formulas multiply
\(B,K,c,F,H_b\) by the common phase speed after composition.
Differentiating at the identity for a signed step yields
\[
 (\delta\theta,h)\mapsto
 \left(\delta\theta-\frac{h(\rho)}{\nu\rho},
           \frac{h(\rho x)-x h(\rho)}{\rho}\right).
\]
On \(u=h'-h'(0)\) the second map is \(u\mapsto u(\rho x)\), of norm
at most \(\rho\) in the maximum norm of derivatives of orders 1 to
\(i\). This is an equivalent norm because \(u(0)=0\) and
\(h'(0)=-\int_0^1u\).

Quotienting \(P_*\) by its simple phase eigenline removes just that
line, as seen by taking its invariant Riesz complement. The kernel of
\(\mathcal Q\) contributes a simple neutral tangent and the quotient
contributes the two simple expanding directions with multipliers
\(\rho^{-1},\mu\). Indeed split the kernel using the stated right
inverse, invert the triangular blocks off their spectra, and apply
contour projections to the diagonal. The radius on the stable summand
is below \(\beta=.925\). This decomposition agrees at the two
regularities, since resolvents on common contours agree by uniqueness.

## 6. A physical graph using the actual family direction

### The graph in the core

Write \(A_\theta=D\mathcal F(z_\theta)\). Near zero its three simple
outer values are constant. Indeed the two linearized segments of the
signed period interchange as above, using commutation of \(\mathcal S\)
with (2). Projections thus vary analytically near zero by resolvent
integration, and commute with the inclusion \(X^2\subset X^1\).
Let \(S_\theta,C_\theta\) denote stable and complementary projections.
For \(b\in S_\theta X^i\) small set
\(H_\theta(\xi)=\mathcal F(z_\theta+\xi)-z_\theta-A_\theta\xi\).
In the norm \(\sup_n\alpha^{-n}\|\xi_n\|\), \(\alpha=.95\), solve
\[
 \xi_n=A_\theta^n b+
 \sum_{j<n}A_\theta^{n-1-j}S_\theta H_\theta(\xi_j)
 -\sum_{j\ge n} A_\theta^{n-1-j}C_\theta H_\theta(\xi_j).           \tag{6}
\]
Negative powers are only on the three complementary lines.
Stable powers are bounded by \(C\beta^n\) by the resolvent circle,
and complementary inverse powers are uniformly bounded. The two
series define bounded operators in the indicated norm by geometric
summation. These bounds persist for small complex phase changes by
continuity on the stable contour and analyticity of the constant
simple eigenvalues. The pointwise remainder has uniform quadratic
bounds and is analytic on the sequence ball by its uniformly convergent
Taylor series. After identifying stable spaces by nearby projections,
the implicit function theorem gives an analytic solution for
\((\theta,b)\) near zero. Its recurrence is the true orbit from
\(z_\theta+\xi_0\). The derivative of this parametrization at zero is
\(z'_0\delta\theta+\delta b\), so its image \(\mathcal W_i\) is a
graph over the stable and central variables of codimension two.

The graph captures every orbit starting sufficiently close to \(z_0\)
that stays in a sufficiently thin tube of the **whole** fixed curve.
To prove this, compare with the graph point having the same stable
and central projections at zero. In a maximum product norm the
stable and central linear action has norm at most one, using
\(\sup_n\alpha^{-n}\|A_0^n b\|\) on the stable part. On the two real
expanding coordinates take the maximum absolute coefficient.
Choose a small ball where the nonlinear derivative differs from
\(A_0\) by at most \(\varepsilon\) with
\(1+\varepsilon<\rho^{-1}-\varepsilon\). The difference then stays
in the cone where the expanding norm dominates and grows there by
at least \(\rho^{-1}-\varepsilon\). For a nonzero difference stop
at its first crossing of a small fixed size \(d\). The overshoot
is at most \((\|A_0\|+\varepsilon)d\). Choose \(d\) small enough
for this comparison, then the initial neighbourhood so the graph
orbit remains within \(d/10\) of \(z_0\) by (6). At crossing the
expanding component relative to \(z_0\) is at least \(9d/10\).
Any curve point within \(d/4\) would have phase \(O(d)\) by its
central component and separation away from phase zero. Its expanding
component is \(O(d^2)\), a contradiction for small \(d\).

Consequently \(\mathcal W_2\subset\mathcal W_1\) locally. The preimage
of \(\mathcal W_1\) in \(X^2\) is itself a graph over the same strong
stable and central space, since the two expanding vectors are common
to both spaces. Inclusion and uniqueness in the implicit function
theorem prove equality of germs.

### Launch and the collar

Fix a sufficiently short physical collar \([0,1+d]\). Work on the
\(C^2\) section \(w(0)=0,\ w'(0)=f'(0)\). On its tangent use the
bounded functional \(\ell_s=\Lambda\mathcal J/\eta\) after restriction
to the core. By (5), \(\ell_s Z=1\). Write \(w=f+h+uZ\) with
\(\ell_s h=0\). Launch with a candidate generator of radius \(r\)
near one by the simple rule
\[
 \mathcal L_{\rm in}(w,r)=(U_0,r w(rY_0)).
\]
It is \(C^1\) from \(C^2\times\mathbb R\) into \(X^1\) by the chain
rule and continuity of composition, and continuous into \(X^2\).
No analyticity of the physical unstable vector is required. At the
base the \(r\) derivative projects under \(\mathcal Q\) to the ray
class \([b_*]\). The \(u\) derivative has nonzero growing coefficient
by (5). On the expanding subspace \(\mathcal Q\) is an isomorphism
onto the two quotient expanding lines, since the kernel has neither.
These two columns therefore span the normal space. Solve
\(\mathcal L_{\rm in}(f+h+uZ,r)\in\mathcal W_1\) for \(r,u\) by the
implicit function theorem. This gives a unique \(C^1\) graph \(u(h)\)
with \(Du(0)=0\) by the growing coefficient, and the launched states
also belong to \(\mathcal W_2\) by compatibility.

To prove convergence on the **same collar**, choose \(d_0>0\) small
so that \(Y_0(-d_0)<1+d<Y_0(-d_0/\rho)\), inside the analytic
continuation. The launch thus extends to \([-d_0,1]\) for all
sufficiently close \(r\). Use (2) there with its normalization still on
the core. Over one slab the solution extends to
\([-d_0 e^{\nu t},1]\) through \(L\) and a little beyond. The mild
formula has all earlier feet in the earlier domains, and every radial
integration is inward. Identifying the intervals by affine rescaling
gives the same short-time contraction as in §1, uniformly for these
lengths. Restriction at time \(L\) gives an analytic map on the fixed
extended interval. The larger interval at output covers the full
physical collar, with strict margin even for small time and unit changes.

Here a one-step contraction suffices. For a \(C^2\) variation zero
on the core use the maximum norm of its second derivatives. Lower
derivatives cost \(O(d_0)\) in that norm. The linearized system on
the collar has direct diagonal terms \(0,2F-c\), with all remaining
terms bounded from \(C^2\) to \(C^3\), uniformly as the collar
shrinks. Indeed every exterior \(\delta J=J\delta U\) or \(\delta j\)
in the remaining terms is integrated at least once, the variation of
core constants is zero, and \(Y\) is bounded away from zero there.
The extra derivative and vanishing core jets make those terms
\(O(d_0)\) in the second derivative norm. Their net effect on the
endpoint is \(O(d_0)\) by variation of constants over the bounded slab.
The diagonal return consists of smooth weighted dilations. Its weights
at zero have moduli \(1,q_0\), since (2) and periodicity of \(J(0)\)
give \(\int_0^L F(t,0)\,dt=T-\nu L\). The product rule gives norm at
most \(\max(1,q_0)\rho^2+O(d_0)<\beta\) on zero-core variations.

Split the signed errors from the limiting \(z_\theta\) by extending
the core error via the degree-two Taylor jet at zero and calling
the remaining zero-core part \(e_n\). The extension is bounded.
By continuity of the derivative, a fixed \(\beta'<\alpha\) bounds
the zero-core derivative in a small tube. Subtracting first with
the same core and then with the core error removed gives
\(\|e_{n+1}\|\le\beta'\|e_n\|+C\|\xi_n\|\).
Equation (6) and geometric summation keep the orbit in this tube
and give \(O(\alpha^n)\) convergence on the extended interval.

From the signed state at \((n-1)L\) the next turn occurs after
\(L-\theta+O(\alpha^{n-1})\) by the simple central zero. There
are no intervening zeros by the two-turn hypothesis, monotonicity
in small turn windows and uniform closeness on the intervening
compact pieces, including neighbouring windows across the cuts.
The signed physical slope is restored by \(w(y)\mapsto l w(ly)\)
with \(l=\sqrt{f'(0)/w'(0)}=1+O(\alpha^{n-1})\) at this event.
The resulting profiles converge in \(C^2\) on the original collar.
For this estimate compose the error with uniformly bounded inverse
radius maps and estimate changes of argument only on the smooth
limit. In detail if \(Y=Y_*+e\) then
\(Y^{-1}=Y_*^{-1}\circ({\rm id}-e\circ Y^{-1})\) on the common
output interval. Uniform inverse derivative bounds through order
three and the smooth reference give an \(O(\|e\|_{C^3})\) inverse
error there.

### The converse for physical returns

Suppose all successive signed slope profiles \(w_n\) stay within
\(\delta\) of \(f\) on the \(C^2\) collar. Let \(B_n(y)\) denote the
backward physical ray foot in the preceding slope unit from radius
\(y\) in the next slope unit. Launching each step with \(r=1\)
gives by the slab and inverse estimates just proved
\[
 B_n=Y_0\circ D_\rho^{\rm arg}\circ Y_0^{-1}+O(\delta)
 \quad\text{in }C^3,\qquad D_\rho^{\rm arg}(x)=\rho x .
\]
Indeed the output inverse radius at the slope-adjusted argument
is followed by the backward dilation and the initial \(Y_0\).
Time and slope corrections are \(O(\delta)\). The strict collar
margins apply at every step. The reference foot fixes 1 with
derivative \(\rho\), so these maps contract a common small interval
about 1 into itself. On sequences in that interval the contraction
\((r_n)\mapsto(B_n(r_{n+1}))\) yields a consistent common generator,
\(r_n=1+O(\delta)\). In particular
\[
 p_n(x)=Y_0^{-1}(B_n(r_{n+1}Y_0(x))/r_n)
       =\rho x+O(\delta)\quad\text{in } C^3,\qquad p_n(0)=0.
\]
Now launch at \(r_0\) and continue these labels without resetting
them. At turn \(n\) let \(\varphi_n(x)\) be the current label of
normalized radius \(Y_0(x)\) on the common ray. It fixes both
endpoints and \(\varphi_0={\rm id}\). Transport to the next turn
and the terminal axis label 1 give
\[
 \varphi_{n+1}(x)=
 \frac{\varphi_n(p_n(x))}{\varphi_n(p_n(1))},\qquad
 \Delta\tau_n=-\nu^{-1}\log\varphi_n(p_n(1)).
\]
The finite-slab argument justifies this step whenever the labels
are close to identity. For \(u_n=\log(\varphi_n'/\varphi_n'(0))\)
the recurrence is \(u_{n+1}=u_n\circ p_n+\log(p_n'/p_n'(0))\).
In the maximum norm of first and second derivatives on functions
vanishing at zero, composition has norm \(\le\rho+O(\delta)\) by
the chain rule, and the additive term has norm \(O(\delta)\).
Hence \(u_n=O(\delta)\) uniformly. Integrating the normalized
exponential gives \(\varphi_n={\rm id}+O(\delta)\) in \(C^3\).
Thus \(Y=Y_0\circ\varphi_n^{-1}\) and the signed \(j=r_nw_n(r_nY)\)
give a close state at every turn and \(\Delta\tau_n=L+O(\delta)\),
closing the induction.

The continuous optical path stays in an \(O(\delta)\) tube of the
whole reference curve by uniform slab bounds. Signed sampling at
multiples of \(L\) keeps that tube since reversal preserves the
curve. This argument permits accumulated phase drift. The converse
after (6) forces membership in the core graph, and uniqueness of
the two launch parameters gives exactly the physical graph above.
This is a statement about local retention and convergence. It does
not identify a global boundary between outcomes.

## 7. One real family up to the first quantitative reset

Return to (1) and use the prescribed physical ray, with no adjustment
to the radius and no conditioning on a central event. Take only §§1–4
as input. By the spectral radius bound and the decomposition in §4,
\[
 \|A^j\|_{H\to H}\le C\mu^j,\qquad
 \|A^j|_{\ker\Lambda}\|_{H\to H}\le C80^j.
\]
Indeed the complementary radius is strictly below 80, and the
remaining block is simple. Equation (3) gives
\[
 A^j=W^j+\sum_{l<j}A^{j-1-l}\mathcal K W^l .
\]
Each summand with \(\mathcal K\) maps \(C^0\) through \(C^1\) and
then through \(H\). Since \(\|W\|_{C^0\to C^0}=q_0<1\), summation
gives \(\|A^j\|_{C^0\to C^0}\le C\mu^j\). Also \(v\) is smooth
by (3) and the Neumann series for \((\mu-W)^{-1}\) on each \(C^i\).

For a smooth input perturbation \(F_0=\mathcal J(w(0)-f)\) put
\(h=\|F_0\|_\infty,\ D_f=\|F_0'\|_\infty\). At clock \(T\) let
\(F_+=\mathcal J(-w(T)-f)\). For sufficiently small \(h\), independently
of \(D_f\), and a fixed \(d\in(q_0\rho,1)\), the following hold.
\[
 \|F_+\|_\infty\le Ch,\qquad
 \|F_+'\|_\infty\le dD_f+Ch,\qquad
 \|F_+-AF_0\|_\infty\le Ch(h+D_f).                               \tag{7}
\]
For existence use (2) on the core with fixed initial \(U_0\).
Its \(C^0\) tube persists on the base slab and a short extension,
and the clock reaches \(T\) there by continuity and positivity of
\(c\). Higher regularities propagate as in §1. With \(z=w-w_*\)
at the **same** \(s\), and \(\Delta\) denoting differences from
the reference, subtract (1) to obtain
\[
 (\partial_s+(y-b)\partial_y)z=(2b_y-1)z+
       \Delta b\,w_{*,y}+2\Delta b_y w_*+\Delta R .
\]
The last three terms have \(C^1\) norm \(O(\|z\|_\infty)\).
Grönwall along the true characteristics and then one differentiation
give \(\|z\|_\infty\le Ch,\ \|z_y\|_\infty\le C(h+D_f)\)
uniformly on the slab. Moving the velocity perturbation to the right
of the background equation costs \(\Delta b\,z_y\). All other terms
left after subtracting the linearized equation are \(O(h^2)\) in
sup norm by §1. The bounded linear evolution gives the last part of (7).

The true backward foot \(\phi\) satisfies
\(\Phi=Y_0^{-1}\circ\phi\circ Y_0=\rho\,{\rm id}+O(h)\) in \(C^2\).
Indeed the velocity differs by \(O(h)\) in \(C^2\), so subtract the
flow equations and their first two spatial variational equations.
In comparing evaluations of second derivatives at different points,
use the Lipschitz bound of the **smooth base** second derivative.
The homogeneous multiplier is \(e^T\phi'^2\) because
\(\phi'=\exp\int_0^T(b_y-1)\,ds\) along the ray. Including reflection
and conjugation, the homogeneous term is exactly
\(-e^T(\Phi')^2F_0(\Phi)\). Its derivative costs
\((q_0\rho+O(h))D_f+Ch\). The integrated remaining source costs
\(Ch\) in \(C^1\) by the same flow bounds. Shrinking \(h\) proves (7).
These are estimates on actual smooth solutions. No differentiability
of the nonlinear flow in the uniform norm is invoked.

At \(s=jT\) use \(F_j=\mathcal J((-1)^j w(jT)-f)\) and
\(t_j=\eta p\mu^j\), \(p>0\). The initial input is exactly
\(p\mathcal J Z\), since the taper starts outside the core. Scalar
reversal commutes with the evolution, so (7) applies at every step
with the same constants. There is a fixed \(\varepsilon>0\) such that
for every \(j\) with \(t_j\le\varepsilon\),
\[
 \|F_j\|_{C^1}\le C t_j,\qquad
 \|F_j-t_j v\|_\infty\le C\{t_j^2+t_j(80/\mu)^j\}.                \tag{8}
\]
To check the quantifiers, let \(M\) exceed twice a uniform bound
for \(\|A^jF_0\|_\infty/t_j\). Under \(\|F_l\|_\infty\le Mt_l\)
for \(l<j\), geometric summation of the slope row gives
\(\|F_l'\|_\infty\le C_M t_l\) through \(j\), since the initial
slope is \(O(p)\). Subtract the linear iterates using the sup power
bound. This costs at most
\[
 C'_M\sum_{l<j}\mu^{j-1-l}t_l^2
 \le C'_M t_j^2/[\mu(\mu-1)] .
\]
Choose \(\varepsilon\) only now, so that \(M\varepsilon\) is inside
the range of (7) and this cost is at most \(Mt_j/2\). This closes
the induction. The remaining linear transient is
\(pA^j(\mathcal J Z-\eta v)\), whose input lies in \(\ker\Lambda\)
by (5). The complementary bound proves (8). On each such slab the
boundary fields \(q,Q,k\) are \(n(1),w(1),G(1)-1\) respectively.
With the appropriate signs on \(q,Q\), their errors at the matched
radius clock are \(O(t_j)\) throughout, by (1) and the slab estimate.

Finally let the positive polygonal weight be \(q_w\), let \(Q_2\)
be the fixed quadratic coefficient, and \(V=\mathcal J^{-1}v\).
The weighted sup norm is equivalent to the ordinary one since
\(\min q_w>0\). Thus (8) gives the actual starting estimate
\[
 t_i^{-2}\|(-1)^iw(iT)-f-t_i V-t_i^2 Q_2\|_{q_w}
 \le C_1+C_2(80/\mu)^i/t_i .
\]
The constants here are independent of the later choice of entry
offset. For \(t_n\in[u_*,\mu u_*]\), choose the offset \(k\) large
and fixed so \(i=n-k\) lies in this small range, and impose any
further fixed smallness needed in [entry](entry.md#from-one-real-trajectory-to-the-two-launches)
before increasing \(n\). Since \(t_i\ge u_*\mu^{-k}>0\), the transient
tends uniformly to zero. This explains why even a large quadratic
constant can be used as the initial allowance in the subsequent
rescaled comparison. It gives no explicit onset in \(p\).
