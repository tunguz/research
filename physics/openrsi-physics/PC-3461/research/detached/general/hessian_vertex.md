# Strict local maxima of the Kerr comparison on attached families

Use the [slope comparison](structural_slope.md) for ordered negative-Λ
profiles. Normalize the inward slopes to \((a,1-a)\), write
\(h=1-a\), and let \(\ell\) denote the volume length. Consider
\[
 F_\gamma=\frac23(\log K-\gamma\log K_{\rm aff}),\qquad
 K_{\rm aff}=8m(m^2-q^2)(1-2m)((1-m)^2-q^2),\quad
 m=\frac{2\ell-1}{6\ell},\quad q=\frac{2a-1}{2\ell}.
\]
The proposed rule that the two-dimensional curvature test must
fail at every interior stationary point is **false**.

**Theorem.** For every fixed \(1<\gamma<2\) and every sufficiently
large finite order \(n\), there is a non-affine match with
\(0<K<32/729\), \(0<a<1/2\), negative left sign and regular local
coordinates \((\ell,h)\), at which
\[
                   dF_\gamma=0,\qquad D^2 F_\gamma\prec0 .
\]
It lies on the component reaching Kerr. Reflection gives a second
maximum at the opposite slope ratio. For \(\gamma=\sqrt2\), in
terms of the [exterior slope](../../../TAIL_EXTERIORS.md)
\(\beta_{n-2}\), the maxima with the small slope on the left satisfy
\[
 \boxed{\quad K\beta_{n-2}^2\longrightarrow\frac1{64},\qquad
 a\beta_{n-2}^2\longrightarrow\frac3{8\sqrt2},\qquad
 K_{\rm aff}/K\longrightarrow 1+\sqrt2.\quad}                  \tag{1}
\]
These statements concern the maxima constructed here. A fixed
smooth additive function of \(h\) extending to the ends does not
remove these maxima for all large orders. Section 4 classifies
stationary points in the joint limit at the three vertices.

The proof uses the existing long-interval and small-axis estimates.
It gives a counterexample to this **strategy** for connectivity,
with no new detached components. There is no explicit onset order.
[Symbolic checks](hessian_vertex.py) accompany the written proof.
An independent [interval certificate](hessian_census.md) proves a
strict maximum at order four without identifying its component.

## 1. The scale at which both terms matter

Use the exact profiles of [the vertex construction](../../../TAIL_EXTERIORS.md#2-restoring-a-regular-first-axis).
The vertex type is \(\alpha=0,1,2\), the outgoing order is
\(k=n-\alpha\), and
\[
 K=\Omega_\alpha^2\epsilon^2(1-\rho^2),\qquad
 (\Omega_0,\Omega_1,\Omega_2)=(1/2,1,1/2),\quad -1<\rho<1.
\]
Put \(N=k+1\), \(E_K=\exp(-N d(K))\), \(E=E_0\), where
\[
 d(K)=\frac{2\pi\sqrt{3M-1}}{\sqrt{25-35M}},
 \qquad K=8M^3(1-M)^2(1-2M),\quad M\in(1/3,1/2].
\]
Thus \(d(0)=2\pi/\sqrt{15}\). The constant \(B_*>0\) is
\(\lim_{k\to\infty}\beta_k E\). Throughout, \(n\to\infty\)
and \(\epsilon\to0\). The
[incoming scale formula (8)](../../../TAIL_EXTERIORS.md#the-incoming-scale)
gives
\[
 \frac{a}{1-a}=\epsilon E_K B_*^{-1}(1+o(1)).                 \tag{2}
\]
The relative error tends to zero with two derivatives in
\(D=\epsilon\partial_\epsilon,\partial_\rho\), before differentiating
the explicit factors.

We will prove the joint expansion
\[
 \boxed{\displaystyle
 K_{\rm aff}=K+\frac{a}{32}P_\alpha(\rho)
                +o(K+aP_\alpha),\qquad
 (P_0,P_1,P_2)=(1+\rho,2+2\rho,3+\rho).}                       \tag{3}
\]
The error has the same absolute bound after applying either
\(D\) or \(W=(1-\rho^2)\partial_\rho\) once. On compact
subsets of \(0<\epsilon/E<\infty,\ -1<\rho<1\) it is
\(o(E^2)\) through two derivatives in those scaled coordinates.
In particular the term \(K\) in (3) must be retained when
\(\epsilon\asymp E\). At fixed order with \(\epsilon\to0\)
the earlier small-slope argument could discard it.

### The outgoing endpoint derivative

Here are details of the uniformity needed in (3). Use section
coordinates \((z,j,H,K)\) at \(L=s_0\) as in the
[outgoing test](../../../TAIL_ZERO.md#the-outgoing-analytic-equation).
We use \(H\) for the second small section coordinate to avoid
confusion with the slope \(h\). Before imposing the incoming graph,
the outgoing match is
\[
 \Phi(z,j,H,K)+E_K c_k(z,j,H,K)=0,\qquad
 k_R=e^{N d(K)}B_k(z,j,H,K)
\]
in the gauge \(\sqrt{Q_{\rm sec}}=1\).
The [transversality and transfer result](../../../TAIL_EXTERIORS.md#1-matching-from-the-limiting-connection)
gives \(\Phi_z\ne0\) at the reference point, and positive units
bounded above and away from zero with bounded derivatives of
every fixed order on a smaller box. Thus solve
\(z=z_k(j,H,K)\) on that box. Derivatives of \(E_K\) there
cost fixed powers of \(N\) times an exponentially small quantity,
so all fixed orders of derivatives of \(z_k\) are bounded.
The root is transverse also after imposing the incoming graph,
since its \(z\)-derivatives of the two small coordinates tend
to zero. The incoming inverse and uniqueness of the outgoing
phase solution give a smooth local matching surface with
coordinates \((\epsilon,\rho)\). Equivalently, the two regular
section surfaces intersect transversely. This also follows from
the section inverse in [the vertex graph proof](../../../TAIL_ZERO.md#the-incoming-graph).
All the points used below have \(K>0\).

In unit inward right-axis jets \(p_R,D_R\), define the smooth
remainder
\[
 Z_R=U_R-2\log K=-\log(4p_R D_R^2),\qquad U=\log(G^2P).
\]
As a function on the **outgoing** matching graph, it satisfies
\[
 \partial_j Z_R=E_K b_{1,k},\qquad
 \partial_H Z_R=E_K b_{2,k},\qquad
 \partial_K Z_R=16+o(1)                                      \tag{4}
\]
at the limiting data. The coefficients \(b_{i,k}\) and the
ordinary derivatives of \(Z_R\) are bounded through every fixed
order on a smaller box. Two different arguments give these facts.

* For \(j,H\) at fixed \(K\), apply the
  [first-variation flux](../../../ADS_VARIATION.md#pointwise-first-variation)
  just from the section to the right axis. It is conserved and
  equals \(k_R\,\delta U_R\) at the axis. At the section its
  value is a bounded smooth linear expression in the variations
  of the regular data, with \(\sqrt{Q_{\rm sec}}=1\).
  The fixed-section evaluation is legitimate by the shift
  invariance of that flux. These data are analytic through
  \(K=0\) on the section, where \(G,L>0\), and their derivatives
  along the graph are bounded by the implicit equation above.
  Dividing by \(k_R\) proves the first two identities with the
  indicated derivative bounds. There is no need for a rate of
  convergence of the individual right jets here.
* For the \(K\) derivative, the right jets converge with derivatives
  to the jets of the affine double end. Indeed the long passage
  with prescribed terminal velocity has terminal state converging
  to the fixed affine terminal state at that \(K\), by
  [the contraction and end limit](../../../TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n).
  The terminal signed radius tends to zero. The bounded
  [holomorphic phase-time estimates](../../../TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme)
  extend through zero by the
  [regular terminal chart](../../../TAIL_ZERO.md#regular-end-surface-near-the-double-end)
  and [one-sided test](../../../TAIL_ZERO.md#analytic-one-sided-test-on-a-face).
  In particular the terminal state and signed radius, after
  solving the bounded phase correction, have bounded derivatives
  of every fixed order on smaller boxes. The inverse end map is
  analytic there, with limiting \((p_R,D_R)=(1/4,1/2)\) at zero.
  Uniform convergence in value and the higher derivative bounds
  give derivative convergence by finite differences, one-sided at
  zero. For the [affine double end](../../../ADS_ENDPOINTS.md),
  \[
     Z_d=2\log[(1-2M)(1-M)]-2\log K=-2\log[8M^3(1-M)].
  \]
  Since \(M'(0)=-2\), this gives \(Z_d'(0)=16\), proving (4).

### Recovering the length

Use \(V=D-\rho\partial_\rho\), as in
[the two-end first law](structural_slope.md#the-other-end-of-the-slope-range).
The [incoming passage](../../../ADS_PASSAGE.md#4-the-passage-estimate)
gives \(j=c_j(z)\epsilon\rho+o(\epsilon)\),
\(H=O(\epsilon^\kappa)\) with \(\kappa>1\).
After solving for \(z\), it tends to its constant reference value
with derivatives, hence \(Vj=o(\epsilon)\) and
\(VH=o(\epsilon)\). Also \(VK=2\Omega_\alpha^2\epsilon^2\).
Removing the explicit left factors as in (12) of the slope
comparison gives \(VZ_L=o(1)\). All these estimates hold with
any fixed number of further \(D,\partial_\rho\) derivatives.
This uses the complex extensions in the passage proof and the
[weighted derivative bounds](../../../TAIL_EXTERIORS.md#2-restoring-a-regular-first-axis)
for the incoming jets, including the active jet via the analytic
inverse at the incoming cut.

The exact identity (13) of the slope comparison is
\[
 \tfrac43(\ell-2+3a)=aP_\alpha
      +(1-\rho^2)\big[a VZ_L+(1-a)VZ_R\big] .
\]
Substitute (4). The terms from \(j,H\) are
\((1-\rho^2)E_K o(\epsilon)\), and the term from \(K\) is
\((32+o(1))K\). Thus
\[
 \ell-2+3a=\tfrac34 a P_\alpha+24K+o(K+aP_\alpha).           \tag{5}
\]
For the error with one derivative, note that
\((1-\rho^2)/P_\alpha\) and \(WP_\alpha/P_\alpha\) are bounded
even on the A side. Differentiating \(E_K\) in either weighted
direction costs at most \(O(NK)E_K\), and
\(NK aP_\alpha/(K+aP_\alpha)\le N aP_\alpha=o(1)\).
The coefficient \(\partial_K Z_R\) tends to 16 with vanishing
weighted derivatives by the ordinary derivative bounds and
the shrinking section data. For compact scaled variables,
\(NK=O(NE^2)\), so the same reasoning works twice and
\(E_K/E\to1\) in \(C^2\).

Finally \(m+q=(\ell-2+3a)/(3\ell)\) and the product of the
remaining factors of \(K_{\rm aff}\) tends to \(1/4\) at
\((m,q)=(1/4,-1/4)\). This proves (3) with the claimed derivatives.

## 2. A strict maximum in the scaled variables

Take \(\alpha=2\). Use the independent local coordinates
\[
 u=\log w,\qquad w=\sqrt K/E,\qquad
 t=\epsilon/E=2w/\sqrt{1-\rho^2}.
\]
Here \(u,\rho\) are the coordinates and \(t\) is auxiliary.
On their compact sets (2)–(3) give
\[
 \frac{a}{E^2}\longrightarrow \frac{t}{B_*},\qquad
 \frac{K_{\rm aff}}{E^2}\longrightarrow w^2+b(\rho)w,
 \qquad b(\rho)=\frac{3+\rho}{16 B_*\sqrt{1-\rho^2}} .
\]
Consequently, in \(C^2\),
\[
 F_\gamma-\tfrac43(1-\gamma)\log E\longrightarrow
 f(u,\rho)=\tfrac23\left[(2-\gamma)u-
                       \gamma\log(e^u+b(\rho))\right].          \tag{6}
\]
The derivative of \(b\) has the sign of \(1+3\rho\), so the only
critical point of \(f\) is
\[
   \rho_*=-1/3,\qquad
   w_* =\frac{2-\gamma}{2(\gamma-1)}\, b(-1/3),
   \qquad b(-1/3)=\frac{\sqrt2}{8B_*}.
\]
It is strictly maximal in both directions. The Hessian at that point is
\[
 \boxed{\displaystyle
  D^2 f=
    \begin{pmatrix}
       -4(\gamma-1)(2-\gamma)/(3\gamma)&0\\
       0&-27(\gamma-1)/16
    \end{pmatrix}.}                                             \tag{7}
\]
Indeed \(b''/b=81/64\) at its minimum and the mixed derivative
vanishes there. Choose a small closed disk around the point
where the Hessian remains strictly negative definite and the
boundary values are below the central value. By (6) the same
is true at every sufficiently large finite order. Maximizing
on that disk gives an interior stationary point with negative
definite Hessian. Strict concavity gives uniqueness in the disk,
and the maximizers converge to the displayed point.

For \(\gamma=\sqrt2\), we have
\(w_*=1/(8B_*),\ t_*=3/(8\sqrt2 B_*)\). Using
\(E\beta_{n-2}\to B_*\) proves (1). In particular the angular
constant is small but **strictly positive** at every example.
The joint limit here differs from sending \(K\) to zero at a
fixed order.

## 3. The intrinsic curvature test and attachment

The two directions of the test remain independent. Indeed by
(2) and (5) in coordinates \((t,\rho)\),
\[
 \frac{a}{E^2}\to\frac{t}{B_*},\qquad
 \frac{\ell-2}{E^2}\to6t^2(1-\rho^2)+\frac{3t}{4B_*}(\rho-1).
\]
The first limit has strictly positive \(t\)-derivative and
zero \(\rho\)-derivative. The second has \(\rho\)-derivative
\(-12t^2\rho+3t/(4B_*)>0\) at \(\rho_*\). Thus
\((\ell,h)\) are regular coordinates at the exact maxima for all
large orders. At a stationary point Hessians in these two charts
are congruent. In particular the matrix on the left of
[the two-direction test](structural_slope.md#2-curvature-from-one-bounded-field),
with the right side of (6) there subtracted, is **positive definite**.
This proves strict passage of that very test, including its mixed entry.

Moreover \(\log((1-a)/a)-(n+1)d(K)\to+\infty\) at these points
by (2) and \(\epsilon\to0\). The
[fixed-level attachment result](../../../TAIL_EXTERIORS.md#4-membership-in-the-links-and-absence-of-gaps)
places them on the known links to the affine resonances. The left
sign is negative by the [order and sign table](../../../SLOPE_ARCS.md#1-branches-and-transitions)
or the positive second warp derivative on the type-two incoming
side. Finally, any fixed \(C^2\) function of \(h\) smooth up to
\(h=1\) contributes only a constant to the limit (6), by
\(1-h=a=O(E^2)\) with two derivatives. This includes the bounded
quadratic tilt term in the original test.

## 4. Which other stationary points can escape through the vertices?

This statement concerns \(F_\gamma\) itself. For \(n\to\infty\)
and \(\epsilon\to0\) jointly, every sequence of stationary points
in these charts, with the smaller slope on the left, is eventually
the branch in Section 2 if \(1<\gamma<2\). For \(\gamma>2\)
there is **no such sequence**. The case \(\gamma=2\) is left open.

In fact put \(R=32K/(aP_\alpha)>0\). With \(W\) as in Section 1,
the derivative bounds of (2)–(3) give
\[
 \begin{aligned}
 \tfrac32 D F_\gamma
    &=2-\gamma\frac{2R+1}{R+1}+o(1),\\
 \tfrac32 W F_\gamma
    &=-2\rho-\gamma\frac{-2\rho R+ WP_\alpha/P_\alpha}{R+1}+o(1).
 \end{aligned}                                                    \tag{8}
\]
For example the \(NK\) term in \(D\log a\) is divided by
\(R+1\), so it tends to zero by the estimate following (5).
The first equation excludes \(\gamma>2\). In the other case
stationarity implies
\[
 R\to\frac{2-\gamma}{2(\gamma-1)},\qquad
 \rho+\frac{WP_\alpha}{P_\alpha}\to0 .
\]
The latter expression is identically one for types zero and one,
and \((1+3\rho)/(3+\rho)\) for type two. Thus \(\rho\to-1/3\).
Now \(K=O(a)\) implies \(NK\to0\) and \(E_K/E\to1\).
The limit of \(R\) gives exactly \(w\to w_*\).
Uniqueness in the disk proves the assertion.

The [coverage theorem](../../../TAIL_EXTERIORS.md#2-restoring-a-regular-first-axis)
puts all sequences with \(K\to0,\ n\to\infty\) and
\(\log((1-a)/a)-(n+1)d(K)\to+\infty\) in these charts. Thus
(8) excludes any further such stationary sequences, with the
analogous statement at the reflected end. It does not address
bounded offsets, the rest of the interior, or the global
topology of the low-order sheets.
