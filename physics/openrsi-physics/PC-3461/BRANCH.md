# PC-3461 · A candidate non-affine branch at negative cosmological constant

**Research note for independent review · 12 December 2026.** The argument below gives a local family of solutions to the vacuum horizon equations with smooth spherical cross-section. If correct, it disproves the affine-\(\Gamma\) rigidity proposal in the [Commons entry](https://openrsi.foundation/openrsi-physics/#commons/p/PC-3461) and answers its question about additional solutions. The full classification, global black-hole exterior problem and formal verification are separate questions. No claim of priority is made.

**Main point.** A coefficient in a weighted differential identity changes sign at a particular homogeneous horizon. Normalize the amplitude of the third derivative, then solve the scalar compatibility condition by varying the central value of \(\Gamma\). This removes the zero mode at the homogeneous solution. The resulting nonlinear construction has a free small real parameter and needs no numerical shooting.

## 1. The reduced system and the special value

Write \(G=\Gamma\) and let \(x\) be the orbit volume coordinate on \([-1,1]\). Use the conventions of [Lucietti, equations (1)–(9)](https://arxiv.org/html/1808.02727). We construct solutions of

\[
(Q^3 G'''/G)'=10\Lambda Q^2 G'',\qquad Q''=-2C^2-6\Lambda G,
\qquad Q(-1)=Q(1)=0.
\tag{1}
\]

We require \(G>0\) on the closed interval and \(Q>0\) inside, with simple zeros at the ends. For \(W=G'''/G\), the first equation is \(QW'+3Q'W=10\Lambda G''\) in the interior. Differentiate once, use the second equation and multiply by \(Q^3\). This gives

\[
(Q^4W')'=(6C^2+28\Lambda G)Q^3 W.
\tag{2}
\]

For smooth endpoint data, integration against \(W\) gives

\[
\int_{-1}^1 Q^4(W')^2\,dx+\int_{-1}^1(6C^2+28\Lambda G)Q^3 W^2\,dx=0.
\]

Strict positivity of the coefficient forces \(W=0\) and then \(G''=0\) when \(\Lambda\ne0\). In particular this handles the positive-\(\Lambda\) case of (1) under the stated regularity. For the rest of the note take **\(C^2=1,\ \Lambda=-1\)**. At

\[
G_*=\frac{3}{14},\qquad Q_*=\frac5{14}(1-x^2)
\]

the coefficient vanishes identically. The constant mode of (2) can now enter. We must also restore the integration constant lost in passing from (1) to (2).

## 2. A nonlinear branch on the entire closed interval

Use the real Banach space \(X=C([-1,1])\) with the uniform norm. Put \(W=\epsilon w\), and select a family with \(w(0)=1,\ G'(0)=0\). Treat \(G,w\in X\) and \(m\in\mathbb R\) as the unknowns. For each \(G\) near \(G_*\), let \(Q\) solve \(Q''=-2+6G,\ Q(\pm1)=0\). This is a bounded affine construction into \(C^2\), and \(Q/(1-x^2)\) remains uniformly positive by continuity.

Define

\[
R=(6-28G)w,\qquad
\alpha=\frac{\int_{-1}^1Q^3R\,dx}{\int_{-1}^1 Q^3\,dx},\qquad
T(x)=Q(x)^{-4}\int_{-1}^x Q(t)^3(R(t)-\alpha)\,dt .
\]

**Endpoint estimate.** Near \(-1\), set \(b(x)=Q(x)/(1+x)\). Then

\[
T(x)=b(x)^{-4}\int_0^1 s^3 b(-1+s(x+1))^3
      [R(-1+s(x+1))-\alpha]\,ds .
\]

Near \(1\) use \(-\int_x^1\) instead of \(\int_{-1}^x\), legitimate because the centered integral is zero. The corresponding expression uses \(Q/(1-x)\), the argument \(1-s(1-x)\) and a minus sign. Both denominators stay away from zero on their respective half intervals. Factoring out a simple zero is bounded from \(C^{j+1}\) to \(C^j\) on functions vanishing at that endpoint, by integrating the first derivative. Hence \(T\) extends continuously, is continuously Fréchet differentiable as a map of \(G,w\in X\) into \(X\), and preserves \(C^j\) regularity of its inputs. These statements follow from bounded linear integration, multiplication and inversion of functions bounded away from zero.

Set

\[
c=-\frac{\epsilon}{10}\left[Q(0)T(0)+3Q'(0)w(0)\right].
\]

This definition uses no derivative of an unknown continuous function. Solve the following system with values in \(X\times\mathbb R\times X\).

\[
\begin{aligned}
0&=G(x)-m-\tfrac12 c x^2-\tfrac{\epsilon}{2}
        \int_0^x(x-t)^2G(t)w(t)\,dt,\\
0&=\alpha,\\
0&=w(x)-1-\int_0^x T(t)\,dt .
\end{aligned}
\tag{3}
\]

At \((G,w,m,\epsilon)=(G_*,1,G_*,0)\) these equations hold. With \(\langle g\rangle_*=\int Q_*^3g/\int Q_*^3\), the derivative in the three unknowns maps

\[
(g,u,\mu)\longmapsto\left(g-\mu,\ -28\langle g\rangle_*,\ u-Lg\right)
\]

for a bounded linear operator \(L\). Indeed, \(R_*=0\), \(\delta R=-28g\), and the variation of the weight contributes zero. The first component determines \(g\) up to a constant, the second fixes that constant, and the third determines \(u\). This gives a bounded inverse.

The Banach implicit function theorem yields solutions for all sufficiently small real \(\epsilon\). The endpoint estimate and (3) improve regularity at least one derivative at a time, so \(G,w,Q\) are smooth up to both endpoints. The same integral formulas give convergence to the seed in each fixed finite derivative norm as \(\epsilon\to0\).

To check the original system, (3) gives \(G'''=\epsilon Gw,\ w'=T,\ \alpha=0\). Thus (2) holds, and \(QW'+3Q'W+10G''\) has zero derivative in the interior. Its value at zero vanishes by the choice of \(c=G''(0)\). This recovers (1). Since \(w\) is uniformly close to one, **\(G'''\) is nowhere zero for every sufficiently small nonzero \(\epsilon\)**. As a check, \(\partial_\epsilon G|_0=x^3/28\) and \(\partial_\epsilon Q|_0=3(x^5-x)/280\). These follow by differentiating (3) and using the zero weighted mean of the odd cubic.

### Local scope of the construction

One can allow \(a=G'(0)\) as another small real parameter by subtracting \(ax\) from the first residual in (3). The same derivative in the unknowns is invertible. In the fixed normalization of (1), this also gives a way to account for all nearby smooth non-affine ODE solutions. Indeed, integrate (2) from either end. The endpoint estimate above, now applied to \(W\) itself, gives

\[
\|W-W(0)\|_\infty\le M\|6-28G\|_\infty\|W\|_\infty
\]

with \(M\) uniform near the seed. For small enough neighborhoods, \(W(0)=0\) implies \(W\equiv0\), hence \(G\) affine. Otherwise \(W/W(0)\) is uniformly close to one. For \(G\) sufficiently close in \(C^3\), we have small \(\epsilon=W(0)\), small \(a\), and \(m=G(0)\) close to \(G_*\). The integrated equation gives \(\alpha=0\) and (1) fixes \(c\), so the solution satisfies the two-parameter version of (3). Local uniqueness in the implicit function theorem applies. This statement is local in function space and does not remove redundancies under isometry.

## 3. Reconstruction and the equations

Use

\[
P=G(QG'/G)'+2G(C^2+\Lambda G),\qquad
K=GP^2(QP'/P)'+2\Lambda G^2P^2+P^3 .
\]

Equation (1) gives \(K'=0\). At the seed \(P=33/98\), \(K=3267/117649\). Thus \(P>0\) uniformly and \(K>0\) for small \(\epsilon\). Take \(k=\sqrt K,\ \omega'=k/(GP^2),\ \omega(0)=0\). Write \(\eta=d\phi^1+\omega\,d\phi^2\). The proposed horizon pair is

\[
\gamma=\frac GQ\,dx^2+P\eta^2+\frac{Q}{GP}(d\phi^2)^2,
\qquad h=-d\log G+\frac{P}{G}\eta .
\tag{4}
\]

Here \(\det\gamma=1\). The [symbolic calculation](check_horizon.py) differentiates the first integral and constructs the connection and Ricci tensor directly from (4). It reduces all six entries of

\[
\operatorname{Ric}(\gamma)_{ab}-\tfrac12 h_a h_b+
\nabla_{(a}h_{b)}-\Lambda\gamma_{ab}
\]

to zero using (1) and \(k^2=K\). These are rational identities on the open interval. Smoothness extends them to the axes.

The associated five-dimensional near-horizon metric is

\[
g_5=G(2\,dv\,dr-C^2r^2dv^2)+\frac GQ\,dx^2+
P(\eta+r\,dv)^2+\frac{Q}{GP}(d\phi^2)^2 .
\tag{5}
\]

In the Gaussian null coordinate \(\tilde r=Gr\) this has horizon one-form \(h\) and coefficient \(F=-C^2/G+P/G^2=\frac12(|h|^2-\nabla\cdot h)+\Lambda\). The hypersurface \(r=0\) is a degenerate Killing horizon of \(\partial_v\).

## 4. Smooth axes and topology

In the adapted coordinates \(\partial_{\phi^1},\partial_{\phi^2}\) need not separately have period \(2\pi\). For \(I=-1,1\), use subscripts for evaluation at \(x=I\) and choose the torus lattice generated by \(2\pi v_-\) and \(2\pi v_+\), where

\[
v_I=\frac{2G_I\sqrt{P_I}}{|Q'_I|}
       (-\omega_I\partial_{\phi^1}+\partial_{\phi^2}).
\]

These are independent because \(\omega'>0\). Each collapsing field is primitive and has period \(2\pi\). In inward proper distance \(\rho\) at that end,

\[
x-I=\frac{Q'_I}{4G_I}\rho^2+O(\rho^4).
\]

Indeed, in \(t=\sqrt{|x-I|}\), \(d\rho/dt\) is a positive smooth function of \(t^2\). Inverting gives \(x-I\) smooth in \(\rho^2\). Now \(\omega-\omega_I=O(\rho^2)\), so \(\gamma(v_I,v_I)=\rho^2+O(\rho^4)\). The mixed angular term and \(h(v_I)\) are \(O(\rho^2)\), the other circle has positive limiting length and \(h_\rho\) is \(\rho\) times a smooth function of \(\rho^2\). All angular coefficients are smooth functions of \(\rho^2\). In polar Cartesian coordinates this is smooth because \(\rho^2d\theta\) and \(\rho\,d\rho\) are smooth and the leading disk metric is Euclidean. The extra terms in (5) extend by the same argument.

Collapsing the two basis circles at opposite ends gives \(S^3\), as in the usual torus action on the unit sphere of \(\mathbb C^2\). In a primitive angular basis the volume coordinate changes only by a constant scale and a possible shift, preserving non-affinity. Free cyclic actions on the two complex coordinates with weights \(1,a\) modulo \(p\), \(\gcd(a,p)=1\), also give smooth lens-space quotients.

## 5. An intrinsic test against Kerr–AdS

For (4),

\[
|\star_\gamma(h\wedge dh)|=(P/G)^2|\omega'|=|k|/G^3>0 .
\]

In particular the horizon is nonstatic. Define the intrinsic scalar \(\Psi=|\star_\gamma(h\wedge dh)|^{-1/3}\), proportional to \(G\). Put \(A=Q/G\). For any scalar \(\psi(x)\), \(\Delta_\gamma\psi=(A\psi')'\), so the one-form

\[
\mathcal J_\gamma(\psi)=d|\nabla\psi|^2-(\Delta_\gamma\psi)d\psi
                       =A\psi'\psi''\,dx
\tag{6}
\]

vanishes for affine \(\psi\). The Kerr–AdS near-horizon family has affine \(G\) in a volume coordinate, including the constant case [Kunduri and Lucietti, §5.4, after the polynomial lemma](https://arxiv.org/html/0806.2051#S5.SS4). Where its twist is nonzero, (6) must vanish for \(\Psi\). Zero twist already distinguishes it from (4). For the proposed branch \(\Psi'''\) never vanishes. If \(\Psi'\Psi''\) vanished on an interval, then \((\Psi')^2\) would be constant there, a contradiction. Thus no open piece of the new **pair** \((\gamma,h)\) is isometric to such a Kerr pair. This test does not require an isometry to preserve the chosen angular coordinates.

## 6. Additional check for a spacetime isometry that might change the horizon

The argument in §5 suffices for data-preserving isometries. Here is a separate geometric argument to audit if equivalence of the five-metrics alone is used.

In (5) let \(V\) be tangent to the three-dimensional leaves at fixed \((v,r)\), and let \(B=V^\perp\). The Lorentzian base metric \(2\,dv\,dr-C^2r^2dv^2\) has constant curvature. Its local orientation-preserving isometries lift to (5) because \(d(r\,dv)\) is, up to sign, the base volume form. The change of \(r\,dv\) is locally exact and can be canceled by translating \(\phi^1\). The additive constant can be fixed to make the lift of a base isotropy fix a chosen point. Thus at each point there is a boost on \(B\) fixing \(V\) pointwise. The leaves are totally geodesic since the second fundamental form would take values in the boost-fixed subspace of \(B\), which is zero.

Use \(R\) with \(\operatorname{Ric}_{bd}=g^{ac}R_{abcd}\). Choose null \(\ell,n\in B\) with \(\ell\cdot n=1\). Write \(D=R(\ell,n,n,\ell)\), \(S(X,Y)=R(\ell,X,n,Y)\) on \(V\). The Gauss equation and the Einstein equation give

\[
2S_{\rm sym}=\Lambda\gamma-\operatorname{Ric}(\gamma),\qquad
D=\Lambda-\operatorname{tr}_\gamma S .
\]

At the homogeneous seed \(h^\sharp\) is Killing, so \(S_{\rm sym}=-h\otimes h/4\) and \(D=-1+|h|^2/4=5/6\). Consequently \(D\gamma-S_{\rm sym}\) stays positive definite for small \(\epsilon\), uniformly by compactness and the smooth axis formulas.

The Lie algebra of the curvature stabilizer is invariant under the adjoint boost. It splits into the boost weight spaces \(0,1,-1\) of the Lorentz algebra. A weight-one element acts by \(N\ell=0,\ Nn=-X,\ NY=\gamma(X,Y)\ell\) for \(X,Y\in V\). Infinitesimal invariance of the component \(R(\ell,n,n,X)\) would give \(D|X|^2-S(X,X)=0\), forcing \(X=0\). Interchange \(\ell,n\) for weight minus one. Thus the stabilizer algebra preserves the splitting. A pure boost in it has no skew rotation on the Euclidean space \(V\), since such a rotation would have nonzero imaginary eigenvalues. Its kernel must be \(V\).

Any local isometry from the Kerr throat must therefore map its corresponding boost kernel to \(V\). The Kerr metric has the same lifted base action. The isometry descends locally to a map of the two-dimensional bases and preserves the orthogonal horizontal metrics. Those metrics are \(G\) times a metric on the base, so the two functions \(G\) along corresponding leaves agree up to a positive constant on each leaf. Apply (6) directly to \(G\) on the isometric leaves. Its vanishing is unchanged by this constant. This again contradicts \(G'''\ne0\).

## 7. Replay and independent review

Run in this folder under Python with SymPy 1.14.

~~~sh
python3 check_horizon.py
python3 audit_five.py
~~~

Compare with [the horizon output](replay.json) and [the spacetime output](five-replay.txt). The symbols C in the first script and c in the second represent \(C^2\). [The second calculation](audit_five.py) builds (5), checks its inverse and computes all 15 independent components of \(\operatorname{Ric}(g_5)-\Lambda g_5\) with \(r\) and \(\omega\) left free. It uses the reconstruction equations directly. Both calculations check identities conditional on the ODEs, with no perturbative truncation. The Banach-space proof, choice of lattice, smooth filling, isometry argument and comparison with the precise formal problem require mathematical review.

**First independent task.** Try to invalidate (3) at an endpoint, find a missing primitive-period constraint in §4, or find a Kerr isometry escaping (6). Then check the official formal hypotheses against this construction. Having a smooth near-horizon metric alone does not establish an asymptotically AdS black hole with this throat.
