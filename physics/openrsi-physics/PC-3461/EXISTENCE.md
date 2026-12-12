# Existence of a non-affine solution for PC-3461

**Theorem.** For \(\Lambda=-1\) on \([-1,1]\) there exist smooth orbit data satisfying the two regular axes and all vacuum equations of [the registered problem](FORMAL_SCOPE.md) with
\[
             \Gamma'''(0)=\frac{\Gamma(0)}{10000}>0.
\]
Consequently \(\Gamma\) is non-affine. The Lean theorem [non_affine_exists](lean/Existence.lean.inc) has no hypotheses. The final theorem in that file proves the negation of the registered universal claim.

This proof follows the finite-difference estimates used in [the Lean proof of the contraction estimate](lean/Mapping.lean.inc). It uses the same map as [the original contraction proof](COUNTEREXAMPLE.md), with a simpler bound \(0.96\) sufficient for existence. All decimals below are exact rationals.

## 1. Define the map on a complete space

Write \(I=[-1,1]\), \(A=1-x^2\), \(\epsilon=10^{-4}\). In the max norm on \(C(I)^2\), take the closed set
\[
  \mathcal B=\{(g,w):\|g\|_\infty\le1,\ \|w-1\|_\infty\le1/2\}.
\]
It contains \((0,1)\). Set \(G=3/14+\epsilon g\) and take the solution of
\(Q''=-2+6G,\ Q(\pm1)=0\). Explicitly, integrate twice from zero and add the unique affine function that cancels the two endpoint values. For a weight \(p\) positive inside, write \(M_p u=\int_I pu/\int_I p\). Define
\[
  R=(6-28G)w,\quad f=R-M_{Q^3}R,\qquad
  Q(x)^4T(x)=\int_{-1}^x Q(y)^3 f(y)\,dy.
\]
The last equation determines \(T\) in the interior. Section 2 supplies its endpoint values. Set
\[
  C=-\frac{Q(0)T(0)+3Q'(0)}{10},\qquad
  \beta(x)=\frac12\left(Cx^2+\int_0^x(x-y)^2G(y)w(y)\,dy\right).
\]
Our map is
\[
  (g,w)\longmapsto \left(\beta-M_{Q^3 w}\beta,\quad
                              1+\int_0^x T(y)\,dy\right).
\]

## 2. Control the zeros of Q

For two inputs at distance \(d\), let \(\Delta\) denote their difference. Since \(|\Delta Q''|\le0.0006d\), comparison with the two parabolas \(\pm0.0003d A\) gives
\[
  |\Delta Q|\le0.0003d A,\qquad |\Delta Q'|\le0.0006d.
\]
For the derivative bound, each convex function \(\pm\Delta Q-0.0003d A\) lies between \(-0.0006d A\) and zero. Bound its derivative by the secant to the right endpoint and use the opposite sign at the endpoint itself. Comparing with \(g=0\) yields
\[
 A/3\le Q\le0.36 A,\qquad |Q'+5x/7|\le0.0006.
\]
Thus both zeros are simple. See [the Dirichlet solver](lean/Solve.lean.inc).

For \(e=\pm1\), write \(y_s=e+s(x-e)\) and set
\[
 B_e(x)=\int_0^1 Q'(y_s)\,ds,\qquad
 N_e(x)=\int_0^1 s^3 B_e(y_s)^3 f(y_s)\,ds.
\]
Then \(Q(x)=(x-e)B_e(x)\) and \(\int_e^x Q^3 f=(x-e)^4 N_e(x)\). Both integrals starting at the axes agree because \(\int_I Q^3 f=0\). A single formula valid on the closed interval is therefore
\[
        T=\frac{N_{-1}+N_1}{B_{-1}^4+B_1^4}.
\]
Its denominator is positive inside by \(Q>0\) and at each endpoint by \(B_e(e)=Q'(e)\ne0\). If \(g,w\) are \(C^n\), then \(Q\) is \(C^{n+2}\) and the formula gives \(T\in C^n(I)\) by differentiation under the integral. This is the [endpoint regularity proof](lean/Smooth.lean.inc).

## 3. Prove a strict contraction

For weights \(p,\tilde p\) with \(|p-\tilde p|\le Lp\), subtract the second weighted mean from both integrands to get
\[
 |M_p u-M_{\tilde p}\tilde u|\le
    \|\Delta u\|_\infty+2L\|\tilde u\|_\infty.
\]
The [weighted estimates](lean/Mean.lean.inc) require no division at the zeros of the weights. The bounds for \(Q\) imply \(\tilde Q\le1.08Q\), \(|\Delta Q|\le0.0009dQ\). Factoring the difference of cubes and using \(1/2\le w,\tilde w\le3/2\) gives
\[
 |\Delta(Q^3)|\le0.004d Q^3,\qquad
 |\Delta(Q^3w)|\le2.02d Q^3w.
\]
As \(|R|\le0.0042\) and \(|\Delta R|\le0.007d\), the mean inequality gives \(|f|\le0.0084\) and \(|\Delta f|\le0.015d\).

To estimate \(T(x)\), integrate from the nearer endpoint, at distance \(r\) from \(x\). On that segment, \(Q,\tilde Q\le0.72r\), \(|\Delta Q|\le0.0006rd\), while \(Q(x)\ge r/3\). In particular
\[
 |T(x)|\le81(0.72)^3(0.0084)\le0.35 .
\]
For the difference, use \(Q^4\Delta T=\Delta(Q^4T)-\Delta(Q^4)\tilde T\). The two numerator errors are bounded by
\[
 \begin{aligned}
 |\Delta(Q^4T)|&\le r^4d\left[(0.72)^3(0.015)+3(0.0006)(0.72)^2(0.0084)\right],\\
 |\Delta(Q^4)\tilde T|&\le r^4d\,4(0.0006)(0.72)^3(0.35).
 \end{aligned}
\]
Dividing by \((r/3)^4\) and extending by continuity yields \(|\Delta T|\le0.6d\). See [the quotient estimates](lean/TBounds.lean.inc).

With \(|G|\le0.22\), the definitions now give \(|C|\le0.013\) and \(|\Delta C|\le0.022d\). The path from 0 to \(x\) has length at most one, and its quadratic kernel is at most one. Hence
\[
 |\beta|\le0.173,\qquad |\Delta\beta|\le0.124d .
\]
The two outputs satisfy \(\|g_{\rm new}\|_\infty\le0.346\) and \(\|w_{\rm new}-1\|_\infty\le0.35\). Their changes satisfy
\[
 \|\Delta g_{\rm new}\|_\infty\le
 [2(0.124)+2(2.02)(0.173)]d=0.94692d,\qquad
 \|\Delta w_{\rm new}\|_\infty\le0.6d .
\]
Thus the map preserves \(\mathcal B\) and is \(0.96\)-Lipschitz. [Banach's fixed-point theorem](lean/Banach.lean.inc) gives a fixed point. By Section 2, if this pair is \(C^n\), both outputs are \(C^{n+1}\). Starting with continuity and iterating this implication proves smoothness at every order on the closed interval. This step is [formalized here](lean/Mapping.lean.inc).

## 4. Recover the equations and exclude affineness

At the fixed point \(\int_I Q^3wg=0\), so \(M_{Q^3}R=0\). Differentiating the identities gives
\[
 w(0)=1,\qquad G'''=\epsilon Gw,\qquad
 (Q^4w')'=(6-28G)Q^3w.
\]
Set \(W=\epsilon w\). Substitution of \(Q''=-2+6G\) shows that \(QW'+3Q'W+10G''\) is constant. Its value at zero vanishes by the choice of \(C\). Thus \((Q^3G'''/G)'=-10Q^2G''\), the required scalar equation. [The reconstruction](lean/Main.lean.inc) gives the positive angular coefficient and angular constant, the two regular independent axes and the vacuum equations reviewed in [FORMAL_SCOPE.md](FORMAL_SCOPE.md).

Finally \(\Gamma=G>0\) and \(\Gamma'''(0)=10^{-4}\Gamma(0)\). Affineness on the closed interval would force that derivative to be zero. This proves the claimed existence and contradicts universal affine rigidity.
