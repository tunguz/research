# All bifurcations from the affine AdS family

This is the existence and local completeness proof for [PC-3461](SOLUTION.md). The interval is \([-1,1]\), \(\Lambda=-1,\ c=1\). All function spaces and parameters are real. We first find the possible points of bifurcation, then prove that every one actually gives smooth solutions on the whole interval.

## 1. The statement

Write the affine family uniquely as
\[
 G_0=(1-b)/3+bt x,\qquad Q_0=bB,\qquad B=(1-x^2)(1-tx).
\]
The admissible range is \(|t|<1,\ 0<b<1/(1+3|t|)\). For fixed \(t\), let \(E_n(t)\), starting with \(n=0\), be the increasing eigenvalues of
\[
 \mathcal H_t w=-B w''-4B'w'-\tfrac{14}3 B''w
     =-\frac{(B^4w')'}{B^3}-\tfrac{14}3 B''w
\]
in \(L^2(B^3dx)\), with solutions regular at both singular endpoints.

**Local classification.** A regular affine solution is a limit of non-affine ones exactly when
\[
 b=b_n(t)=\frac{10}{3E_n(t)}.
 \tag{1}
\]
Each curve is admissible on \(|t|<t_n\), where \(1/4<t_0<t_1<\cdots\to1\). The endpoints are the unique positive solutions of \(E_n(t_n)=\tfrac{10}{3}(1+3t_n)\).

Near each such affine point the solutions are the ordinary two-parameter affine family and one additional two-parameter family, intersecting along (1). Parameters on the latter are
\[
 t=\frac{G'(0)}{1-3G(0)},\qquad \epsilon=\frac{G'''(-1)}{G(-1)}.
\]
For \(\epsilon\ne0\) sufficiently small, \(G'''\) has exactly \(n\) simple interior zeros. Local completeness refers to the \(C^3\) topology on \(G\) for smooth solutions with these fixed normalizations. Reflection may identify parameters as described in [GEOMETRY.md](GEOMETRY.md).

At \(t=0\) the operator is the Jacobi operator with parameters \((3,3)\) plus \(28/3\). In particular \(E_n(0)=n(n+7)+28/3\), giving the sequence in [SOLUTION.md](SOLUTION.md). One can see this directly by applying the symmetric operator to monomials and orthogonalizing by degree with weight \((1-x^2)^3\). Polynomials are dense in the weighted space. **Only this elementary spectrum and the construction in sections 2–3 are needed for the homogeneous counterexamples.**

## 2. Exact integral formulation

Set \(W=G'''/G\). In the interior the original equations give
\[
 QW'+3Q'W+10G''=0,\qquad Q''=-2+6G .
 \tag{2}
\]
Differentiating the first equation and multiplying by \(Q^3\) yields
\[
 (Q^4 W')'=(6-28G)Q^3 W .
 \tag{3}
\]
At \(G_0\), \(6-28G_0=-10/3-(14/3)bB''\), so the linear mode equation is exactly \(\mathcal H_t w=10w/(3b)\).

Let \(X=C([-1,1])\) in the sup norm. In a neighborhood of \(G_0\) define \(Q\) by its Dirichlet problem in (2). It depends affinely and continuously on \(G\) into \(C^2\). The positive lower bound on \(Q/(1-x^2)\) persists. For \(w\in X\), write
\[
 R=(6-28G)w,\qquad
 \alpha=\frac{\int_{-1}^1Q^3R}{\int_{-1}^1Q^3},\qquad
 T(x)=Q^{-4}(x)\int_{-1}^xQ^3(R-\alpha)\,dy .
\]
The integrands are evaluated at the integration variable. The subtraction allows *both* endpoint formulas to hold before the equations have been solved.

For \(x\le0\), \(l(x)=Q(x)/(1+x)\), \(y_s=-1+s(1+x)\),
\[
 T(x)=l(x)^{-4}\int_0^1s^3 l(y_s)^3[R(y_s)-\alpha]\,ds .
\]
For \(x\ge0\) use \(l(x)=Q(x)/(1-x)\), \(y_s=1-s(1-x)\) and put a minus sign before the integral. These follow by substitution, using the zero total integral on the right. The two values at zero coincide identically. Factoring a simple zero is bounded \(C^{j+1}\to C^j\) on functions vanishing at that endpoint, since the quotient is an average of the derivative, with the appropriate sign. On the two halves \(l\) stays uniformly positive.

It follows that \((G,w)\mapsto T\) is real analytic \(X^2\to X\). Indeed all operations in these formulas are bounded linear operations, products or inversion on open sets of invertible elements. In particular evaluating at an endpoint does not require differentiating a perturbation in the sup norm. The same formulas preserve \(C^j\) regularity, with agreement on the interior by the unscaled integral formula.

Put \(W=\epsilon w\), \(w(-1)=1\), and set
\[
 d=-\frac{\epsilon}{10}\,[Q(0)T(0)+3Q'(0)w(0)].
\]
For unknown \((G,b,w)\in X\times\mathbb R\times X\) and parameters \((t,\epsilon)\), set the following three residuals to zero:
\[
\begin{split}
 &G(x)-(1-b)/3-bt x-\tfrac12 d x^2
      -\tfrac{\epsilon}{2}\int_0^x (x-y)^2G(y)w(y)\,dy,\\
 &\alpha,\\
 &w(x)-1-\int_{-1}^x T(y)\,dy .
\end{split}\tag{4}
\]
The endpoint normalization works for odd modes as well as even ones. For a regular eigenfunction, the left endpoint value is nonzero by the regular singular equation, or directly by the integral estimate below.

## 3. Existence, regularity and local uniqueness

Fix an admissible point (1) and its regular eigenfunction \(p\) with \(p(-1)=1\). Integrating (3) gives \(\alpha=0\), so (4) holds at \((G_0,b_n(t),p)\) with \(\epsilon=0\). At fixed parameters the derivative in the three unknowns is the identity plus a compact operator. The term involving the scalar unknown and the whole scalar row are finite rank. The last row subtracts a bounded map followed by integration \(C^0\to C^1\) and the compact inclusion \(C^1\hookrightarrow C^0\).

For a kernel vector \((g,\beta,u)\), the first two rows give
\[
 g=(-1/3+t x)\beta,\qquad \delta Q=B\beta,\qquad\delta\alpha=0 .
\]
Differentiate the last row and use the zero variation of the centering term. Since \(t\) is fixed, \(\mathcal H_t\) is unchanged along this affine variation. Hence
\[
 (\mathcal H_t-E_n)u=-\frac{10\beta}{3b^2}\,p,\qquad u(-1)=0 .
\]
The derivative formula for \(T\) ensures \(u'\) is bounded at both ends. Testing with \(p B^3\) and integrating by parts kills the left side, as \(B^4\) vanishes there. Thus \(\beta=0\). The regular eigenspace is simple by the constant weighted Wronskian, so \(u\) is proportional to \(p\) and \(u(-1)=0\) forces \(u=0\). Now \(g=0\). The Fredholm alternative gives a bounded inverse.

The analytic implicit function theorem gives (4) locally. The last row raises regularity by one derivative and the first by at least one. Iteration yields smooth functions up to both ends and analytic parameter dependence in each fixed \(C^j\) norm by substitution into the integral formulas. Since \(G'''=\epsilon Gw\), \(w'=T\) and \(\alpha=0\), (3) holds. The derivative of \(QW'+3Q'W+10G''\) is zero in the interior. Its value at \(0\) is zero by \(G''(0)=d\). This restores (2), including the constant lost by differentiation.

For \(\epsilon=0\) the nearby solutions of (4) are precisely the resonant affine curve with normalized eigenfunction, by simplicity and continuity of the ordered eigenvalues. The zeros of \(p\) are simple in the interior and it is nonzero at both ends. The count is \(n\) at \(t=0\) by orthogonality and is unchanged as \(t\) varies, by local continuous dependence of the normalized eigenfunction and simplicity. This dependence also follows from (4) at each admissible point along the curve. The \(C^1\) convergence of \(w\) now gives the same count on the non-affine sheet. Positivity of \(G,Q/(1-x^2),P,K\) persists by the affine formulas and continuity in sufficiently many derivatives. Thus the reconstructed metrics are regular.

For comparison, the original note uses \(w(0)=1\) in its first branch. At that seed its derivative sends \((g,u,\mu)\) to \((g-\mu,-28\langle g\rangle_*,u-Lg)\), where the brackets are the normalized \(Q_*^3\) average and \(L\) is bounded. On input \((f,r,v)\) the inverse is \(\mu=-r/28-\langle f\rangle_*,\ g=f+\mu,\ u=v+Lg\). Both amplitude conventions agree to first order there. At \(t=0,n=0\), \(d_\epsilon=0\) at the seed, the odd cubic has zero weighted mean, and differentiating (4) gives \(G_\epsilon=x^3/28\).

**Exhaustion near affine data.** Suppose non-affine smooth solutions tend to an affine solution in \(C^3\). Normalize \(U=W/\|W\|_\infty\) separately on each. Integrating (3) gives zero weighted mean of \((6-28G)U\), and \(U'=T(G,U)\). The two endpoint formulas give a uniform \(C^1\) bound. Every sequence has a subsequence converging uniformly to a norm-one regular solution of (3) for the limiting coefficients, by continuity of \(T\). Thus (1) is necessary. At a resonance the limits are all proportional to \(p\), so \(W(-1)\ne0\) eventually and \(W/W(-1)\to p\) uniformly. Recover \(b=1-3G(0)\), \(t=G'(0)/b\) and \(\epsilon=W(-1)\). All three rows of (4) hold, so implicit function uniqueness applies. This proves the local classification.

The conclusion even holds if the convergence of \(G\) to the affine solution is only uniform. In that case the Dirichlet construction still gives \(C^2\) convergence of \(Q\), so the same compactness applies to \(U\). If \(\|W\|_\infty\) were bounded below along some subsequence, then \(G'''/\|W\|_\infty\) would tend to zero in distributions, by integrating three times against a test function and using the affine limit. But along a further subsequence this quotient equals \(GU\) and converges uniformly to a nonzero function, a contradiction. Thus \(\|W\|_\infty\to0\) and \(G'''\to0\) uniformly. Integrating three times and fixing the quadratic polynomial by the values at \(-1,0,1\) gives \(C^3\) convergence.

## 4. The admissible part of each curve

Here are details controlling the whole affine family, including large asymmetry. Make the unitary change
\[
 ds=\frac{dx}{\sqrt B},\qquad z=B^{7/4}w,\qquad
 U=\frac{(B')^2}{16B}-\frac{B''}{12}.
\]
Then \(\int |z|^2ds=\int B^3|w|^2dx\) and the equation is
\[
 -z_{ss}+35U z=E z .
\]
At either endpoint the distance \(d\) in \(s\) is finite and \(35U=35/(4d^2)+O(1)\). The Dirichlet form has domain \(H^1_0\) by the one-dimensional Hardy inequality, and the interval is bounded, giving compact resolvent. In the original equation the Frobenius exponents are \(0,-3\). The regular solution has nonzero leading coefficient and the second solution grows like \(B^{-3}\), as follows also by reduction of order with the factor \(B^{-4}\). Only the regular solution belongs to \(L^2(B^3dx)\). This proves simplicity and reconciles the spectral and smooth boundary conditions. Continuity of each \(E_n(t)\) for \(|t|<1\) follows by min–max in \(x\), where the forms have common domain locally in \(t\) and the coefficient ratios for \(B^3,B^4\) tend uniformly to one.

Direct algebra gives
\[
 U-\tfrac16=\frac{(t x^2-2x+t)^2}{16B},\qquad
 U_s^2=16(U-\tfrac16)\big[(U+\tfrac1{12})^2-t^2/16\big].
\]
The numerator inside the square decreases strictly across the interval and has opposite endpoint signs. Center \(s=0\) at the unique minimum. For \(Y>1/6\), the distance on either side to \(U=Y\) is
\[
 s_t(Y)=\int_{1/6}^Y
 \frac{dy}{4\sqrt{(y-1/6)[(y+1/12)^2-t^2/16]}} .
\]
It increases strictly with \(|t|\) and diverges as \(|t|\uparrow1\) by monotone convergence at the lower endpoint. Consequently the centered intervals expand and at any common \(s\ne0\) the potential strictly decreases. Extending the first \(n+1\) eigenfunctions by zero into the larger interval proves strict decrease of \(E_n\) by min–max. The decrease in the Rayleigh quotient is uniform on the unit sphere of that finite-dimensional span. The lower bound is \(35/6\). For an upper bound take the first \(n+1\) Dirichlet modes on \([-s_t(Y),s_t(Y)]\), where \(35U\le35Y\). First send \(|t|\to1\), then \(Y\downarrow1/6\). This proves
\[
 E_n(t)\longrightarrow 35/6 \quad (|t|\uparrow1).
\]

The admissibility threshold \(10(1+3|t|)/3\) increases from \(10/3\) to \(40/3\) and equals \(35/6\) at \(1/4\). Hence each crossing is unique and occurs above \(1/4\). The ordering is strict by simplicity and \(t_n\to1\) by unboundedness of the spectrum at each fixed \(|t|<1\).

[check_modes.py](check_modes.py) checks the change of variable, the potential identities, the first thirteen homogeneous eigenpairs, and a second-order expansion at \(n=1\) in the original system.
