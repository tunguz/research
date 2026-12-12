# Classification at bounded scaled deficit for negative Λ

Use the notation and conclusions of [HIGH_ORDERS.md](HIGH_ORDERS.md) and [PHASE_COORDINATES.md](PHASE_COORDINATES.md). In particular
\[
 l=n+3,\quad \lambda=l(l+1),\quad b=\frac{10}{3\lambda-8},
 \quad m=(1-b)/3,\quad K_*=\frac{32}{729}.
\]
The order-\(n\) fiber here includes its affine resonances and keeps the axes ordered.

**Theorem.** Fix any finite \(C_*>0\). For all sufficiently large \(n\), the entire order-\(n\) fiber is a circle below \(M_n\), a point at \(M_n\), and empty above \(M_n\), throughout
\[
 \boxed{\displaystyle \tau=b^{-2}\log(K_*/K)\le C_*.} \tag{1}
\]
The [list after removing the affine profiles and identifying reflection](HIGH_ORDERS.md#deleting-resonances-and-taking-reflection) applies throughout (1).

In particular for **each fixed** \(D>1\), as \(K\uparrow K_*\) the full fibers are determined from the first feasible order \(N(K)\) through \(D N(K)\), once \(K\) is sufficiently close to \(K_*\). This follows from the [transition law](BRANCH_TOPOLOGY.md#which-orders-are-possible-near-the-extremal-value) and \(b\sim10/(3n^2)\). The threshold may depend on \(D\). The theorem does not cover \(n/N(K)\) tending to infinity, or arbitrarily large \(n\) at \(K\) fixed.

Since \(b^{-2}\log(K_*/K_n)\to15/4\), [the uniform window theorem](PHASE_COORDINATES.md) already covers \(\tau\le15/4+\delta_0\) for some \(\delta_0>0\). We need only treat sequences \(l\to\infty\), \(\tau_l\to\tau_0>15/4\) finite. In particular \(K<K_n\) there. The [symbolic checks](verify_bounded_deficit.py) verify the transformations, energy and oscillator identities. The proof has two parts.

1. After a phase change and conjugation of the oscillatory equation, the profiles converge in suitable coordinates to a limiting problem. Its fourth-order equation reduces to a scalar oscillator and its Jacobi equation. The whole limiting fiber is a regular circle with two affine vertices.
2. A uniform implicit function argument lifts the regular arcs of the limiting circle. The analysis includes neighborhoods of both affine vertices, where a known scalar factor must first be removed.

## 1. Exact equations and estimates in phase coordinates

Use the phase \(y\), Jacobian \(j=dx/dy\), \(A=1-y^2\), \(a=(\pi/T)^2-1\), \(d=j'/j\), and \(B(x)=Q(x)/b\) of [PHASE_COORDINATES.md, Section 1](PHASE_COORDINATES.md#1-the-phase-coordinate). Recall \(T=\int_{-1}^1 dx/\sqrt B\). Primes in Sections 1 and 2 denote \(y\) derivatives. Put
\[
 f=bF,\quad u=bU,\quad p=\log j,\quad v=\sqrt j\,F=h\eta+W,\qquad
 \eta=\sqrt{2l+1}\,P_l,\quad h=\langle\eta v\rangle,\quad a=\xi/l.
\]
Here \(\langle\cdot\rangle\) denotes the uniform average in \(y\), and \(\overline g=\langle\sqrt A\,g\rangle/\langle\sqrt A\rangle\). Write
\[
 \mu_\pm=U(\pm1),\qquad
 \Phi_b(z)=(e^{bz}-1)/b,\qquad
 \alpha=2(1-m),\quad \beta=2(1-2m).
\]

### Bounds for actual solutions

Along any sequence under consideration we can pass to a subsequence on which
\[
 cA(x)\le B(x)\le CA(x),\quad \|B_{xx}\|_{L^2(dx)}\le C,\qquad
 \|G-m\|_{L^2(dx)}+\|L-\alpha\|_{L^2(dx)}+\|J-\beta\|_{L^2(dx)}\le C b . \tag{2}
\]
Here \(A(x)=1-x^2\), \(L=P/G,\ J=K/(GP^2)\), and constants in this note may depend on fixed bounds or the limiting profile. For the coefficients use the uniform positive boxes of [the compactness argument](COMPACTNESS.md) and the strictly negative quadratic remainder of the three logs as in [HIGH_ORDERS.md, (4)](HIGH_ORDERS.md#2-confinement-at-near-critical-levels). Indeed the linear coefficient there is \(O(b)\) and \(\log(K/K_n)=O(b^2)\), giving (2) by absorption. The comparability to \(A(x)\) follows by [the bounded-deficit compactness and oscillation argument](BRANCH_TOPOLOGY.md#the-sharp-asymptotic-constant), since \(\sqrt{1-K/K_*}/b\to\sqrt{\tau_0}\) and the limiting rescaled function is positive inside with simple endpoint zeros. In particular \(j\) and \(1/j\) are bounded by the phase distance comparison, and \(T\) is bounded above and away from zero.

In fact
\[
 |a|\lesssim l^{-2}\log l,\qquad \xi=o(1). \tag{3}
\]
We detail the extension of the [spectral estimate of HIGH_ORDERS.md](HIGH_ORDERS.md#length-from-the-oscillation-mode) from small to bounded coefficient variation. On the rescaled interval \(0<\theta<\pi,\ \delta=\min(\theta,\pi-\theta)\), the potential difference \(\mathcal W=V_B-V_A\) satisfies
\[
 |\mathcal W|\lesssim \delta^{-1}+|B_{xx}|.
\]
Near each endpoint compare \(B\) with \(\nu r-r^2\) where \(r\) is inward \(x\)-distance and \(\nu\) the inward slope. The latter is bounded above and away from zero by (2). Use a sufficiently short fixed end interval, so the comparison quadratic is comparable to \(r\). The errors in \(B,B_x\) and phase distance are \(O(r^{3/2}),O(r^{1/2}),O(r)\) just as in that proof. The leading inverse square term again cancels exactly under the rescaling. Off those intervals (2) bounds all other terms. Thus for \(0<\epsilon<1/2\),
\[
 \int_{\delta\ge\epsilon}|\mathcal W|\,d\theta\lesssim1+|\log\epsilon|,
 \qquad \int_{\delta<\epsilon}\delta|\mathcal W|\,d\theta\lesssim\epsilon .
\]
The form of \(\mathcal W\) has arbitrarily small relative bound with respect to the Dirichlet derivative norm squared, uniformly along the subsequence. Indeed first choose small \(\epsilon\) in the second estimate and use \(|w|^2\le\delta\int|w'|^2\). On the remainder use the first estimate and \(\|w\|_\infty^2\le2\|w\|_2\|w'\|_2\), with an allowed multiple of \(\|w\|_2^2\). Hence throughout the linear interpolation of potentials the eigenvalue of index \(n\) is comparable to \(l^2\) by min–max, and a normalized eigenfunction has derivative norm \(O(l)\). The bulk energy estimate and short-tail absorption of [HIGH_ORDERS.md, Section 2](HIGH_ORDERS.md#length-from-the-oscillation-mode) now apply unchanged, giving squared eigenfunction \(O(\min(1,l\delta))\). The eigenvalue derivative is \(O(\log l)\) and the eigenvalue ratio between the two ends is \((T/\pi)^2\), proving (3).

We use the norms
\[
 \|v\|_{\mathcal Z_l}=\|v\|_2+l^{-1}\|\sqrt A\,v'\|_2+l^{-1/2}\|v\|_\infty,\qquad
 \|U\|_{\mathcal Y}=\|U\|_\infty+\|U'\|_1+\|\sqrt A\,U'\|_2 .
\]
Use continuous functions with the indicated weak derivatives, locally absolutely continuous in the open interval. Both spaces are complete. The \(L^2\) measure in \(y\) is \(dy/2\).

In the original \(x\)-coordinate the graph norms of \(F,U\) are \(O(1)\) by (2) and the Hardy averaging argument preceding [HIGH_ORDERS.md, (5)](HIGH_ORDERS.md#2-confinement-at-near-critical-levels). Transferring to \(y\) gives
\[
 \|F\|_2+\|U\|_2=O(1),\quad
 \|\sqrt A F'\|_2+\|\sqrt A U'\|_2+\|F\|_\infty+\|U\|_\infty=O(l).
\]
Put \(D=3m\Phi_b(F)\). The phase coefficient is determined by
\[
 \widehat D=\frac{\overline{jD}}{\overline j},\qquad
 a+\widehat D=0,\qquad
 (A^{3/2}j')'=\sqrt A\,j\,\frac{D-\widehat D}{1+a},\qquad
 \langle j\rangle=1 . \tag{4}
\]
For clarity, let \(\mathcal K g\) be the zero-mean primitive solving \((A^{3/2}(\mathcal K g)')'=\sqrt A\,g\) when \(\overline g=0\), using the zero endpoint primitive for \(A^{3/2}(\mathcal K g)'\). Writing \(w=\mathcal K g\), we have
\[
 \|w'\|_2+\|\sqrt A\,w'\|_\infty+\|A w''\|_2\lesssim\|g\|_2 . \tag{5}
\]
Indeed the sup bound follows by Cauchy–Schwarz from either end, the first by the Hardy averaging inequality since the factor \(\sqrt A\) in the primitive is bounded by \(C\sqrt{A(y)}\) between the nearer end and \(y\). The differential equation gives the last bound. Thus \(\mathcal K:L^2\cap\{\overline g=0\}\to C^0\) is compact by uniform Hölder continuity of exponent \(1/2\) on bounded sets. Applying (5) to (4) with (2) gives
\(\|d\|_2+\|\sqrt A d\|_\infty+\|A d'\|_2\lesssim1\)
by \(d=j'/j\) and the product rule.

The remaining log equation is
\[
 U''-d U'=b[-(U')^2+3U'F'-3(F')^2]. \tag{6}
\]
The right side has bounded \(L^1\) norm with weight \(A\). The inverse of \(\partial_y^2-d\partial_y\) with zero endpoint data maps that weighted space boundedly to \(\mathcal Y\). Indeed use the usual Dirichlet second primitive in \(x=X(y)\), dividing the source by \(j^2\) there, and the Green kernel bound of [PHASE_COORDINATES.md, (6)](PHASE_COORDINATES.md#projected-equations). The homogeneous part is affine in \(X\) and has bounded coefficients by \(\|U\|_2=O(1)\) and comparability of \(j\) to one. Hence
\[
 \|U\|_{\mathcal Y}+\|A U''\|_1=O(1). \tag{7}
\]

### Conjugating the oscillatory equation

Set \(\mathcal D=-(A\partial_y)'\), \(R(v)=e^v-1-v\), and
\[
 V_d=(A d)'/2+A d^2/4,\qquad
 N=2m R(bF)+\alpha R(b(U-3F)).
\]
Since \(\sqrt j(\mathcal D F-A d F')=\mathcal D v+V_d v\), the flux equation becomes
\[
 b[\lambda-(1+a)\mathcal D]v=S,\qquad
 S=\alpha\sqrt j\, U+\sqrt j\, N/b+b(1+a)V_d v. \tag{8}
\]
Let \(\mathcal R_\xi\) invert the multiplier \(b[\lambda-(1+\xi/l)i(i+1)]\) for every degree \(i\ne l\), and be zero in degree \(l\). The equivalent projected equations are
\[
 W=\mathcal R_\xi S,\qquad
 \rho=b\lambda \xi h+l\langle\eta S\rangle=0. \tag{9}
\]

Here are the multiplier bounds for \(|\xi|\le1/2\), also complex. We have
\[
 \|\mathcal R_\xi\|_{L^2\to\mathcal Z_l}\lesssim l,\qquad
 \mathcal R_\xi(\alpha M)=\tfrac25 M+o_{\mathcal Z_l}(1)
 \quad\text{if }\|M\|_{\mathcal Y}+\|A M''\|_1\le C. \tag{10}
\]
The map \(L^2\to\mathcal Z_l\) is compact at each fixed \(l\). In fact the multipliers are \(O(1)\) below \(l/2\), \(O(l/|i-l|)\) in the middle except at \(l\), and \(O(l^2/i^2)\) above \(2l\). The weighted derivative norm uses the factor \(\sqrt{i(i+1)}\) in the orthonormal Legendre basis. For the sup norm, the sum of squared multipliers weighted by \(2i+1\) is \(O(l^3)\), using \(|P_i|\le1\). These bounds give compactness by truncation at fixed \(l\). For the approximation apply [PHASE_COORDINATES.md, (6)](PHASE_COORDINATES.md#projected-equations) to bound the normalized coefficients of \(M\) by \(C i^{-3/2}\) for \(i\ge2\). In the middle the output coefficients are \(O(l^{-1/2}/|i-l|)\) away from \(l\), so their \(L^2\) and scaled derivative norms are \(O(l^{-1/2})\), their unscaled sup contribution \(O(\log l)\). Above \(2l\) the output coefficients are \(O(l^2 i^{-7/2})\), giving \(O(l^{-1})\) in \(L^2\) and scaled derivative and \(O(1)\) in sup. Below \(l/2\) each fixed multiplier times \(\alpha\) tends to \(2/5\), the square summable majorant gives \(L^2\) convergence, and the scaled derivative contribution is \(O(\sqrt{\log l}/l)\), the unscaled sup \(O(\log l)\). Together with the bounds on \(M\) this proves (10) uniformly.

For actual solutions \(M=\sqrt j\,U\) satisfies the hypothesis of (10) by (5), (7) and the product rule. Moreover \(\|V_d\|_2\lesssim1\) by (5). The last two terms in (8) together are initially \(O_{L^2}(l^{-1})\), using \(\|F\|_\infty=O(l)\) and the bounded \(L^2\) norms. Thus (9)–(10) give \(\|W\|_{\mathcal Z_l}=O(1)\). Since \(|h|\le\|v\|_2=O(1)\) and \(\|\eta\|_{\mathcal Z_l}=O(1)\), this improves the bound to \(\|F\|_\infty=O(\sqrt l)\). Hence those same two terms are \(O_{L^2}(l^{-3/2})\), giving
\[
 W=\tfrac25\sqrt j\,U+o_{\mathcal Z_l}(1). \tag{11}
\]

## 2. An analytic system with a compact limit

We need convergence also for variations of the solutions. Here is a precise system, including its definition on trial functions. The unknowns are
\[
 (p,W,\mu_-,\mu_+,h,\xi)\in
 C([-1,1])\times\mathcal Z_l\times\mathbb R^4. \tag{12}
\]
There is no orthogonality restriction on trial \(W\). The fixed point will impose it. Take \(v=h\eta+W,\ F=e^{-p/2}v,\ a=\xi/l\). Compute \(D=3m\Phi_b(F)\), let \(j=e^p\) and define \(\widehat D\) as in (4). Set
\[
 j_*=1+\mathcal K\left(j\,\frac{D-\widehat D}{1+a}\right),\qquad
 p_*=\log j_*,\qquad d=j_*'/j_* .
\]
We work where \(j_*\) is positive on the real domain. This includes every actual solution and, as shown below, neighborhoods of the limiting solutions. Put
\[
 G_1=e^{-p/2}(v'-d v/2).
\]
Solve (6) with \(F'\) there replaced by \(G_1\), and \(U(\pm1)=\mu_\pm\). The resulting \(U\) is used in (8) with \(j_*\) in place of \(j\). Let \(W_*=\mathcal R_\xi S\). The first equations to impose are
\[
 p=p_*,\qquad W=W_*,\qquad \mathcal L=a+\widehat D=0. \tag{13}
\]
The mode equation \(\rho=0\) of (9) will be imposed separately.

### The exact level equation

Let \(k_{\rm tar}=\log(K_*/K_n)-b^2\tau_l\) and \(\mathcal B=3-4m/\alpha-4m/\beta\). Define
\[
 \begin{aligned}
 \mathcal T_l={}&b^{-2}\left\{\log(K_*/K_n)
  -\mathcal B b\langle j_* F\rangle
  +(3-\mathcal B)\langle j_* R(bF)\rangle\right.\\
  &\left.\qquad+2\langle j_* R(b(U-3F))\rangle
  +\langle j_* R(b(3F-2U)+k_{\rm tar})\rangle\right\}. \tag{14}
 \end{aligned}
\]
Impose \(\mathcal T_l=\tau_l\). When (13) and (9) hold this is exactly the last mean equation of [PHASE_COORDINATES.md, (5)](PHASE_COORDINATES.md#1-the-phase-coordinate) with \(k=k_{\rm tar}\). Indeed take twice the \(L\)-mean identity divided by \(\alpha\) plus the \(J\)-mean identity divided by \(\beta\), subtracting the reference identities. The combined linear term is \(k_{\rm tar}-\mathcal B b\langle j_* F\rangle\) and the remaining terms are the three remainders in (14). The \(L\)-mean identity is already given by integration of (8).

### Uniform estimates on the maps

On bounded real sets in (12) with \(|\xi|\le1/4\) and \(j_*\ge c>0\), all these maps are well defined for large \(l\) and are uniformly bounded and holomorphic on complex neighborhoods of fixed radius, using the indicated norms. Here and below \(W_*\) is measured in \(\mathcal Z_l\). To verify this, \(\|F\|_2+l^{-1/2}\|F\|_\infty=O(1)\), so \(\|D\|_2=O(1)\). The map to \(j_*\) has uniform boundedness and Lipschitz estimates by (5), since \(\overline j\) is bounded away from zero. Thus \(j_*\) stays away from zero in a sufficiently small fixed complex neighborhood, and \(d\) satisfies the same bounds as after (5). For \(U\), inversion of \(\partial_y^2-d\partial_y\) with given endpoint values has the bounded Green kernel estimate used in (7) also on this complex neighborhood. Explicitly, use \(X_*(y)=-1+\int_{-1}^y j_*\) and the two branches of the Dirichlet Green kernel in \(X_*\), chosen by the ordering in \(y\), with source divided by \(j_*\) in the \(y\)-integral. The derivative and value estimates follow from bounded \(j_*,1/j_*\) and the two endpoint values of \(X_*\). The coefficients of the homogeneous interpolation in \(X_*\) are fixed by \(\mu_\pm\).

Since \(\|\sqrt A G_1\|_2=O(l)\) by (5), the term \(bG_1^2\) has bounded weighted integral. The terms involving \(U'\) have Lipschitz constant \(O(l^{-1})\) from each fixed ball in \(\mathcal Y\) into that weighted integral norm. Thus iteration gives a unique \(U\) in a sufficiently large fixed ball, with (7). The ball can include all actual solutions subject to the bounds under discussion. This construction is holomorphic by uniform iteration. In particular \(\sqrt{j_*}U\) has the bounds needed in (10). The proof of (11) and the degree-\(l\) moment bound in (10) now give, for trial functions,
\[
 W_*=\tfrac25\sqrt{j_*}\,U+o_{\mathcal Z_l}(1),\qquad
 \rho=b\lambda \xi h+O(l^{-1/2}). \tag{15}
\]
The maps \(\mathcal L,\mathcal T_l\) are bounded directly by the orders of their remainders. All estimates just given are uniform also on smaller complex neighborhoods. In particular the derivatives have uniform bounds of every fixed order, and the errors in (15) tend to zero also in their first derivatives by Cauchy estimates. The function-valued map \((p_*,W_*)\) is compact on such neighborhoods for fixed \(l\), by (5) and compactness in (10).

Real zeros of (13), (9), (14) in these neighborhoods give smooth genuine profiles. Indeed (13) identifies \(d=p'\), \(F'=G_1\) and \(B=(1+a)A j_*^2\). The multiplier equation implies the flux equation weakly, with continuous source after undoing conjugation. To see the boundary condition directly, the flux \(Q f_x\) is a primitive of that source in the interior, and its endpoint limits vanish by finite weighted derivative energy. Thus \(f_x\) is continuous on the closed interval. As in [the phase chart proof](PHASE_COORDINATES.md#the-affine-root-and-the-remaining-scalar-equation), \(e^{bU}\) then solves a linear second-order equation with continuous coefficients in \(x\), giving regularity to the endpoints and smoothness by bootstrap. These operations give continuity of the resulting profiles in every fixed smooth norm for fixed \(l\). Equations (2) and (5) of that proof, with the mean just checked, suffice for reconstruction.

### Passage to the limit

We give the compactness details both for solutions and for the linear equations used below. Suppose the variables (12) stay bounded and the first two errors in (13) tend to zero in their norms. Pass to a subsequence with convergent scalars. Then \(p\) converges uniformly by (5). By (15),
\[
 l^{-1}\|\sqrt A W'\|_2+l^{-1/2}\|W\|_\infty\longrightarrow0.
\]
The measures \(b A G_1^2\,dy\) have the weak limit
\[
 b A G_1^2\,dy\ \rightharpoonup\
 \frac{20 h^2}{3\pi}\, e^{-p}\frac{dy}{\sqrt A}, \tag{16}
\]
where symbols on the right denote limiting values. Indeed in the weighted derivative norm divided by \(l\) the only surviving part is \(h e^{-p/2}\eta'\), by (5) and the \(L^2\) bound on \(v\). The limit now follows from the [two arcsine limits of HIGH_ORDERS.md, (25)](HIGH_ORDERS.md#the-second-variation-and-its-weak-limit). All terms dropped from the squared expression tend to zero in \(L^1\) by Cauchy–Schwarz.

The weighted source measures \(A(U''-dU')\,dy\) therefore converge to \(-3\) times (16), since the two terms involving \(U'\) on the right of (6) are \(o(1)\) in weighted integral. Their absolute masses near either endpoint are uniformly small as the tails shrink, by (16) and the \(L^1\) errors. The Green representation of \(U\) gives uniform convergence of \(U\). For details, divide its kernel by \(A\) in the source variable. This is uniformly bounded everywhere and on sources away from the two ends it converges uniformly in both variables, since \(j_*\) converges uniformly. On those truncated sets weak convergence gives uniform convergence of the integrals by compactness of the family of kernels parametrized by the evaluation point. The endpoint error is bounded by a constant times the tail masses. Consequently \(W\) converges in \(L^2\) by (15). We use the phrase **convergence in the varying norms** to mean that, after subtracting the limiting variables, the norms in (12) tend to zero. This holds here, since the limit \(W=\tfrac25 e^{p/2}U\) is continuous with finite weighted derivative norm by the same Green estimate.

In the limit \(D\rightharpoonup F_s=e^{-p/2}W\) in \(L^2\). Indeed \(\eta\) is weakly null and \(\Phi_b(F)-F\to0\) in \(L^2\) by the sup and \(L^2\) bounds. Here the subscript \(s\) on \(F_s\) means the limiting slowly varying part. For limits also satisfying \(\mathcal L=0\), equations (4), (6), (13) become
\[
 \begin{aligned}
 F_s&=\tfrac25 U,\qquad \overline{j F_s}=0,\qquad
 j=e^p,\quad \langle j\rangle=1,\qquad d=p',\quad
 (A^{3/2}j')'=\sqrt A\, j F_s,\\
 U''-dU'&=-\frac{20 h^2}{\pi j A^{3/2}},\qquad U(\pm1)=\mu_\pm .
 \end{aligned} \tag{17}
\]
Indeed the primitives in (4) converge weakly in the derivative and uniformly in the normalized log by (5), and the second line follows either from (16) or the limiting Green kernel.

Finally the limit of (14) under these same conditions is
\[
 \mathcal T_\infty=\frac{15}{4}\langle j(1-F_s)^2\rangle+15h^2. \tag{18}
\]
The errors in replacing each \(R\) by its quadratic part after rescaling tend to zero since \(b\|F\|_\infty\to0,\ k_{\rm tar}=O(b^2)\). The limits of the constant and linear coefficients are \(15/4\) and \(-15/2\). In the quadratic expression \(\frac32 F^2+(U-3F)^2+\tfrac12(3F-2U)^2\), the slow part gives \(15F_s^2/4\) by (17). Cross terms vanish by weak convergence, and the fast square gives \(15h^2\) by \(j e^{-p}=1,\ \langle\eta^2\rangle=1\).

### Compactness for normalized variations

We state explicitly the variation argument that will be used for invertibility. Start at a fixed limit satisfying (17), interpreted as trial inputs (12) for each \(l\). More generally the inputs can converge to it in the varying norms, with (13) satisfied up to vanishing errors. Take bounded variations of (12) such that the variations of the first two errors in (13) tend to zero. After passage to a subsequence the variations converge in the varying norms. If also \(\delta\mathcal L\to0\), the limits satisfy the linearized (17), and \(\delta\mathcal T_l\) converges to the variation of (18).

To verify this, write variations with a dot. Estimate (5) for \(\dot j_*\) bounds the derivative of \(\dot p_*\) in \(L^2\), so \(\dot p\) is precompact in the uniform norm. The uniform derivative bounds on \(U\) as a map into \(\mathcal Y\), and (15) differentiated, give \(l^{-1}\|\sqrt A\,\dot W'\|_2+l^{-1/2}\|\dot W\|_\infty\to0\). In the proof of (16) the corresponding surviving part of \(\dot G_1\) is \(e^{-p/2}(\dot h-h\dot p/2)\eta'\). Thus the differentiated measures converge to the derivative of (16), with the same control of total variation on the tails. This gives uniform convergence of \(\dot U\) by differentiating the Green kernel, since \(\dot j_*\) converges uniformly and the differentiated kernel has the same boundedness after division by the source weight. The first formula in (15) now gives \(L^2\) convergence of \(\dot W\) and identifies its limit, again continuous with bounded weighted derivative. Passing to the derivatives of (4), (6) and (14) uses exactly these convergences. For the linearized (18), the identities \(p=p_*\) and \(F_s=2U/5\) hold to first order, so the same simplifications apply. This proves the assertion, including convergence in the varying norms.

Conversely any fixed solution of (17) gives trial inputs \(p,W=\frac25\sqrt j U,\mu_\pm,h\) with the first three residuals in (13) tending to zero, for any bounded \(|\xi|\le1/4\). Indeed the weak convergence of \(D\) first gives uniform convergence of \(j_*\) to \(j>0\) by compactness of \(\mathcal K\), and thus of \(p_*\) to \(p\). This puts a fixed neighborhood of the trial inputs in the domain of the estimates, by the uniform Lipschitz bound for \(j_*\). Then (16) and the kernel argument give convergence of \(U\) to the prescribed limit and (15) gives convergence of \(W_*\) in the varying norm. Equation (18) applies as well.

## 3. The limiting oscillator and its Jacobi fields

Use the coordinate \(x=X(y)\) from (17), and set \(B(x)=A(y)j(y)^2\). Then \(T=\int_{-1}^1 dx/\sqrt B=\pi\) and by (17)
\[
 B_{xx}=-2+2F_s=-2+\tfrac45 U,\qquad
 B_{xxxx}=-\kappa B^{-3/2},\qquad
 \kappa=\frac{16}{\pi}h^2. \tag{19}
\]
In particular \(B\) has two simple endpoint zeros and is \(C^2\) up to them, with \(B_{xxx}=O((1-|x|)^{-1/2})\). Conversely a positive \(B\) satisfying (19) with these endpoint properties and \(T=\pi\) gives (17) by reversing the coordinate change and defining \(U=5(B_{xx}+2)/4\). The integrability condition \(\overline{j F_s}=0\) follows by integrating the first phase equation (4), whose endpoint primitive vanishes by \(C^2\) regularity. For instance \(j\) is bounded and bounded away from zero and the expansion \(B=\nu r+O(r^2),\ B_x=\pm\nu+O(r)\) at each end gives \(d=O(1)\) there by differentiating \(B=A j^2\).

A first integral is
\[
 C=B_x B_{xxx}-\tfrac12 B_{xx}^2-2\kappa/\sqrt B.
\]
In fact
\[
 \mathcal T_\infty=-\frac{15}{8}C . \tag{20}
\]
To see this, integrating \(B B_{xxxx}\) by parts gives
\([B_x B_{xx}]_{-1}^1=\int B_{xx}^2\,dx+\kappa\pi\).
Therefore \(\int B_x B_{xxx}\,dx=\kappa\pi\), and
\(C=-\frac14\int B_{xx}^2\,dx-\kappa\pi/2\).
This gives (20) by (18) and (19). The boundary products with \(B B_{xxx}\) vanish.

### Exact parametrization

Fix \(\tau_0>15/4\) and put \(\omega=(4\tau_0/15)^{1/4}>1\), so \(C=-2\omega^4\). First take \(h\ne0\). Since \(B_{xxx}\) decreases strictly from positive infinity to negative infinity by (19), it has exactly one zero. Use \(ds=dx/\sqrt B\), center \(s=0\) at that zero and put
\[
 r=\omega s,\qquad q(r)=B_{xx}/(2\omega^2),\qquad z(r)=\sqrt B .
\]
For the remainder of this section primes on \(q,z\) denote \(r\)-derivatives. Direct differentiation gives
\[
 q''=(q^2-1)/2,\qquad q(0)=d_0,\quad q'(0)=0,\quad -1<d_0<1,
 \qquad z''=q z. \tag{21}
\]
Indeed \((B_{xx})_{ss}=B_x B_{xxx}/2+B B_{xxxx}=B_{xx}^2/4+C/2\), and \(z_{ss}=B_{xx}z/2\). The bound on \(d_0\) follows from \(C\) at the center. We write \(d_0\) for this initial value to distinguish it from the earlier log derivative \(d\).

For a chosen \(d_0\), let \(q(r;d_0)\) denote the even solution in (21), let \(Y=\partial_{d_0}q\), and let \(R_0\) be its first positive turning time for \(q\). The first integral
\[
 (q')^2=(d_0-q)\left[1-\frac{d_0^2+d_0q+q^2}{3}\right]
\]
shows that \(q\) decreases to \(q_-=(-d_0-\sqrt{12-3d_0^2})/2<-1\) in finite time \(R_0\). Two independent solutions of the Jacobi equation in (21) are \(Y,q'\), since both come from differentiating the oscillator, and \(Y(0)=1,\ Y'(0)=0,\ q''(0)<0\). Thus
\[
 z=z_0(Y+t q'),\qquad z_0>0,\quad t\in\mathbb R. \tag{22}
\]
Each such Jacobi field has exactly one zero in \((0,R_0)\) and one in \((-R_0,0)\). Indeed put \(w=-q'>0\) on \((0,R_0)\), \(a_0=(1-d_0^2)/2\) and \(F_0=Y/w\). The Wronskian gives
\[
 F_0'=-a_0/w^2,\qquad F_0(0+)=+\infty,\qquad F_0(R_0-)=-\infty .
\]
Let \(s(t)\) be the inverse value \(F_0(s(t))=t\). The desired positive interval of (22) is \((-s(-t),s(t))\). Both zeros are simple.

Define
\[
 H(d_0,t)=s(t)+s(-t).
\]
The sole condition on \(d_0,t\) for the fixed level is
\[
 H(d_0,t)=\pi\omega. \tag{23}
\]
Indeed \(dx/dr=z/\omega\), so take \(z_0\) such that the integral of \(z\) on its positive interval is \(2\omega\). The resulting \(B=z^2\) in the coordinate \(x\) with endpoints \(-1,1\) has the required simple zeros, \(B_{xx}=2\omega^2 q\), and \(T=H/\omega\). Also
\[
 \kappa=\omega^4 z_0(1-d_0^2).
\]
For verification, \(B_x=2\omega z'\), \(B_{xxx}=2\omega^3 q'/z\), and \(q''z-q'z'\) is constant by (21). This gives (19) with the displayed \(\kappa\). Thus \(h\) has two possible signs and its magnitude is fixed. These constructions are smooth in the parameters locally, including in the continuous functions \(p,W\) used above. Indeed with \(\theta=\arccos(-y)\) one has \(r=\omega\theta-s(-t)\) and \(j=z(r)/\sin\theta\), with simple zeros canceled at both ends.

### The travel time has no extra turns

We will show that
\[
 \begin{gathered}
 H(d_0,t)=H(d_0,-t),\qquad \partial_t H(d_0,t)<0\quad(t>0),\\
 H(d_0,0)>R_0(d_0)=\lim_{t\to+\infty}H(d_0,t).
 \end{gathered} \tag{24}
\]
Both \(H(d_0,0)\) and \(R_0(d_0)\) have strictly positive derivative and increase from \(\pi\) to infinity as \(d_0\) goes from \(-1\) to \(1\).

First \(w\) increases up to the time \(s_m\) where \(q=-1\), and then decreases. One has \(F_0(s_m)=\partial_{d_0}s_m>0\), by differentiating \(q(s_m;d_0)=-1\) and using the integral
\[
 s_m=\int_0^1
 \frac{dy}{\sqrt{(1-y)[1+y-(1+d_0)(1+y+y^2)/3]}} .
\]
This is the first-integral formula with \(q+1=(1+d_0)y\), and its derivative is strictly positive. For a given value \(0<v<w(s_m)\) let \(s_1(v)<s_m<s_2(v)\) be the two times with \(w=v\). The corresponding \(q_1,q_2\) satisfy \(q_1^2+q_1q_2+q_2^2=3\), hence \(q_1q_2<1\). Therefore \(|w'(s_2)|>w'(s_1)>0\) since \(w'=(1-q^2)/2\). It follows that
\[
 \frac{d}{dv}\big[F_0(s_1)+F_0(s_2)\big]
 =-\frac{a_0}{v^2}\left[\frac1{w'(s_1)}+\frac1{w'(s_2)}\right]<0 .
\]
The sum is positive at the common maximum by the \(s_m\) calculation, so it is positive everywhere. Consequently \(w(s(-t))<w(s(t))\) for \(t>0\). If \(s(t)\ge s_m\) this is immediate from the decreasing branch. Otherwise the other time of equal \(w\) has \(F_0>-t\), and \(s(-t)\) lies still farther along the decreasing branch. Since \(s'(t)=-w(s(t))^2/a_0\), this proves (24), including the limit from the endpoint values of \(F_0\).

For strict growth of \(H(d_0,0)\), its half is the first zero of \(Y\). Differentiating \(Y''=qY\) with respect to \(d_0\) and integrating the Wronskian gives
\[
 -Y'(s(0))\,\partial_{d_0}Y(s(0))=\int_0^{s(0)}Y^3\,dr>0
\]
where the partial derivative is at fixed time. Thus the first zero has strictly positive derivative. As \(d_0\downarrow-1\), \(q\to-1,\ Y\to\cos r\) on compact time intervals, giving the stated lower limit.

For \(R_0\) set \(v=q+1,\ P(v)=v\sqrt{1-v/3}\), and let \(g\) be the inverse on \(-1<v<2\). Then \(P'>0,\ P''<0,\ P'''<0\) there, so \(g'''>0\) by differentiating the inverse. With \(D_0=P(1+d_0)\), energy gives
\[
 R_0=\int_0^1\frac{g'(D_0 y)+g'(-D_0 y)}{\sqrt{1-y^2}}\,dy.
\]
The derivative is strictly positive since \(g''\) increases. This integral tends to \(\pi\) at the lower end. At the upper end \(s_m\) diverges by the displayed integral for \(s_m\) as \(d_0\uparrow1\), so both \(R_0\) and \(H(d_0,0)\) diverge. This proves all the claims in (24).

### The two affine endpoints

There are therefore unique \(-1<d_{\min}<d_{\max}<1\) with \(H(d_{\min},0)=R_0(d_{\max})=\pi\omega\). The locus (23) is one smooth arc. For \(d_{\min}<d_0<d_{\max}\) there are two opposite \(t\)'s, meeting at \(t=0,\ d_0=d_{\min}\) and tending to \(\pm\infty\) at \(d_{\max}\). The gradient of \(H\) is everywhere nonzero on the arc by (24) and the positive derivative at \(t=0\).

In (22) as \(t\to+\infty\) or \(-\infty\), the positive intervals tend to \((-R_0,0)\) or \((0,R_0)\), respectively. The normalization \(\int z\,dr=2\omega\) gives \(z_0\to0\) and \(z\) tends, after the corresponding translation of the left endpoint, to a positive multiple of \(q'\) or \(-q'\) on that half-period. This convergence holds in all fixed smooth norms in \(r\) by the formula, and the limiting endpoint zeros are simple. Hence \(h\to0\), and the two limits are reflected affine solutions of (19) since \(\kappa\to0\). They are distinct since \(q\) is nonconstant and monotone on a half-period.

For \(h=0\) directly, the complete family of solutions of (19) with \(T=\pi\) is
\[
 B=(1-x^2)(D_1-E_1 x),\qquad
 D_1=(T_\zeta/\pi)^2,\quad E_1=D_1\zeta,\qquad
 T_\zeta=\int_0^\pi(1+\zeta\cos v)^{-1/2}\,dv,\quad |\zeta|<1 .
\]
These formulas follow by integrating \(B_{xxxx}=0\) and imposing both zeros and the length. Here
\[
 e:=(\mu_+-\mu_-)/15=E_1,\qquad
 -15 C/8=(15/4)D_1^2(1+3\zeta^2). \tag{25}
\]
The function \(T_\zeta\) is even with strictly positive derivative for \(\zeta>0\), by pairing opposite cosines in its differentiated integral. Thus \(e\) has strictly positive derivative on the whole interval, and the level has nonzero derivative with respect to \(e\) at both solutions of our fixed \(\tau_0>15/4\). These are exactly the two limits found above. Each sign of \(h\) gives one arc joining them. Together the arcs are a circle in the limiting variables \(p,W,\mu_\pm,h\). The parametrization and its endpoint extension are continuous also in \(\mathcal Y\) for \(W\), by the smooth formulas in the angle \(\theta\).

## 4. Uniform continuation of the limiting circle

We now show that for every sequence \(\tau_l\to\tau_0>15/4\) the entire order-\(n\) fiber is one circle for large \(l\). All references to convergence of inputs use the varying norms of Section 2. The limiting circle is inserted into these spaces with \(\xi=0\).

### Linearized limiting equations

The following two kernel facts are needed.

* At \(h\ne0\) the linearized equations (17), (18) at fixed level have a one-dimensional kernel, tangent to the arc of fixed sign.
* At \(h=0\), linearize (17) alone, holding \(h\) and the endpoint difference \(e\) in (25) fixed. The kernel in \(p,W,\mu_\pm\) is zero.

Here are details ensuring that the explicit solution formulas suffice also for linearized uniqueness. A solution of the linearized (17) gives a variation \(\dot X\) by integrating \(\dot j=j\dot p\), with \(\dot X\) zero at both ends by normalization. Since \(\dot p\) is continuous, \(\dot X=O(1-|y|)\). Differentiate \(B(X)=A j^2\) at fixed \(x\) using this change of coordinates. The resulting \(\dot B\) vanishes at both ends and has \(\dot T=0\). In the interior the ordinary chain rule gives the linearized (19), since all the equations and their linearizations are smooth there. In particular
\[
 \dot B_{xxxx}=-\dot\kappa B^{-3/2}+\tfrac32\kappa B^{-5/2}\dot B .
\]
As \(\dot B=O(1-|x|)\), this gives \(\dot B_{xxx}=O((1-|x|)^{-1/2})\) and continuous \(\dot B_{xx}\) up to the ends. Thus the integrations by parts for (20) remain valid after differentiation, and \(\dot{\mathcal T}_\infty=-15\dot C/8\). These calculations can be made by first varying \(p,U,h\) linearly and using normalized \(e^p\) for the Jacobian. The residuals of (17) then have zero first variation, and the chain rules on compact interior intervals give exactly the asserted identities. For the length, differentiation inside the integral is allowed by \(\dot B=O(1-|x|)\) and \(B\asymp 1-x^2\), or directly by the phase relation.

If \(h=0,\ \dot h=0\), then \(\dot B\) is a cubic through the two endpoints. By the nonsingular length equation and (25), \(\dot T=\dot e=0\) force \(\dot B=0\). At \(h\ne0\) with the level fixed, \(\dot C=0\) so \(\omega\) is fixed to first order. The center of (21) is a simple zero of \(B_{xxx}\). Centering there to first order, the linearized oscillator and Jacobi equations have just the initial variations \(\dot d_0,\dot t,\dot z_0\) by ordinary initial value uniqueness. The variation of \(q'(0)\) is zero by the centering. The endpoint locations in \(r\) vary according to the simple zeros of \(z\), so the length condition imposes \(dH(\dot d_0,\dot t)=0\). For clarity, the endpoint variation can be seen directly in the phase variable, where
\[
 z=\sin\theta\,j,\qquad r=\omega\theta+r_{\rm left}.
\]
At fixed \(\theta\) the variation of this \(z\) vanishes at both ends, so the linearized zeros in \(r\) are exactly shifted by \(\dot r_{\rm left}\). The condition \(\int z\,dr=2\omega\) then fixes \(\dot z_0\) uniquely. Finally \(\kappa=\omega^4 z_0(1-d_0^2)\) fixes \(\dot h\) since \(h\ne0\). In both cases \(B\) determines \(X,j\) by the phase integral with the left endpoint fixed, and then \(U,W,\mu_\pm\) by (17), (19). The same reconstruction determines their variations. This proves the zero-kernel assertion in the affine case and the upper bound one in the non-affine case. The latter bound is attained by differentiating the explicit smooth arc, whose derivative is nonzero since the initial values \(d_0,t\) are recovered by the centered coordinate construction.

### Local continuation away from the affine vertices

Fix a limiting point with \(h\ne0\). Choose a bounded real linear functional \(\ell\) of \(p,W,\mu_\pm,h\) nonzero on the arc tangent, using just the sup norm on \(p\), the \(L^2\) norm on \(W\), and the scalar norms. Such a functional exists since these quantities distinguish all variations. Use the equations
\[
 p-p_*=0,\quad W-W_*=0,\quad
 \mathcal L=0,\quad \mathcal T_l-\tau_l=0,\quad \rho=0,\quad \ell=\ell_0 . \tag{26}
\]
At the limiting point with \(\ell_0\) its own coordinate, the residuals tend to zero by Section 2. The derivatives there are invertible with uniformly bounded inverses for all sufficiently large \(l\). Indeed they are compact perturbations of the identity on (12), after identifying the four scalar rows with the four scalar coordinates. Compactness of the derivatives of the compact maps follows also by approximation by difference quotients on the unit ball. It suffices by the Fredholm alternative to show a uniform lower bound. If it failed, there would be unit variations with images tending to zero. By the normalized variation argument of Section 2 a subsequence converges in the varying norms to a solution of the linearized (17), (18), with \(\dot\ell=0\). From (15) also \((10/3)h\dot\xi=0\), since \(\xi=0\). The kernel fact just proved forces all components to vanish, contradicting norm one.

The uniform derivative bounds of Section 2 now give an ordinary implicit function chart of fixed size. Explicitly subtract the residual multiplied by the inverse derivative at the limiting point. The derivative of this iteration has norm at most \(1/2\) on a sufficiently small fixed ball by the uniform second derivative bound. The value at the center moves by less than half the radius for large \(l\) and \(\ell_0\) sufficiently close to the chosen value. Thus the solutions in a neighborhood are a single continuous analytic arc, and every sequence of solutions tending to the chosen point is on that arc eventually. One can take the chart to consist of the image of an open interval of the specified coordinate, within the contraction ball. The center-coordinate solution converges in the varying norms to the chosen limit.

### Local continuation at an affine vertex

At either affine limit take \(e=(\mu_+-\mu_-)/15\) as in (25). First solve
\[
 p-p_*=0,\qquad W-W_*=0,\qquad \mathcal L=0,\qquad
 (\mu_+-\mu_-)/15=e \tag{27}
\]
for \(p,W,\mu_\pm\), with parameters \(e,h,\xi\). Their base values are \(e=e_0\) at the vertex, \(h=\xi=0\). The same compactness and inverse argument using the second kernel fact gives a uniform implicit chart on fixed complex neighborhoods. Here the linearization in the unknowns holds \(h,\xi\) fixed. To see uniform holomorphic dependence, apply the contraction just described on a complex ball, reducing the parameter neighborhood using the uniform derivative bounds. The real inverse at the center extends to a complex inverse with bounded norm.

On this chart the exact affine family supplies a root of the mode equation for
\[
 h=h_{A,l}(e,\xi),\qquad h_{A,l}\longrightarrow0
\]
uniformly on a smaller complex neighborhood. Indeed use
\[
 Q=b(1+\xi/l)(T_\zeta/\pi)^2(1-x^2)(1-\zeta x),\qquad
 G=(1-\bar b)/3+\bar b\,\zeta x,\qquad
 \bar b=b(1+\xi/l)(T_\zeta/\pi)^2.
\]
For \(\zeta\) close to the limiting tilt in (25) the phase change is uniformly analytic in the parameters by the inverse argument in [PHASE_COORDINATES.md](PHASE_COORDINATES.md#the-affine-root-and-the-remaining-scalar-equation), now about a fixed \(|\zeta|<1\). The real angular derivative is strictly positive on the closed angular interval there. Use \(L=2-2G+(Q f_x)_x\) to compute \(U\). In fixed smooth norms \(F\to1-D_1+3E_1 x,\ U\to5F_{\rm lim}/2\) in \(x\), since \(Q=O(b)\) and \(f=O(b)\) on this family. Hence the endpoint difference tends to the one in (25) with derivatives, so \(\zeta\) can be solved analytically in terms of \(e,\xi\) on a uniform neighborhood. The projection \(\langle\eta\sqrt j F\rangle\) tends to zero there by the uniform smooth bounds, giving the claimed \(h_{A,l}\). The affine \(W\) converges at the base point in the varying norms, since \(\eta\) has bounded \(\mathcal Z_l\) norm. All these affine inputs lie in the chart of (27) after shrinking neighborhoods, by the same estimates. The affine identity \(\rho(e,h_{A,l}(e,\xi),\xi)=0\) holds also on the complex neighborhood.

Put \(z=h-h_{A,l}(e,\xi)\), with this use of \(z\) confined to the affine chart. By subtracting the affine value in (15) and applying Cauchy estimates to its holomorphic error we get
\[
 \rho(e,h_{A,l}+z,\xi)/z=b\lambda\xi+O(l^{-1/2})
\]
on a smaller fixed neighborhood, including the removable value at \(z=0\), with the same error bound for first derivatives. Thus there is exactly one additional sheet there, with \(\xi=\xi_l(e,z)=O(l^{-1/2})\) holomorphic by a scalar contraction. At \(z\ne0\) it gives non-affine profiles. To check that all nearby affine inputs use the indicated affine family, any such inputs converging to the vertex have \(j\to j_{\rm lim}\) uniformly and \(a\to0\), hence \(B(X)=(1+a)A j^2\) converges uniformly to the limiting cubic in \(x\). Its affine coefficients must tend to \(D_1,E_1\), so the affine inversion applies. In particular by taking suitably small neighborhoods all affine inputs in the chart use this same root.

Solve finally \(\mathcal T_l=\tau_l\) on the additional sheet for \(e\) as a function of \(z\). The \(e\)-derivative at \(e_0,z=0\) tends to the nonzero derivative in (25). For detail, there the profile is affine, \(\xi_l(e,0)=o(1)\), and the displayed smooth affine limits inserted into (14) give convergence to (25) as a function of \(e\) on a complex neighborhood. This uses only the quadratic expansion in (14), with \(k_{\rm tar}=O(b^2)\), so does not require that the affine input already have the target level. Cauchy estimates give the derivative convergence. The residual at the center tends to zero, and a uniform scalar implicit chart follows. This produces one regular arc through the affine point, on the additional sheet. It contains every nearby non-affine solution of the target level and every nearby resonance of that level. For the latter assertion, a fixed-\(l\) resonance is a limit of non-affine solutions with levels allowed to vary. The factored mode equation and (27) are independent of the level, so the factored equation also holds at the resonance. Conversely the affine point on the arc is a limit of non-affine solutions and is therefore a resonance.

### Joining the charts

For each point of the limiting circle we have constructed a connected open arc of exact solutions with the required level, on the additional sheet at the affine vertices. These charts have the following overlap property. For each center there is a relatively open neighborhood of it on the limiting circle such that any sequence of genuine order-\(n\) profiles tending to a point of that neighborhood eventually belongs to its chart. This follows by choosing the neighborhood strictly inside the uniform uniqueness ball and the allowed coordinate interval. Here \(n=l-3\) varies along the sequence. The limiting circle varies continuously as inputs in (12), uniformly in \(l\), by the explicit formulas in Section 3. For the affine charts the same uniqueness property holds for non-affine solutions and their affine limits using the factored equation.

Take a finite cover by these neighborhoods. Its intersection graph is connected since the limiting circle is connected. For any two intersecting neighborhoods take a common limiting point. The center-coordinate solutions from the chart constructed at that point converge to it, hence belong to both chosen arcs for all sufficiently large \(l\). This use of uniqueness does not presume their exact order. Off the affine vertices these solutions are non-affine, since a sequence of affine inputs with a limit in (17) must have \(h=0\) by the cubic formula and smooth affine convergence. At the affine vertices they lie on the additional sheet as just proved. Therefore the union of the finitely many arcs is connected for large \(l\).

This union contains the entire order-\(n\) fiber. Otherwise choose missing points along a subsequence. The compactness of Sections 1 and 2 gives a further subsequence converging in the varying norms, with \(\xi\to0\) by (3). Its limit is on the circle by (17)–(25), contradicting the neighborhood property. Conversely the order is locally constant on this union for each fixed \(l\), using persistence at non-affine profiles and [local completeness](BIFURCATION.md) at the affine vertices. None of its arcs contains an affine solution except the specified resonance when present. There exist genuine order-\(n\) profiles by [fixed-level continuation](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant), since \(K<K_n\). Thus the whole union has precisely the desired order. The parameter topology is the smooth profile topology there, by the reconstruction formulas and the inverse phase change, continuous at each fixed smooth profile with simple endpoints.

The resulting fiber is compact by [fixed-order compactness](COMPACTNESS.md), connected and locally an open interval at every point. It is therefore a circle. Its two affine vertices are the two resonances at this level. The two complementary arcs are distinguished by the sign of \(G'''(-1)\) by [the fixed-level path theorem](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant). Reflection exchanges them at even orders and preserves each at odd orders. In the latter case it exchanges the two ends of each arc and hence has precisely one fixed point on that arc. This proves the claimed list.

The argument applies to every convergent sequence of levels with finite limit \(\tau_0>15/4\). Combining with [the uniform window](PHASE_COORDINATES.md) and sequential compactness of the remaining bounded levels proves (1).

## 5. The complete family on a bounded strip

There is also a description as the angular constant varies. Fix \(C_*>15/4\). For every sufficiently large \(n\), the order-\(n\) space with its resonances adjoined and
\[
 K\ge K_*\exp(-C_* b^2)
\]
is a **closed disk**, with boundary the fiber at equality. There is exactly one critical point of \(K\) on this disk, its nondegenerate maximum. On the disk, reflection is conjugate to a half-turn for even \(n\) and to reflection across a diameter for odd \(n\). Thus in either case the quotient is also a disk.

First, for \(\tau\le15/4+\delta\) with \(\delta>0\) sufficiently small, the proof of [the uniform phase theorem](PHASE_COORDINATES.md) describes the entire sublevel in a chart with strictly concave \(k\). Its boundary lies strictly inside the chart. Radial projection about the maximizer with radius divided by the boundary radius gives a closed disk. This parametrization is equivariant for the indicated linear reflection action in the chart, since the maximizer is fixed and the boundary invariant.

On any closed remaining band \(15/4+\delta\le\tau\le C_*\), the level is a regular coordinate on a smooth two-dimensional surface for all sufficiently large \(l\). To see this, the inverse arguments in (26) and after (27) work also with \(\tau_l\) as an additional free coordinate. The sole explicit level dependence is the analytic level equation (14) with \(k_{\rm tar}\) prescribed by \(\tau_l\). Thus the two local parameters are \((\tau,\ell_0)\) in the first case and \((\tau,z)\) after affine division. These are ordinary smooth charts for fixed \(l\), with smooth overlap maps by the projections and implicit functions. They parametrize precisely the nearby order-\(n\) space by local completeness, including along its affine curve. If the assertion failed along any sequence of orders, take a convergent subsequence of levels and then a limiting point by Sections 1 and 2. The uniform uniqueness neighborhood at that point gives the asserted chart for each sufficiently late member of the subsequence, a contradiction. One can slightly enlarge the band in both directions within \(\tau>15/4\).

For each such fixed order the band is compact by [compactness with a positive cutoff](COMPACTNESS.md). Choose a smooth metric and average it under reflection. Reflection is smooth in the phase charts, since in \(y\) it reverses the interval, exchanges the two endpoint parameters and multiplies \(h\) by \((-1)^l\). The invariant vector field \(\nabla\tau/|\nabla\tau|^2\) has \(d\tau/ds=1\) along its flow. By compactness the flow starting at the inner boundary extends to the outer boundary and the reverse flow returns every point to the inner one. Thus the band is equivariantly a product of its inner circle and an interval. Attaching this product to the first disk gives precisely the asserted disk and actions.
