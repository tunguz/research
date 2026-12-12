# A uniform classification window on the scale of the AdS deficit

This note strengthens the level-set theorem of [HIGH_ORDERS.md](HIGH_ORDERS.md). Use the notation there, in particular \(l=n+3,\ b=10/(3l(l+1)-8),\ k=\log(K/K_n)\).

**Theorem.** There is an absolute \(c_*>0\) such that for every sufficiently large \(n\) the full order-\(n\) fiber, with its affine resonances adjoined, is a circle below \(M_n\), one point at \(M_n\), and empty above \(M_n\), throughout
\[
 \boxed{\qquad k\ge-c_* l^{-4}.\qquad} \tag{1}
\]
The same [list after deleting affine points and taking reflection](HIGH_ORDERS.md#deleting-resonances-and-taking-reflection) holds on this whole strip. In particular, if \(N(K)\) is the first feasible non-affine order, then for some absolute \(\eta_*>0\) this gives the complete fibers for **every** order
\[
 N(K)\le n\le (1+\eta_*)N(K)
\]
when \(K\) is sufficiently close to \(K_*=32/729\).

We use a change of coordinate adapted to the oscillation phase. It leaves the second derivative coefficient of the flux equation fixed up to one scalar. The scalar can be treated as an independent variable and is already small by the spectral length estimate of [HIGH_ORDERS.md, Section 2](HIGH_ORDERS.md#2-confinement-at-near-critical-levels). The [symbolic checks](verify_bounded_deficit.py) verify the Jacobian and flux transformations. The reduction recovers one power of \(l\) in the radius of the analytic chart.

## 1. The phase coordinate

Set \(B=Q/b,\ T=\int_{-1}^1dx/\sqrt B\). Define \(y\) and the positive Jacobian \(j\) by
\[
 y=-\cos\left(\frac{\pi}{T}\int_{-1}^x\frac{d\hat x}{\sqrt{B(\hat x)}}\right),
 \qquad x=X(y),\qquad j=X',\quad d=j'/j,\quad
 1+a=(\pi/T)^2 .
\]
For smooth profiles with simple zeros of \(B\) this is a smooth diffeomorphism up to the ends. Indeed the phase distance from an endpoint is the square root of the \(x\)-distance times a smooth positive function, by scaling the integration variable. Conversely the \(y\)-distance is the square of that phase distance times a smooth positive function of its square.

For the rest of the note \(A=1-y^2,\ \mathcal D v=-(Av')'\), primes are in \(y\) unless specified, and \(\langle\cdot\rangle\) and the function norms are in \(y\). Write \(f,u\) for the log variables of [HIGH_ORDERS.md, (2)](HIGH_ORDERS.md#1-notation-and-the-reduced-equations) composed with \(X\). One has
\[
 B=(1+a)A j^2,\qquad
 B_{xx}=(1+a)(-2+3A'd+2A (d'+d^2)).
\]
Thus the \(Q\) equation becomes
\[
 (A^{3/2}j')'=\frac{\sqrt A\, j}{1+a}
       \left[a+\frac{3m}{b}(e^f-1)\right]. \tag{2}
\]
Write \(\overline v=\langle\sqrt A\,v\rangle/\langle\sqrt A\rangle\). For \(g=f-\langle f\rangle\), the zero integral of the right side of (2) determines the constant term exactly,
\[
 c=\langle f\rangle=\log(1-ab/(3m))-\log\left(\frac{\overline{j e^g}}{\overline j}\right). \tag{3}
\]
Once this condition holds, integrate (2) from the nearer endpoint and divide by \(A^{3/2}\) to recover \(j'\). Normalize \(\langle j\rangle=1\) and use \(X(y)=-1+\int_{-1}^y j\). For small \(a,\|f\|_\infty\) and \(j\) uniformly close to one,
\[
 \|\sqrt A\,d\|_\infty+\|d\|_1\lesssim |a|+b^{-1}\|f\|_2 . \tag{4}
\]
Indeed the \(L^2\) norm of \(\sqrt A\) between the nearer endpoint and \(y\) is \(O(A(y))\). For continuous \(f\), \(d\) extends continuously to each endpoint by the integral formula.

With \(\lambda=l(l+1),\ \alpha=2(1-m),\ \beta=2(1-2m)\), the rest of the system is
\[
 \begin{aligned}
 u''&=d u'-(u')^2+3u'f'-3(f')^2,\\
 b(\lambda-\mathcal D)f
   &=\alpha u+N+b a\mathcal D f-b(1+a) A d f',\\
 N&=2m R(f)+\alpha R(u-3f),\qquad R(v)=e^v-1-v,\\
 \beta e^k\langle j e^{3f-2u}\rangle&=2-4m\langle j e^f\rangle .
 \end{aligned} \tag{5}
\]
These follow by the chain rule, in particular \((Q f_x)_x=b(1+a)(-\mathcal D f+A d f')\). On smooth real data with \(1+a>0\), equations (2)–(5) imply the original equations by reversing the change of coordinate and using the flux closure in [HIGH_ORDERS.md](HIGH_ORDERS.md). Indeed \(B=(1+a)Aj^2\) gives \(T=\pi/\sqrt{1+a}\), recovering the defining phase.

## 2. A uniform chart of radius proportional to \(b\)

We retain the graph norm of [HIGH_ORDERS.md](HIGH_ORDERS.md), using a subscript \(\mathcal X\) here to distinguish it from the coordinate \(X\). The second space controls the derivative of the concave log variable. Put
\[
 \|f\|_{\mathcal X}=\|f\|_2+l^{-2}\|\mathcal D f\|_2,\qquad
 \|u\|_{\mathcal Y}=\|u\|_\infty+\|u'\|_1+\|\sqrt A\,u'\|_2.
\]
Take \(\mathcal X\) as the completion of polynomials and \(\mathcal Y\) to be the absolutely continuous functions of finite displayed norm, a Banach space by convergence of derivatives in both indicated norms. We use \(\|\sqrt A f'\|_2+\|f\|_\infty\lesssim l\|f\|_{\mathcal X}\).

For a locally integrable \(q\) with \(\|Aq\|_1<\infty\) let \(\mathcal P q\) be its second primitive orthogonal to \(1,y\). Let \(\Pi_{\rm hi}\) project to Legendre degrees at least \(l/2\), and \(\eta=\eta_l=\sqrt{2l+1}\,P_l\). We will need
\[
 \|\mathcal P q\|_{\mathcal Y}
 +l\|\Pi_{\rm hi}\mathcal P q\|_2+l^{3/2}|\langle\eta\mathcal P q\rangle|
 \lesssim\|Aq\|_1. \tag{6}
\]
At a source point \(v\) the Dirichlet Green kernel has \(\mathcal Y\) norm \(O(A(v))\). For example if \(v\) is near \(1\), the derivative has size \(O(1-v)\) to the left of \(v\), and \(O(1)\) to its right where the integral of \(A\) is \(O((1-v)^2)\). The other endpoint is the reflection. Subtracting the affine projection costs a bounded factor. For normalized Legendre degree \(i\ge2\) the coefficient is bounded by \(C i^{-3/2}\|Aq\|_1\), exactly as in [HIGH_ORDERS.md, (12)–(13)](HIGH_ORDERS.md#operator-bounds), using the double endpoint zeros of the Dirichlet second primitive of \(\eta_i\). These statements follow first with compactly supported sources and then by approximation in the indicated weighted integral. Summing squares proves (6).

### Projected equations

Choose fixed small constants \(\delta,\gamma>0\), first \(\delta\) and then \(\gamma\) sufficiently small compared with \(\delta\). Put \(r=\gamma b\), and use a complex polydisk
\[
 |a|\le\delta/l,\qquad |t|,|h|\le r .
\]
In this note the coefficients \(t=3\langle y f\rangle,\ h=\langle\eta f\rangle\) use the phase coordinate. Set \(g=t y+h\eta+F\), where \(F\) is orthogonal to \(1,y,\eta\), and solve (2)–(3) to define \(j\) and \(f=c+g\). Denote by \(\Pi_{01}\) the projection to degrees \(0,1\) and by \(\mathcal R\) the multiplier \(1/[b(\lambda-\mu_i)]\) off degrees \(0,1,l\), with multiplier zero on those three degrees. As before, \(\|\mathcal R\|_{L^2\to\mathcal X}\lesssim l\), with an absolute bound below degree \(l/2\). Write
\[
 U_*=\mathcal P(d u'-(u')^2+3u'f'-3(f')^2),\qquad
 D_*=\alpha U_*+N+b a\mathcal D f-b(1+a) A d f'.
\]
Solve for \(F,u\) by iteration of
\[
 F_{\rm new}=\mathcal R D_*,\qquad
 u_{\rm new}=\frac b\alpha[\lambda c+(\lambda-2)t y]+U_*-\Pi_{01}D_*/\alpha . \tag{7}
\]
At a fixed point the sole differential residual is \(\rho=\langle\eta D_*\rangle\).

We give details of uniform contraction. On \(\|F\|_{\mathcal X}+\|u\|_{\mathcal Y}\le C_1 r\) for a fixed large \(C_1\), the log in (3) is defined near one and
\[
 |c|\lesssim b|a|+\|g\|_2,\qquad
 \|\sqrt A\,d\|_\infty+\|d\|_1\lesssim r/b,\qquad
 \|f\|_{\mathcal X}\lesssim r.
\]
Here \(b|a|\le r\) for all sufficiently large \(l\). The two equations for \(j,c\) are solved simultaneously as follows. For fixed \(g,a\) start with \(\|j-1\|_\infty\le1/4\), compute \(c\) by (3) and use this \(j,c\) on the right side of (2). Integrate to obtain the new \(j\) with mean one. The right side divided by \(\sqrt A\) has \(L^2\) norm \(O(|a|+\|g\|_2/b)\), and the same bound holds for its Lipschitz constant in \(j\) in the sup norm. Indeed the ratio in (3) is \(1+\overline{j(e^g-1)}/\overline j\), so the Lipschitz constant of \(c\) in \(j\) is \(O(\|g\|_2)\). By the integration estimate of (4), this is a contraction of the stated ball for sufficiently small \(\gamma\) and large \(l\), giving analytic \(j,c\).

At fixed \(t,h,a\), varying \(F\) in this contraction gives
\[
 \|\Delta j\|_\infty+\|\sqrt A\,\Delta j'\|_\infty
 \lesssim b^{-1}\|\Delta F\|_{\mathcal X}.
\]
In fact at fixed trial \(j\) the change in \(c\) is \(O(\|\Delta F\|_2)\), hence the change of the source divided by \(\sqrt A\) is \(O(b^{-1}\|\Delta F\|_2)\) in \(L^2\). Absorption gives the displayed estimate. It follows that \(|\Delta c|\le C\|\Delta F\|_{\mathcal X}\) with absolute \(C\), by (3) and \(\|g\|_2/b\) small. Also \(\|\sqrt A\,\Delta d\|_\infty\lesssim b^{-1}\|\Delta F\|_{\mathcal X}\). The weighted \(L^1\) size of the source for \(U_*\) is \(O(l^2 r^2)\). Indeed the term with \(d\) costs \(O((r/b)\|u\|_{\mathcal Y})\) and the derivative squares cost \(O(\|u\|_{\mathcal Y}^2+l^2\|f\|_{\mathcal X}^2)\). Thus
\[
 \begin{aligned}
 \|U_*\|_{\mathcal Y}+\|\mathcal R U_*\|_{\mathcal X}&\lesssim l^2 r^2,\\
 \|N\|_2+\|b(1+a) A d f'\|_2&\lesssim l r^2,\qquad
 \|b a\mathcal D f\|_2\lesssim |a| r .
 \end{aligned} \tag{8}
\]
The first line follows from (6) and the low and high multiplier bounds. The same bounds apply to differences with one factor of \(r\) replaced by \(\|\Delta F\|_{\mathcal X}+\|\Delta u\|_{\mathcal Y}\), by the product rule and the estimates for \(c,d\). These estimates use \(1/b=O(l^2)\).

In particular \(F_{\rm new}\) and the last two terms in \(u_{\rm new}\) have norm \(O((\gamma+\delta)r)\) and Lipschitz bound \(O(\gamma+\delta)\). The first term in \(u_{\rm new}\) is \(O(r+\|F\|_{\mathcal X})\) with Lipschitz bound \(C\|\Delta F\|_{\mathcal X}\) for differences. Thus in the norm \(D\|F\|_{\mathcal X}+\|u\|_{\mathcal Y}\) with fixed sufficiently large \(D\), (7) contracts a ball of radius \(C_1r\) into itself. Choose \(D\) first, \(C_1\) sufficiently large to absorb the value at zero, and then \(\delta,\gamma\) small. Holomorphy and reality follow by iteration. From (6) and (8) we also have
\[
 \rho(a,t,h)=b\lambda a h+O(l r^2) . \tag{9}
\]
Indeed the degree-\(l\) coefficient of \(U_*\) is \(O(l^{1/2}r^2)\).

### The affine root and the remaining scalar equation

For given \(a,t\) in a fixed smaller polydisk there is a corresponding affine profile. To see this, use the affine parameter \(\xi\) and let
\[
 Q=\bar b(1-x^2)(1-\xi x),\quad
 G=\frac{1-\bar b}{3}+\bar b\,\xi x,\qquad
 \bar b=b(1+a)(T_\xi/\pi)^2,\qquad
 T_\xi=\int_0^\pi (1+\xi\cos v)^{-1/2}\,dv.
\]
The formula for \(\bar b\) gives the prescribed \(a\). As in [HIGH_ORDERS.md, (20)](HIGH_ORDERS.md#controlling-the-affine-resonance-curve), the phase map \(X_\xi(y)\) depends analytically on a fixed complex disk of \(\xi\)'s about zero. Here it is independent of \(\bar b\). This dependence holds also in each fixed smooth norm in \(y\), since the analytic angular coordinate change is odd at the endpoints in the angular distances, so taking cosines gives analytic functions of the squared distances. At \(\xi=0\),
\[
 \frac{\partial(t/b)}{\partial \xi}
 =\frac{1+a}{(1-b(1+a))/3}.
\]
The map \(t/b\) vanishes at \(\xi=0\) and has uniformly bounded derivatives in a smaller disk, since the log of \(G/m\) has nonconstant part \(O(b|\xi|)\). Thus the analytic inversion for \(\xi\) is uniform for small \(t/b,a\), with \(|\xi|\lesssim |t|/b\).

Write \(h_A(a,t)\) for the affine coefficient of \(\eta\). The resulting affine changes in \(f,u\) are \(O(b|a|+|t|)\) in every fixed smooth norm, using \(L=2-2G+(Q f_x)_x\). Consequently the corresponding \(F,u\) lie in the contraction ball on shrinking the domain in \(t\) by a fixed factor and taking \(l\) large. Also \(|h_A|\le r/4\) there, and \(\rho(a,t,h_A)=0\) identically. All identities extend from real affine data by analyticity.

The Taylor polynomial of \(h_A\) through degree two at \((0,0)\) vanishes for \(l\ge3\). Indeed \(X_0(y)=y,\ \partial_\xi X_\xi(y)|_0=A(y)/2\), by differentiating the phase integral with \(x=-\cos v\). Through degree two in \(a,\xi\) the affine log \(f\) therefore has degree at most two in \(y\).

Let \(z=h-h_A(a,t)\). By subtracting the value at \(h_A\) in (9), dividing by \(z\) and using the Cauchy derivative bound on the holomorphic error, we get
\[
 \Psi(a,t,z)=\rho(a,t,h_A(a,t)+z)/z=b\lambda a+O(l r)
\]
on fixed smaller disks in \(t,z\). The division is removable at \(z=0\). On \(|a|\le\delta/(2l)\) the error has \(a\)-derivative \(O(l^2r/\delta)=O(\gamma/\delta)\). Thus \(a\mapsto a-\Psi/(b\lambda)\) is a contraction of this disk into itself for sufficiently small \(\gamma/\delta\), since \(b\lambda\to10/3\). This gives the unique additional sheet \(a=a(t,z)\) on a polydisk of radius a fixed small multiple of \(b\).

For real parameters, (4) and \(r/b=\gamma\) small ensure \(j=1+O(\gamma)\), and \(Q\) from (2) has simple zeros. To justify regularity directly, \(f,u,d\) are continuous, and in \(x\) the primitive \(Q f_x\) has continuous derivative and vanishes at the endpoints by finite weighted derivative energy. Thus \(f_x\) is continuous up to the endpoints. The function \(v=e^u\) solves the linear equation \(v_{xx}=3 f_x v_x-3 f_x^2 v\) in the interior by (5), first in the weak sense since \(u'\) is locally square integrable. It extends with continuous first derivative to the closed interval by the ordinary linear equation with continuous coefficients. The original equations now give smoothness by iteration. These steps preserve smooth parameter dependence, for example by taking the initial derivative of \(v\) at an interior point using local integration of (5) where the derivatives are square integrable. The linear initial value problem and the integral formulas then apply up to the endpoints. Equivalently all these steps can be performed in \(y\) with \(j\) supplied by (2), which gains a derivative when \(f\) gains one.

The real chart gives actual solutions by (5). At \(z\ne0\) these are non-affine. To rule out an affine solution outside the inversion disk for \(\xi\), note that \(\|G-m\|_{L^2(dx)}\lesssim r\) by \(j=1+O(\gamma)\) and the bound on \(f\). For affine \(G\) this forces both \(|\bar b-b|\) and \(\bar b|\xi|\) to be \(O(r)\), hence \(|\xi|=O(\gamma)\). At \(z=0\) the solutions are affine limits. As in [HIGH_ORDERS.md, Section 3](HIGH_ORDERS.md#solving-off-the-resonant-mode), the order is \(n\) by local completeness and persistence, and reflection acts by
\((t,z)\mapsto(-t,(-1)^l z)\). Indeed reflection preserves \(T\), replaces \(X(y)\) by \(-X(-y)\) and preserves the affine root construction. Uniqueness in the two contractions covers every sufficiently small non-affine solution satisfying
\[
 \|f\|_{\mathcal X}+\|u\|_{\mathcal Y}\le c b,\qquad
 |a|\le\delta/(4l) \tag{10}
\]
for a fixed sufficiently small \(c>0\). In fact (2) and the normalization give \(\|j-1\|_\infty\lesssim (|a|+b^{-1}\|f\|_2)\|j\|_\infty\) by the same integration estimate as in (4), prior to dividing by \(j\). Absorption therefore places every such \(j\) inside the first contraction ball. For such real solutions the affine comparison has \(|h_A(a,t)|\lesssim |t|\) since \(h_A(a,0)=0\), so \(z\) is also small. Resonances satisfying strict bounds are covered by approximation using local bifurcation.

### Uniform analytic bound and curvature

On the complex chart, the mean identities in (5) give
\[
 k=\mathcal B\langle j f\rangle+O(r^2)=O(b^2),\qquad
 \mathcal B=3-\frac{4m}{\alpha}-\frac{4m}{\beta}=O(b). \tag{11}
\]
For the first mean integrate the flux equation against \(j\), since \(j'=jd\) and the boundary flux vanishes, or extend the real identity analytically. The second mean is the last row of (5), defining \(k\) analytically near zero. The expansion is exactly [HIGH_ORDERS.md, (19)](HIGH_ORDERS.md#controlling-variation-in-the-transverse-coordinate) with \(\langle j\rangle=1\) and \(\|j\|_\infty\) bounded.

The Hessian at zero still tends to
\[
 \operatorname{diag}(-25/8,-320/\pi^2).
\]
Here is the coordinate check. Near the seed, for each fixed \(l\), the old and new charts parametrize the same sheet, by [local completeness](BIFURCATION.md) and the uniqueness statements of the reductions. The derivative of the change to the old coordinates is the identity, since the seed log \(f\) vanishes and the affine subtractions have zero derivative. The first variation of \(f\) in a unit direction at the origin therefore has \(\mathcal X\) norm \(O(1)\) by [HIGH_ORDERS.md, (17) and (22)](HIGH_ORDERS.md#4-the-transverse-curvature). The first variation of \(a\) is \(O(l)\) by its analytic disk bounds. By (2)–(4), the first variations of \(j\) and \(X\) are then respectively \(O(b^{-1})\) and \(O(A/b)\), using the two fixed endpoint values of \(X\).

Consequently the second derivative of the coordinate change is \(O(l/b)\). In detail, the difference of the second variations of the same log represented in the two coordinates consists of twice the product of the first variation of \(X\) with the derivative of the first variation of \(f\), up to sign. The \(L^2\) norm of this product is \(O(l/b)\) by the weighted derivative bound. Projection to \(y,\eta\) costs a bounded factor. The new affine subtraction vanishes through second order as proved above, and the old subtraction in [HIGH_ORDERS.md](HIGH_ORDERS.md) likewise has no quadratic term by the elementary log expansion of an affine \(G\). Since the gradient of the old \(k\) is \(O(l^{-9/2})\), the correction to its Hessian is \(O(l^{-9/2}l/b)=o(1)\). This gives the asserted limit.

By (11), third derivatives on a fixed smaller disk are \(O(b^{-1})\). The Hessian is therefore uniformly negative definite on a real disk of radius \(\epsilon_0 b\) with \(\epsilon_0>0\) fixed sufficiently small. On its boundary \(k\le-c_1 b^2\) for some \(c_1>0\) at all sufficiently large \(l\), since \(k(0,0)=0\) and \(l^{-9/2}=o(b)\).

## 3. Capturing the whole fiber

It suffices to show that for every sequence \(l\to\infty\) of order-\(n\) profiles with \(k\ge-o(b^2)\), the profiles eventually lie strictly inside the last disk with scaled coordinates tending to zero. Otherwise a diagonal sequence with the same lower bound would contradict this property, so some fixed lower bound \(k\ge-c_2 b^2\) suffices for all sufficiently large \(l\).

Use the quantity \(\sigma\) of [HIGH_ORDERS.md, Section 2](HIGH_ORDERS.md#2-confinement-at-near-critical-levels), still defined in the original coordinate. By [rigidity at the sharp bound](BRANCH_TOPOLOGY.md#the-sharp-asymptotic-constant) we have \(\sigma=o(1)\). The estimates in that section of [HIGH_ORDERS.md](HIGH_ORDERS.md) preceding (5), and its spectral proof of (7), use just this smallness and the order. They give
\[
 B/(1-x^2)=1+O(\sigma),\quad
 |a|\lesssim l^{-2}\sigma\log l,\quad
 \|f\|_{\mathcal X(x)}+\|u\|_{\mathcal X(x)}\lesssim b\sigma , \tag{12}
\]
where \(\mathcal X(x)\) denotes the analogous untransformed graph norm. To compare norms, the angular distance to either endpoint in the phase coordinate differs by a relative \(O(\sigma)\) from the original angular distance, by integrating \(B^{-1/2}\) and using the factor \(T/\pi\). Thus \(A(y)/(1-x^2)=1+O(\sigma)\), and \(j=1+O(\sigma)\) by the defining Jacobian identity. In particular
\[
 \|f\|_2+\|u\|_2\lesssim b\sigma,\qquad
 \|\sqrt A f'\|_2+\|\sqrt A u'\|_2\lesssim l b\sigma .
\]
The sup norms tend to zero by (12), so (4) gives \(\|\sqrt A d\|_\infty\lesssim\sigma\). Using \((Q f_x)_x=-2+2G+L=O_{L^2}(b\sigma)\) and the chain rule in (5) gives \(\|\mathcal D f\|_2\lesssim \sigma+l b\sigma^2\), hence \(\|f\|_{\mathcal X}\lesssim b\sigma\). Finally project \(u\) off degrees zero and one using (6) and its equation. The result is
\[
 \|u\|_{\mathcal Y}
 \lesssim b\sigma+\sigma\|u\|_{\mathcal Y}+l^2 b^2\sigma^2 .
\]
Absorption gives \(\|u\|_{\mathcal Y}\lesssim b\sigma\). Thus (10) holds strictly, and \(|t|+|z|=o(b)\) as required.

Take \(c_*\) small enough that (1) implies \(k>-\min(c_1,c_2)b^2\). The strict concavity and boundary gap now give the full level description by exactly the [radial argument and reflection rule](HIGH_ORDERS.md#5-global-maxima-and-the-level-sets).

For the stated consequence, let \(N=N(K)\). The [transition law](BRANCH_TOPOLOGY.md#which-orders-are-possible-near-the-extremal-value) gives \(N^4\log(K_*/K)\to125/3\), while \(l^4\log(K_*/K_n)\to125/3\). Thus uniformly for \(N\le n\le(1+\eta_*)N\),
\[
 l^4\log(K/K_n)\ge -\frac{125}{3}\big[(1+\eta_*)^4-1\big]+o(1).
\]
Choose \(\eta_*\) so the constant on the right is greater than \(-c_*\). This proves the assertion. Neither the size of the admissible constants nor a classification of orders arbitrarily far above \(N(K)\) follows from this local phase reduction.
