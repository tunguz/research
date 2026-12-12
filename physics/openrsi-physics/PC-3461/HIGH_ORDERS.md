# Global maxima and all fibers near the high AdS resonances

Use the normalized volume interval \([-1,1]\) with \(\Lambda=-1,\ c=1\). The two axes are initially ordered. As in [the mode bounds](BRANCH_TOPOLOGY.md), the order-\(n\) space includes its affine resonances. Removing these gives precisely the non-affine profiles with \(n\) interior zeros of \(G'''\). Let \(K_n\) denote the homogeneous resonance value, \(M_n\) the global supremum on the non-affine profiles, and \(l=n+3\).

**Theorem.** For all sufficiently large \(n\) the following hold.

* At even orders \(M_n=K_n\). Only the homogeneous seed attains this level in the space with resonances adjoined.
* At odd orders exactly one profile attains \(M_n\). It is even in \(x\), non-affine, and has \(G'''(-1)<0\). Moreover
  \[
   \boxed{\displaystyle\lim_{\substack{n\to\infty\\ n\ \mathrm{odd}}}
    l^9\log\frac{M_n}{K_n}=\frac{21125}{108}.} \tag{1}
  \]
* There exists an absolute \(c_0>0\) such that for **every** \(K\ge K_n\exp(-c_0 l^{-6})\) the entire order-\(n\) fiber, with its resonances, is a circle below \(M_n\), a point at \(M_n\), and empty above \(M_n\).

Consequently \(M_n\) is eventually strictly increasing. At each sufficiently large even order the non-affine range is exactly \((0,K_n)\), and at each sufficiently large odd order it is \((0,M_n]\). In particular, sufficiently near \(K_*=32/729\) the feasible non-affine orders form an unbroken tail. These conclusions do not specify a finite onset index. They allow additional components farther down the fibers.

The proof first uses the mode equation to confine **every** profile near these levels. A uniform reduction to two coordinates then gives a strictly concave angular constant on a disk containing all the confined profiles. The asymptotic gain in (1) comes from the linear and quadratic variations in one transverse coordinate. Some algebra and constants can be checked with [verify_high_orders.py](verify_high_orders.py).

## 1. Notation and the reduced equations

Put
\[
 \lambda=l(l+1),\qquad A=1-x^2,\qquad
 b=\frac{10}{3\lambda-8},\qquad m=\frac{1-b}3,\qquad
 \alpha=2(1-m),\quad \beta=2(1-2m).
\]
Thus the reference solution is \(G=m,\ Q=bA,\ P=m\alpha,\ K_n=m^3\alpha^2\beta\). Unadorned \(m,b\) always denote these reference values. Write \(\langle\,\cdot\,\rangle\) for uniform average in \(x\), use this measure in \(L^2\) norms, and write
\[
 \mathcal D f=-(Af')',\qquad
 (\mathcal I f)''=f,\quad (\mathcal I f)(\pm1)=0,\qquad
 R(v)=e^v-1-v.
\]
The Legendre polynomials \(P_j\) normalized by \(P_j(1)=1\) have eigenvalues \(\mu_j=j(j+1)\) for \(\mathcal D\). Put \(\eta_j=\sqrt{2j+1}\,P_j,\ \eta=\eta_l\). We use the graph norm
\[
 \|f\|_X=\|f\|_2+l^{-2}\|\mathcal D f\|_2
\]
on the completion of polynomials. The corresponding series converge uniformly since \(|P_j|\le1\) and
\[
 \sum_{j\ge0}\frac{2j+1}{(1+\mu_j/l^2)^2}=O(l^2).
\]
In particular \(\|f\|_\infty\lesssim l\|f\|_X\), and integration by parts gives \(\|\sqrt A f'\|_2\lesssim l\|f\|_X\). We use absolute implied constants throughout, independent of \(l\). The polynomial bound follows, for instance, from the derivative of \(P_j^2+A(P_j')^2/\mu_j\) as in [the even-order calculation](EVEN_ORDERS.md).

Define
\[
 f=\log(G/m),\quad u=\log(G^2 P/(m^3\alpha)),\quad k=\log(K/K_n),
 \qquad L=P/G,\quad J=K/(GP^2).
\]
Thus \(L=\alpha e^{u-3f},\ J=\beta e^{3f-2u+k}\). By the [logarithmic equations](MATCHING.md#1-logarithmic-variables-and-necessary-bounds) or [the even-order calculation](EVEN_ORDERS.md), we have
\[
 \begin{aligned}
 Q&=bA+6m\mathcal I(e^f-1),\\
 u''&=-(u')^2+3u'f'-3(f')^2,\\
 b(\lambda-\mathcal D)f&=\alpha u+N+6mH(e^f-1,f),\\
 N&=2mR(f)+\alpha R(u-3f),\qquad H(g,f)=-[(\mathcal I g) f']',\\
 \beta e^k\langle e^{3f-2u}\rangle&=2-4\langle G\rangle .
 \end{aligned} \tag{2}
\]
The third row is \((Q f')'=-2+2G+L\), since \(b\lambda=3\alpha-2m\). These equations suffice for smooth real solutions when \(Q>0\) inside with simple endpoint zeros and \(K>0\). Indeed set \(D=6G+L+J-4,\ e=(Q u')'-D\). Substituting the first three equations gives
\[
 e'=-(2u'-3f')e.
\]
The last equation and \(\langle L\rangle=2-2\langle G\rangle\) give \(\langle e\rangle=0\). Hence \(e=0\), supplying the other logarithmic flux equation and the energy constraint.

## 2. Confinement at near-critical levels

Here and below estimates at large orders refer to the space with resonances adjoined. Suppose \(k\ge-\varepsilon,\ 0\le\varepsilon\le l^{-6}\). Define
\[
 b^2\sigma^2=\|G-m\|_2^2+\|L-\alpha\|_2^2+\|J-\beta\|_2^2,\qquad B=Q/b.
\]
We prove
\[
 \boxed{\displaystyle
  b\sigma+\|f\|_X+\|u\|_X\lesssim l^{-4}\log l+\sqrt\varepsilon .} \tag{3}
\]
The [sharp asymptotic bound and rigidity at equality](BRANCH_TOPOLOGY.md#the-sharp-asymptotic-constant) first give \(\sigma=o(1)\). Indeed \(n^4(1-K/K_*)\to125/3\), and the same rigidity limit holds at the homogeneous seeds. This argument applies along every sequence with the specified level bound. The uniform coefficient bounds in that proof keep \(G,L,J\) in a fixed compact positive interval. We have
\[
 B=A+6\mathcal I(G-m)/b,\qquad
 \|B''-A''\|_2\le6\sigma,\qquad \|B-A\|_{C^1}\lesssim\sigma.
\]
In particular \(B/A=1+O(\sigma)\). By linearizing the three logarithms in \(k=3\log(G/m)+2\log(L/\alpha)+\log(J/\beta)\) with a strictly negative quadratic remainder on that compact interval, and using the mean identities, we obtain
\[
 k\le\frac{\mathcal B}{m}\langle G-m\rangle-c b^2\sigma^2,\qquad
 \mathcal B=3-\frac{4m}{\alpha}-\frac{4m}{\beta}
 =\frac{25\lambda}{(\lambda-1)(\lambda+4)}\asymp b. \tag{4}
\]
Here and below \(c,C\) can denote different positive absolute constants. In particular
\(\langle G-m\rangle/b\ge c\sigma^2-C\varepsilon/b^2\).

The two fluxes \((B f')'\) and \((B u')'\) are \(O(\sigma)\) in \(L^2\) by their source formulas. So are \(f',u'\), by integrating from the nearer endpoint, dividing by \(B\) and applying the Hardy averaging inequality. Explicitly \(v(y)=y^{-1}\int_0^y h\) satisfies \(\|v\|_2\le2\|h\|_2\) on a bounded interval starting at zero, by integrating \((yv^2)'=2vh-v^2\). Hence \(\|\mathcal D f\|_2+\|\mathcal D u\|_2\lesssim\sigma\), using bounded \(B'\) and \(A/B\). Both \(L^2\) norms of the functions themselves are \(O(b\sigma)\), giving the same bound in \(X\).

### Length from below

Let \(T=\int_{-1}^1B^{-1/2}\,dx\). By convexity, twice integrating by parts with \((\sqrt A)''=-A^{-3/2}\), and using the zero endpoint values of \(B-A\), we have
\[
 T-\pi\ge-\frac12\int_{-1}^1 (B-A) A^{-3/2}\,dx
       =\frac3b\int_{-1}^1 (G-m)\sqrt A\,dx . \tag{5}
\]
The discarded endpoint products are \(O(\sqrt A)\). Set \(h=\sqrt A-\pi/4\). Since \(u''\le0\) by (2), \(\langle h u\rangle\ge0\). Indeed the even part of \(u\) and \(h\) are both nonincreasing on \([0,1]\), and \(h\) has mean zero. Test \(b\lambda f=\alpha u+N-b(B f')'\) against \(h\). Now
\[
 |\langle h (B f')'\rangle|
 =|\langle (B h')' f\rangle|
 \lesssim\langle |f|/\sqrt A\rangle
 \lesssim b\sigma\sqrt{\log l}.
\]
The last estimate uses Cauchy–Schwarz off the two tails of length \(l^{-2}\), and \(\|f\|_\infty\lesssim l b\sigma\) on those tails. The boundary terms vanish since \(Bh'\) tends to zero. Both \(N\) and \(G-m-mf\) are \(O(b^2\sigma^2)\) in \(L^1\). Inserting into (5) and using (4) gives, after absorbing \(O(b\sigma^2)\),
\[
 T-\pi\ge c\sigma^2-C(\varepsilon/b^2+b\sigma\sqrt{\log l}). \tag{6}
\]

### Length from the oscillation mode

We claim
\[
 |T-\pi|\lesssim l^{-2}\sigma\log l. \tag{7}
\]
Use the [Liouville transformation](BIFURCATION.md#4-the-admissible-part-of-each-curve) with the present \(B\), and the regular mode \(w\) of order \(n\). In fact \((Q^4w')'=(6-28G)Q^3w\), and \(6-28G=-10/3-(14/3)b B''\), exactly as for an affine resonance. Write
\[
 s(x)=\int_{-1}^x B^{-1/2}\,dx,\qquad \theta=\pi s/T,\qquad y=B^{7/4} w.
\]
In the \(\theta\) coordinate, \(y\) is the eigenfunction of index \(n\), starting at zero, of the Dirichlet problem
\[
 -y_{\theta\theta}+V_B y=E y,\quad
 V_B=(T/\pi)^2\,35\left(\frac{(B')^2}{16B}-\frac{B''}{12}\right),\quad
 E=(T/\pi)^2\,\frac{10}{3b}.
\]
At \(A\) one has \(V_A=35(\cot^2\theta/4+1/6)\) and \(E_A=10/(3b)=\lambda-8/3\). Put \(W=V_B-V_A,\ \delta=\min(\theta,\pi-\theta)\). The crucial cancellation at the endpoints gives
\[
 |W|\lesssim \sigma/\delta+|(B-A)''(x)| . \tag{8}
\]

Here are details. At the left endpoint set \(v=x+1,\ \nu=B'(-1)=2+O(\sigma)\). Compare with \(B_0=\nu v-v^2\) up to \(v=1\). Twice integrating the difference yields
\[
 |B-B_0|\lesssim \sigma v^{3/2},\qquad |B'-B_0'|\lesssim\sigma\sqrt v,
 \qquad |s-s_0|\lesssim \sigma v,\qquad
 s_0=2\arcsin\sqrt{v/\nu}.
\]
For \(B_0\) the unscaled potential equals \(V_A(s_0)\). The first two bounds give an error \(O(\sigma/\sqrt v+|(B-A)''|)\) in replacing the actual unscaled potential by this one. Replacing \(s_0\) by \(s\) in \(V_A\) costs \(O(\sigma/\sqrt v)\), since \(s,s_0\asymp\sqrt v\) and \(V_A'=O(s^{-3})\) there. Finally \(T/\pi=1+O(\sigma)\), and the term \(35/(4s^2)\) is unchanged in form under the rescaling. The smooth remainder in \(V_A\) costs \(O(\sigma)\). The same reasoning using distance from the right endpoint proves (8). For each individual smooth \(B\), \(W\) is bounded, since the same estimates with a finite sup bound for \(B''-A''\) give errors \(O(v^2),O(v),O(v^{3/2})\) in the first three comparisons.

In particular for any fixed small \(a_0>0\) we have
\[
 \int_0^\pi \delta |W|\,d\theta\lesssim\sigma,\qquad
 \int_{\delta\ge a_0/l}|W|\,d\theta\lesssim \sigma\log l,\qquad
 \int_{\delta<a_0/l}\delta |W|\,d\theta\lesssim \sigma/l . \tag{9}
\]
Indeed \(\delta\asymp\sqrt A,\ d\theta\asymp dx/\sqrt A\) and Cauchy–Schwarz applies to \(B''-A''\). Constants here may depend on \(a_0\).

For completeness, consider the forms with potentials \(V_A+v_0 W,\ 0\le v_0\le1\), on \(H^1_0(0,\pi)\). The inverse square terms are controlled by the Hardy inequality above and compactness into \(L^2\) gives discrete spectrum. The eigenvalues are simple. The Wronskian of two eigenfunctions for the same eigenvalue is constant and tends to zero on a sequence approaching zero, since the functions are \(O(\sqrt\theta)\) there and the derivatives are square integrable. The index assertion for \(y\) follows from its \(n\) simple interior zeros. Restricting the form to functions vanishing at these \(n\) points gives a lower bound \(E\) for the quotient by integration against the positive solution on each nodal interval. Explicitly the form minus \(E\) there is \(\int y^2 |(v/y)'|^2\,d\theta\) for compactly supported test functions \(v\), so the inequality extends by density. Conversely the \(n+1\) restrictions of \(y\) extended by zero give a subspace with quotient \(E\). This proves the index by min–max.

For all \(v_0\) the eigenvalue of index \(n\) is \(\omega^2\asymp l^2\) by min–max, since \(\int |W|v^2\lesssim\sigma\int|v'|^2\) by (9) and \(|v|^2\le\delta\int|v'|^2\). Its real eigenfunction \(Y\), of unit \(L^2(d\theta)\) norm, satisfies
\[
 |Y(\theta)|^2\lesssim\min(1,l\delta).
\]
To see this, \(\int |Y'|^2\lesssim l^2\). On \(\delta\ge a_0/l\), the positive quantity \(Z=Y^2+(Y'/\omega)^2\) satisfies \(|(\log Z)'|\le |V_A+v_0 W|/\omega\). Its integral bound and the bounded integral of the right side give \(Z\lesssim1\) there. On \((0,a_0/l)\) test the equation against \(Y\), bounding the term at \(a_0/l\) by \(O(l)\) from the preceding estimate. This gives
\[
 \int_0^{a_0/l}|Y'|^2\le
 C l+\left[\omega^2(a_0/l)^2+\int_0^{a_0/l}\theta|W|\,d\theta\right]
       \int_0^{a_0/l}|Y'|^2 .
\]
Here \(V_A\ge0\), and the term at zero vanishes along a sequence by square integrability as for the Wronskian. Fix \(a_0\) sufficiently small and then take \(l\) large to absorb the bracket. The endpoint estimate follows by Cauchy–Schwarz, with the same proof at the right endpoint.

The eigenvalue derivative in \(v_0\) is \(\int W Y^2\,d\theta\). Indeed normalized eigenfunctions converge in \(L^2\) up to sign under small changes of \(v_0\), by compactness, min–max continuity and simplicity. Testing the two equations against each other's eigenfunctions now gives the derivative by taking the difference quotient, using bounded \(W\) for each fixed profile. By (9) its absolute value is \(O(\sigma\log l)\). Integrating proves (7). Combining (6) and (7) gives \(\sigma\lesssim l^{-2}\log l+\sqrt{\varepsilon}/b\), completing (3).

## 3. A two-coordinate reduction uniform in the order

The next goal is a real analytic chart, with bounds on its complex extension. On a disk of radius a fixed small multiple of \(l^{-3}\) we construct the additional sheet as a graph using the coordinates
\[
 t=3\langle x f\rangle,\qquad z=\langle \eta f\rangle-h_A(c,t),\qquad
 c=\langle f\rangle.
\]
Here \(h_A(c,t)\) is the coefficient \(\langle\eta f\rangle\) on the affine solution with the specified \(c,t\). We write \(t\) for this log coefficient and \(\xi\) for the affine parameter of [BIFURCATION.md](BIFURCATION.md). We prove on this disk
\[
 |k(t,z)-k(t,0)|+|k(t,0)|\lesssim l^{-6}. \tag{10}
\]
This complex bound is used for Hessian control. All real non-affine solutions and resonances sufficiently small in the scaled norm \(l^3(\|f\|_X+\|u\|_X)\) lie on the sheet.

### Operator bounds

The elementary estimates needed for (2) are
\[
 \begin{aligned}
 \|H(g,f)\|_2&\lesssim l^2\|g\|_2\|f\|_X,\\
 \|H(g,f)\|_2&\lesssim l\|g\|_2\|f\|_X
       &&\text{if \(g\) is supported in degrees \(j\ge l/2\)}.
 \end{aligned} \tag{11}
\]
Indeed for \(V=\mathcal I g/A\),
\(\|V\|_\infty+\|\sqrt A\,V'\|_\infty\lesssim\|g\|_2\). This follows by expanding \(\mathcal I g\) at either endpoint as its linear term plus \(O(\|g\|_2 d^{3/2})\) with derivative error \(O(\|g\|_2 d^{1/2})\), where \(d=1-|x|\), and using \(\|(\mathcal I g)'\|_\infty\lesssim\|g\|_2\). Now \(H=V\mathcal D f-A V'f'\). For the second estimate, for \(j\ge2\) one has
\[
 \mathcal I P_j=\frac{A^2 P_j''}{\mu_j(\mu_j-2)},\qquad
 \|\mathcal I\eta_j/A\|_\infty\lesssim j^{-3/2}. \tag{12}
\]
The first identity is in [the Legendre product calculation](EVEN_ORDERS.md#a-legendre-product-identity). For the bound use \(A P_j''=2xP_j'-\mu_j P_j\), and \(|P_j'|\le\mu_j\) by integrating the Legendre equation from the nearer endpoint. Summing by Cauchy–Schwarz gives the extra factor \(l^{-1}\) in \(\|V\|_\infty\).

Write \(\mathcal J(g,f)\) for the unique second primitive of \(g'f'\) orthogonal to \(1,x\), and \(\Pi_{\rm hi}\) for projection to degrees \(j\ge l/2\). Then
\[
 \|\mathcal J(g,f)\|_\infty\lesssim l^2\|g\|_X\|f\|_X,\qquad
 \|\Pi_{\rm hi}\mathcal J(g,f)\|_2\lesssim l\|g\|_X\|f\|_X . \tag{13}
\]
The Dirichlet Green kernel at source \(x\) is bounded by \(A(x)\). Thus the primitive with zero endpoint values is bounded by \(\int A|g'f'|\), and subtracting its affine projection costs a fixed factor. For each \(j\ge2\), \(\mathcal I\eta_j\) has double endpoint zeros. Hence \(\langle\eta_j\mathcal J(g,f)\rangle=\langle(\mathcal I\eta_j)g'f'\rangle\), and (12) gives the second estimate by summing squares. These proofs extend by density to \(X\).

For the reduction it is convenient to use \(\mathcal J\) also when an input is \(u\). We record the requisite stronger estimate
\[
 \|\mathcal J(g,f)\|_X\lesssim l^2\|g\|_X\|f\|_X. \tag{14}
\]
Indeed \(\|g'\|_2+\|\sqrt A g'\|_\infty\lesssim\|\mathcal D g\|_2\) by the Hardy averaging inequality and integration from the nearer endpoint. Consequently \(\|A g'f'\|_2\lesssim l^4\|g\|_X\|f\|_X\), and the same bound holds for the sup norm of the derivative of the primitive, by estimating \(\int |g'f'|\).

### Solving off the resonant mode

Let \(\mathcal R\) multiply the degree-\(j\) coefficient by \(1/[b(\lambda-\mu_j)]\) except in degrees \(0,1,l\), where it is zero. Its \(L^2\to X\) norm is \(O(l)\), and is \(O(1)\) on degrees \(j<l/2\), directly from the multipliers. In particular \(\mathcal R\mathcal J\) has bilinear norm \(O(l^2)\) by (13). Take
\[
 r=\gamma l^{-3}
\]
with fixed sufficiently small \(\gamma>0\). In the complex polydisk \(|c|,|t|,|h|\le r\) solve
\[
 f=c+t x+h\eta+F,\qquad u=u_0+u_1 x+U
\]
with \(F\) orthogonal to \(1,x,\eta\) and \(U\) orthogonal to \(1,x\). Define
\[
 U_*=-\mathcal J(u,u)+3\mathcal J(u,f)-3\mathcal J(f,f),\qquad
 D_*=\alpha U_*+N+6mH(e^f-1,f).
\]
Write \(\Pi_{01}\) for projection to \(1,x\). The fixed point equations are
\[
 U=U_*,\qquad
 u_0+u_1x=\frac b\alpha[\lambda c+(\lambda-2)t x]-\Pi_{01}D_*/\alpha,
 \qquad F=\mathcal R D_* . \tag{15}
\]
They solve the first differential equation for \(u\) and all degrees of the flux equation except \(l\). The sole residual is
\[
 \rho(c,t,h)=\langle\eta D_*\rangle,\qquad |\rho|\lesssim l^2 r^2. \tag{16}
\]
In (15), use the prescribed \(c,t,h\) on the right and iterate the unknowns. On \(\|f\|_X+\|u\|_X\le C_1 r\) with a fixed large \(C_1\), the nonlinear terms in (15) are \(O(l^3 r^2)\) and are Lipschitz with constant \(O(l^3 r)\). These follow from (11)–(14), \(\|N\|_2+\|e^f-1-f\|_2\lesssim l r^2\) by the embedding, and the corresponding difference bounds. Thus for \(\gamma\) small the map is a contraction into the ball. The fixed point is holomorphic by locally uniform iteration and real on real data.

For affine \(G=m(1+v+w x)\) the map \((v,w)\mapsto (c,t)\) given by \(f=\log(1+v+w x)\) has derivative the identity at zero and is independent of \(l\). Its inverse is analytic on a fixed disk. The affine graph \(h_A(c,t)\) therefore satisfies
\[
 h_A(c,0)=0,\qquad |h_A(c,t)|\lesssim |t|^2,
\]
by projecting away the constant and linear terms. These affine solutions satisfy (15) within the contraction ball. Indeed \(Q=bA+6m\mathcal I(v+w x)\) and \(L=2-2G+(Q f')'\) give functions with changes \(O(r)\) in each fixed smooth norm, and positive real \(Q/A\) and \(L\) there since \(r\ll b\). The affine formulas give \(\rho(c,t,h_A(c,t))=0\), also on the complex disk by analyticity.

Factor the residual using
\[
 \Psi(c,t,z)=\rho(c,t,h_A(c,t)+z)/z .
\]
This is holomorphic on a fixed smaller polydisk with bound \(O(l^2r)\). Its linear part is
\[
 \Psi_1=(6-\lambda)c+D_l\langle\eta^3\rangle z,\qquad
 D_l=m+9\alpha/2+(6m-3\alpha)\frac{\lambda}{\lambda-2}
   =\frac{(\lambda-6)(13\lambda-8)}{(\lambda-2)(3\lambda-8)} . \tag{17}
\]
Indeed the linearizations of \(f,u\) are \(c+t x+h\eta,\ (b/\alpha)(\lambda c+(\lambda-2)t x)\). At quadratic order the term in \(ch\) has coefficient \(2m-3b\lambda+9\alpha-3m\lambda=6-\lambda\), using \(\mathcal I 1=-A/2\). The term in \(th\) vanishes by parity. The \(h^2\) coefficient follows from
\(\langle(\mathcal I\eta)(\eta')^2\rangle=\lambda\langle\eta^3\rangle/(\lambda-2)\)
by [the Legendre product identity](EVEN_ORDERS.md#a-legendre-product-identity). All terms independent of \(h\) vanish to this order by the affine root. There is no constant or linear term in \(\rho\).

Divide \(\Psi\) by \(\lambda-6\). Its derivative in \(c\) at zero is \(-1\), and on a sufficiently small fixed fraction of the polydisk it differs from \(-1\) by less than \(1/2\), by the Cauchy bounds. The derivatives in \(t,z\) are bounded by absolute constants there. Thus the map \(c\mapsto c+\Psi/(\lambda-6)\) gives, by contraction in a disk of radius a fixed fraction of \(r\), a unique holomorphic solution \(c=c(t,z)\) for \(|t|,|z|\) below another fixed fraction of \(r\).

On real data in this chart \(Q/A=b+O(r)>0\), and \(k\) is given by the last equation of (2), with the log chosen near zero. The solutions are smooth. Indeed \(f,u\) are continuous, and \(Q f'\) is an interior primitive of the continuous source by (2). Its endpoint limits vanish since \(\sqrt A f'\in L^2\). Division of the primitive by the simple-zero function \(Q\) gives continuous \(f'\). To see regularity of \(u\), initially (14) gives \(u'\in L^2\), so \(u''\in L^1\) by (2). Thus \(u'\) is continuous up to the endpoints, and now both equations bootstrap to all orders. These arguments give analytic dependence in each fixed smooth norm. Indeed the maps yielding the source and the integrable second derivative are analytic into continuous functions and \(L^1\), respectively. Integration, division after factoring the common endpoint zero, and the subsequent differentiations of the equations preserve analytic dependence in the improved norms. Equation (2) therefore reconstructs genuine profiles.

For \(z\ne0\) they are non-affine by the affine parametrization. For \(z=0\) they are limits of such profiles, hence affine resonances by [local completeness](BIFURCATION.md#3-existence-regularity-and-local-uniqueness). The order on the two connected half-disks is \(n\) by local completeness near the seed and persistence of simple zeros with nonvanishing endpoint mode. Along \(z=0\) the resonance order is likewise \(n\). Conversely every non-affine solution with \(l^3(\|f\|_X+\|u\|_X)\) sufficiently small is captured, by uniqueness in (15) and the factored equation. If \(z=0\), uniqueness in (15) would force it to be affine. Every sufficiently small resonance is captured as well by approximation by non-affine profiles, using [local bifurcation](BIFURCATION.md). Reflection acts by \((t,z)\mapsto(-t,(-1)^l z)\), by uniqueness and Legendre parity. In particular \(k\) is invariant.

### Controlling variation in the transverse coordinate

We show that \(\rho\) is affine in \(h\) up to \(O(l r^2)\) on its original polydisk. First (15) gives
\[
 \|(1-\Pi_{\rm hi})F\|_X\lesssim l^2r^2,\qquad
 e^f-1=(c+t x)+g_{\rm hi}+g_{\rm err},
\]
where \(g_{\rm hi}=\Pi_{\rm hi} f,\ \|g_{\rm hi}\|_2=O(r),\ \|g_{\rm err}\|_2=O(l^2r^2)\). With \(v=c+t x\), (11) now gives
\[
 H(e^f-1,f)=H(v,f)+O_{L^2}(l r^2+l^4 r^3)
           =H(v,f)+O_{L^2}(l r^2).
\]
By (13), (15) and the resolvent bounds,
\[
 F=6m\mathcal R H(v,v+h\eta+F)+O_X(l^2 r^2).
\]
The linear operator acting on \(F\) has norm \(O(l^3r)<1/2\). Dropping the error gives an affine function \(F_{\rm lin}\) of \(h\) at distance \(O_X(l^2r^2)\) from \(F\). Consequently
\[
 \rho(c,t,h)=6m\langle\eta H(v,v+h\eta+F_{\rm lin})\rangle+O(l r^2),
\]
since \(l^4r^3=O(lr^2)\), \(\|\Pi_{\rm hi}U_*\|_2\lesssim lr^2\) and \(\|N\|_2\lesssim lr^2\). Subtract the value at the affine root before dividing by \(z\). The Cauchy derivative estimate on the holomorphic error gives
\[
 |\Psi(c,t,z)-\Psi(c,t,0)|\lesssim l r,\qquad
 |c(t,z)-c(t,0)|\lesssim r/l. \tag{18}
\]
The second estimate uses the contraction in \(c\). As elsewhere, a fixed shrink of the polydisk is understood.

The mean identities in (2) imply
\[
 k=\mathcal B c+O(r^2). \tag{19}
\]
Indeed \(\langle e^f\rangle=1+c+O(r^2)\) by the \(L^2\) bound and small sup norm, and the same argument applies to the two angular exponentials. The last equation of (2) first gives \(k=O(r)\). Expand both means to first order, taking twice the change of the \(L\)-mean divided by \(\alpha\) plus the change of the \(J\)-mean divided by \(\beta\) to eliminate \(\langle u\rangle\). These arguments are valid on the complex disk. Since \(\mathcal B\lesssim l^{-2}\), (18) gives the transverse part of (10).

### Controlling the affine resonance curve

We prove \(|k(t,0)|\lesssim |t|^2\) on a complex disk of radius a fixed fraction of \(r\), and compute its quadratic coefficient. Use \(B_\xi=A(1-\xi x)\) and the affine resonance formulas
\[
 G=m(\xi)+b(\xi)\xi x,\qquad m(\xi)=(1-b(\xi))/3,\qquad
 b(\xi)=10/(3E_n(\xi)).
\]
Here \(E_n(\xi)\) is the eigenvalue on the natural Liouville interval from [BIFURCATION.md](BIFURCATION.md#4-the-admissible-part-of-each-curve), so \(b(0)=b\). We justify the estimate
\[
 \frac{b(\xi)}b=1+\left(\frac38+O(l^{-2})\right)\xi^2+O(\xi^4) \tag{20}
\]
on a complex disk of radius independent of \(l\).

Indeed set \(x=-\cos v\). The rescaled coordinate is
\[
 \theta=\frac{\pi}{T_\xi}\int_0^v(1+\xi\cos w)^{-1/2}\,dw,\qquad
 T_\xi=\pi(1+3\xi^2/16+O(\xi^4)).
\]
The change and its inverse are analytic jointly near the compact real interval at \(\xi=0\), by the analytic inverse theorem. The rescaled potential \(V_{B_\xi}\) of Section 2 differs from \(V_A\) by a bounded analytic function, \(O(|\xi|)\) uniformly in \(\theta\). Indeed at zero the coordinate change is odd with slope \((\pi/T_\xi)(1+\xi)^{-1/2}\) in \(v\), and the analogous statement holds at \(\pi\) using \(-\xi\) and the two endpoint distances. Inserting into the potential gives Laurent term \(35/(4\delta^2)\), independent of \(\xi\), with an even analytic remainder at either endpoint. This proves the asserted uniform holomorphic bound by compactness.

For clarity, the eigenvalue of the rescaled operator near \(E_A=\lambda-8/3\) is analytic and \(E_A+O(\xi^2)\) uniformly. The unperturbed eigenvalues have gaps bounded below by a fixed positive constant, by the explicit spectrum in [BIFURCATION.md](BIFURCATION.md#1-the-statement). On the orthogonal complement of the corresponding unit eigenfunction \(p\), the unperturbed operator minus \(E_A\) therefore has a uniformly bounded inverse. Write the new eigenfunction as \(p+v_1\) with \(v_1\perp p\), its eigenvalue as \(E_A+d\), and the bounded perturbation as \(W_\xi\). Project \(W_\xi(p+v_1)\) onto \(p\) to determine \(d\), and apply the indicated inverse to the complementary projection of \(d v_1-W_\xi(p+v_1)\) to solve for \(v_1\). This is a contraction on the unit ball for small \(|\xi|\), with \(d=O(|\xi|)\). For real \(\xi\) it gives the eigenvalue of index \(n\) by min–max and the gap. Reflection gives evenness, proving the uniform quadratic bound on a smaller disk. Thus
\[
 (T_\xi/\pi)^2 E_n(\xi)=E_A+O(\xi^2)
\]
with uniformly analytic error. This gives (20).

On this curve
\[
 t=3\langle x \log(G/m)\rangle=(b/m)\xi(1+O(\xi^2)).
\]
The error is uniformly holomorphic by (20) and the power series for \(\log(1+b(\xi)\xi x/m(\xi))\). Hence the map \(\xi\mapsto mt/b\) has an inverse on a fixed small disk with \(|\xi|\lesssim |t|/b\), by contraction or the Cauchy estimates. By the affine formula
\[
 K=K_{\rm hom}(m(\xi))
   \left(1-\frac{b(\xi)^2\xi^2}{m(\xi)^2}\right)
   \left(1-\frac{b(\xi)^2\xi^2}{(1-m(\xi))^2}\right),\qquad
 K_{\rm hom}(q)=8q^3(1-q)^2(1-2q).
\]
Since \((\log K_{\rm hom})'(m)=\mathcal B/m=O(b)\), this gives \(k=O(b^2 \xi^2)=O(t^2)\). It agrees with \(k(t,0)\) near the origin by local completeness, hence on our complex disk by the identity theorem. This finishes (10). The coefficient of \(t^2\) is
\[
 X_l=-\frac{\mathcal B m}{3b}\left(\frac38+O(l^{-2})\right)
          -1-\frac{m^2}{(1-m)^2}\ \longrightarrow\ -\frac{25}{16}. \tag{21}
\]

## 4. The transverse curvature

Write the linear and quadratic terms on the sheet as
\[
 k(t,z)=d_l z+X_l t^2+Y_l t z+Z_l z^2+\cdots.
\]
We prove
\[
 \begin{aligned}
 &d_l=0 &&(l\ \text{odd}),\qquad
 l^{9/2} d_l\longrightarrow D=\frac{1300\sqrt2}{3\sqrt3\,\pi}
       &&(l\ \text{even}),\\
 &Y_l\longrightarrow0,\qquad Z_l\longrightarrow-160/\pi^2 &&\text{along both parities}.
 \end{aligned} \tag{22}
\]
For even \(l\), \(Y_l=0\) by reflection. For odd \(l\) the mixed coefficient in [the even-order calculation, (7)–(9)](EVEN_ORDERS.md#bounding-the-quadratic-form) has absolute value at most \(2/l\) in the unnormalized coordinates. Our normalized \(z\) multiplies that coefficient by \(\sqrt{2l+1}\), and the subtraction of the affine root has no quadratic effect since the gradient vanishes. This proves the mixed bound.

### First variation in \(z\)

Take \(t=0\), so \(h=z\), and expand
\[
 f=zY+z^2 F+z^3 F_3+\cdots,\qquad u=zZ+z^2 U+z^3 U_3+\cdots .
\]
The letters for coefficients in this section are local to this expansion. From (15), (17), (19) we have
\[
 Y=\eta+C_l,\quad Z=(b\lambda/\alpha) C_l,\quad
 C_l=\frac{13\lambda-8}{(\lambda-2)(3\lambda-8)}\langle\eta^3\rangle,\qquad
 d_l=\mathcal B C_l.
\]
For even \(l\), the [Legendre moment formula used in the odd-order calculation](BRANCH_TOPOLOGY.md#the-sign-at-all-odd-orders) gives
\[
 \langle P_l^3\rangle=\frac{(l!)^3}{(3l+1)!}
       \left(\frac{(3l/2)!}{((l/2)!)^3}\right)^2
       \sim \frac{2}{\pi\sqrt3\,l^2}
\]
by Stirling's formula. For odd \(l\) this moment is zero. Thus \(C_l=O(l^{-5/2})\) and \(d_l\) has the asserted limit.

### The second variation and its weak limit

Put \(M=\langle F\rangle\) and
\[
 F^\circ=F-M,\qquad U^\circ=U-(b\lambda/\alpha) M .
\]
Expanding the two angular means as in (19) gives
\[
 Z_l=\mathcal B M+\frac{\mathcal B-3}{2}\langle Y^2\rangle
    -\langle(Z-3Y)^2\rangle-\tfrac12\langle(3Y-2Z+d_l)^2\rangle
    =\mathcal B M-15+o(1). \tag{23}
\]
By the quadratic part of (2) we have
\[
 U''=-3(\eta')^2,\qquad
 b(\lambda-\mathcal D)F^\circ
 =\alpha U^\circ+m Y^2+\tfrac{\alpha}{2}(Z-3Y)^2+6m H(Y,Y). \tag{24}
\]
Here \(F^\circ\) has no degrees \(0,1,l\). The affine part of \(U^\circ\) is determined by projecting the second equation to \(0,1\). It is \(O(l)\), since \(H(Y,Y)=O_{L^2}(l)\) by (11) and \(Y^2=O_{L^2}(\sqrt l)\). The remaining part of \(U^\circ\) is \(-3\mathcal J(\eta,\eta)\). Consequently
\[
 \|U^\circ\|_X+\|F^\circ\|_X=O(l^2)
\]
by (13), (14) and \(\|\mathcal R\|_{L^2\to X}\lesssim l\) with the improved bound on low degrees.

For continuous test functions one has the limits of probability measures
\[
 \eta^2\,\frac{dx}{2}\ \rightharpoonup\ \frac{dx}{\pi\sqrt A},
 \qquad \frac{A(\eta')^2}{\lambda}\,\frac{dx}{2}
     \ \rightharpoonup\ \frac{dx}{\pi\sqrt A}. \tag{25}
\]
For the first, multiplication by \(x\) in the orthonormal Legendre basis has the two off-diagonal coefficients tending to \(1/2\), by the elementary three-term recursion. For any fixed power \(x^j\) the limiting diagonal entry is the constant term of \(((y+y^{-1})/2)^j\), precisely the arcsine moment by \(y=e^{i\theta}\). For the second limit, integrate \((A\eta\eta')'=A(\eta')^2-\lambda\eta^2\) against a polynomial. After dividing by \(\lambda\) the difference is \(O(\lambda^{-1/2})\) by Cauchy–Schwarz. Polynomial approximation proves both limits.

Now in weak \(L^2\),
\[
 \frac{U^\circ}{\lambda}\rightharpoonup u_\infty=\frac6\pi\sqrt A-\frac32,
 \qquad
 \frac{F^\circ}{\lambda}\rightharpoonup v_\infty=\frac25 u_\infty . \tag{26}
\]
Indeed the bounds give weak subsequential compactness. By (24)–(25) the limiting second derivative for \(U^\circ/\lambda\) on the open interval is \(-(6/\pi)A^{-3/2}\) in distributions. The affine part vanishes in the limit, fixing the solution as displayed. Divide the second equation in (24) by \(\lambda\) and test against each fixed polynomial. The nonlinear terms tend to zero, \(b\mathcal D\) on the test polynomial tends to zero, and \(\alpha/(b\lambda)\to2/5\). This proves uniqueness of both limits.

### The cubic solvability equation

Project the cubic part of (2) onto \(\eta\), putting \(T_1=Z-3Y\). This gives
\[
 \begin{aligned}
 0={}&\langle\eta[\alpha U_3+2m YF+(m/3)Y^3+
                 \alpha T_1(U-3F)+(\alpha/6)T_1^3]\rangle\\
 &+6m\langle\eta'[(\mathcal I Y)F'+(\mathcal I(F+Y^2/2))Y']\rangle,\\
 U_3''={}&3Y'U'-6Y' F'.
 \end{aligned} \tag{27}
\]
The coefficient of \(M\) is exactly \(6-\lambda\), just as in (17), since \(\langle\eta\rangle=0,\ Y'=\eta'\) and \(Z\) is constant. The only other term of possible size \(l^4\) is the one containing \(\mathcal I F^\circ\). Specifically,
\[
 (\lambda-6)M
 =6m\langle(\mathcal I F^\circ)(\eta')^2\rangle+O(l^3). \tag{28}
\]
To check the error, \(|\langle\eta U_3\rangle|\lesssim l^{-3/2}\langle A |U_3''|\rangle=O(l^{5/2})\) by (12), (27) and the \(X\) bounds in (24). The ordinary products after removing \(M\) are \(O(l^{5/2})\) by \(\|Y\|_\infty=O(\sqrt l)\) and Cauchy–Schwarz. The two remaining derivative terms are the projections of \(H(Y,F^\circ)\) and \(H(Y^2/2,Y)\), of sizes \(O(l^3)\) and \(O(l^{5/2})\) respectively by (11).

The map \(g\mapsto\mathcal I g/A\) is compact \(L^2\to C^0\), since the high-degree tail has norm \(O(1/j)\) above degree \(j\) by (12). Thus (25)–(28) give
\[
 \lim\frac M\lambda
 =\frac2\pi\int_{-1}^1(\mathcal I v_\infty) A^{-3/2}\,dx
 =-\frac2\pi\int_{-1}^1 v_\infty\sqrt A\,dx
 =\frac35-\frac{32}{5\pi^2}.
\]
The integration by parts uses the same vanishing boundary products as (5). Since \(\lambda\mathcal B\to25\), (23) proves (22).

## 5. Global maxima and the level sets

By (10) and the Cauchy estimates on a fixed fraction of the chart, third derivatives of \(k\) are \(O(l^3)\). By (21)–(22) its Hessian at zero tends to the diagonal matrix with entries \(-25/8,-320/\pi^2\). Thus on a closed real disk
\[
 t^2+z^2\le a^2 l^{-6}
\]
with \(a>0\) fixed sufficiently small, the Hessian is uniformly negative definite. On the boundary \(k\le -c a^2 l^{-6}\) for large \(l\), since \(k(0,0)=0\) and its gradient is \(O(l^{-9/2})\).

Choose \(c_0>0\) small compared to the boundary gap and the constants in (3) and in the uniqueness disks of Section 3. Every order-\(n\) profile with \(k\ge-c_0 l^{-6}\) now lies **inside** this disk, for all sufficiently large \(n\). Indeed \(l^3(\|f\|_X+\|u\|_X)\lesssim(\log l)/l+\sqrt{c_0}\) by (3), and \(|t|+|z|\lesssim\|f\|_X\) by their definitions. Conversely the real disk parametrizes order-\(n\) profiles continuously and injectively, its coordinate inverse being given by the same two projections with the affine subtraction.

There is a unique interior maximizer, which by confinement is global. Every level below that maximum and at or above \(-c_0 l^{-6}\) meets each ray from it once before the boundary, by strict concavity. The radial parameter is continuous by the strictly negative radial derivative there. This proves the claimed circle description including at any level containing affine points. Since \(K=K_n e^k\) and each resonance is approximated by non-affine solutions, the maximum with the resonances included is \(M_n\).

At even \(n\), hence odd \(l\), the vanishing gradient makes the seed the unique maximizer. At odd \(n\), reflection fixes \(z\) and negates \(t\), forcing the unique maximizer to have \(t=0\). Its \(z\) coordinate is positive and \(O(l^{-9/2})\) by (22) and the uniform curvature bound. For bounded real \(\tau\), (10) and (22) give, uniformly,
\[
 l^9 k(0,\tau l^{-9/2})\longrightarrow D\tau-\frac{160}{\pi^2}\tau^2 .
\]
The limiting maximizer is \(\tau=65\sqrt6\,\pi/144\) with value \(21125/108\). Compactness of the rescaled maximizing coordinates and uniqueness give (1), and also convergence of \(l^{9/2}z\) there.

### Deleting resonances and taking reflection

For the stated near-critical strip the complete list is as follows. Reflection identifies points only as indicated by the normalized spherical profile rule.

* For \(K<K_n\) the circle contains two affine resonances, one on each side of \(t=0\) along \(z=0\). Removing them gives two open arcs, one on each side of \(z=0\). At even orders reflection exchanges the arcs. At odd orders it preserves each, with one fixed point on each.
* For \(K=K_n\) at even orders only the affine seed occurs. At odd orders the circle has just one affine point, the seed. Removing it leaves a single open arc with one reflection-fixed point.
* For \(K_n<K<M_n\) at odd orders there is a single non-affine circle with two reflection-fixed points, hence a closed interval after reflection. At \(M_n\) there is just the one even profile.

Indeed \(k(t,0)\) is strictly concave and even on the disk, and \(k(0,z)\) has the just-proved maximum on the fixed axis when \(n\) is odd. At odd orders every non-affine profile on or above \(K_n\) in the list has \(z>0\), by the tangent-plane bound at zero. Throughout the disk off \(z=0\), the sign of \(G'''(-1)\) is \((-1)^n\operatorname{sgn}z\). To see this, the sign is constant on each half-disk by endpoint uniqueness and continuity, and its value near the origin follows from \(\partial_z f=\eta+C_l\) and \(\operatorname{sgn}\eta'''(-1)=(-1)^{l+1}\). This proves the sign at the odd-order maximum. Isometry identifications for further discrete lens labels can be applied separately by [the quotient rule](LENS_SPACES.md).

### Order ranges

The [fixed-\(K\) continuation theorem](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant) supplies non-affine profiles at **every** \(0<K<K_n\). The above list handles all higher levels at sufficiently large orders, giving the claimed exact ranges. From the rational formula for \(K_n\),
\[
 \log(K_{n+1}/K_n)\sim\frac{500}{3}l^{-5}.
\]
Thus (1) implies eventual strict increase of \(M_n\). Since each \(M_n<K_*\) and \(M_n\to K_*\) by [the sharp mode bounds](BRANCH_TOPOLOGY.md), no finite set of initial orders can be feasible sufficiently close to \(K_*\). There the least feasible order is the first with \(M_n>K\) or with \(M_n=K\) and \(n\) odd, and every larger order occurs. This does not determine all the profiles in those higher orders away from the specified near-critical strip.
