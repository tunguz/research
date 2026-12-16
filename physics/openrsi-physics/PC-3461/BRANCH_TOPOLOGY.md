# Mode bounds and topology for negative Λ

See [the current status report](NEGATIVE_PROGRESS.md) for the stronger [explicit Lean estimate](lean/OrderCeiling.lean), the attachment counts and the additional computer-assisted results.

Work in the normalization of [the matching problem](MATCHING.md), with \(\Lambda=-1,\ c=1\) and interval \([-1,1]\). Write \(K_*=32/729\). A profile of order \(n\) is a regular non-affine solution for which \(G'''\) has \(n\) interior zeros, or an affine resonance of the same order. This includes exactly the affine limits in the [compactness theorem](COMPACTNESS.md). Keep the first axis distinguished unless explicitly taking the reflection quotient.

Let \(M_n\) denote the supremum of \(K\) on the non-affine profiles of order \(n\). The supremum is a maximum on the set including resonances. Indeed the local branches approach the homogeneous resonance with \(K=K_n>0\). Apply compactness with \(K\ge K_n/2\) and use [local bifurcation](BIFURCATION.md) at any affine maximizer. Consequently \(K_n\le M_n<K_*\).

The upper bound and sharp limit are

\[
 \boxed{\displaystyle
 M_n < K_*\left(1+\frac{1}{6561(n+3)^4}\right)^{-3},
 \qquad
 \lim_{n\to\infty}n^4\left(1-\frac{M_n}{K_*}\right)=\frac{125}{3}.}
 \tag{1}
\]

The limit equals the one for the homogeneous resonances. There is a rigidity statement for sequences attaining this asymptotic bound. At every odd order the inequality \(M_n>K_n\) is strict. Just above each such \(K_n\) the same connected component contains **at least two inequivalent even non-affine profiles**. Finally, at fixed order there are only finitely many changes of fiber topology on each strip \(K\ge\kappa>0\), including after reflection. At [every even order](EVEN_ORDERS.md) the homogeneous seed is a strict local maximum on the additional sheet. [Across all orders at fixed \(K\)](#all-orders-together-at-fixed-k) the spherical profile space has a single noncompact component. It contains Kerr, has one end and has free fundamental group of countably infinite rank. For each fixed \(K,n\) there are only finitely many even profiles, and prescribing any one of four first-axis data also gives finite fibers. The proofs below are analytic and topological, supported by [exact algebra checks](verify_ads_branches.py). [When \(K\) varies](#components-when-k-varies), the order and sign label all ordered non-affine components whose closures meet Kerr. [Passage through a degenerating end](ADS_PASSAGE.md) extends finiteness of the changes to the whole range of positive \(K\) at fixed order. The [current assessment](FINITE_PROGRESS.md) records the known exact values of \(M_n\). A full list of components and transition values at every order remains open.

## A quantitative oscillation bound

Write \(\langle\,\cdot\,\rangle\) for uniform average in \(x\). Use the [logarithmic equations and energy](MATCHING.md#1-logarithmic-variables-and-necessary-bounds) with
\[
 F=\log G,\quad B=\log P,\quad L=P/G,\quad J=K/(GP^2),\quad
 D=6G+L+J-4,\quad m=\langle G\rangle .
\]
Thus \(G^3L^2J=K,\ \langle D\rangle=0,\ Q''=6G-2,\ 0<G<1\). Put
\[
 \rho=(K/K_*)^{1/3},\quad u=3G-1,\quad E=\langle |u|\rangle,\quad Q_{\max}=\max Q .
\]
Minimizing \(L+K/(G^3L^2)\) over \(L>0\) gives \(L+J\ge 2\rho/(3G)\). Integrating and completing a square gives
\[
 \langle u^2/G\rangle\le(1-\rho)\langle 1/G\rangle,\qquad
 m\langle1/G\rangle\le\frac{3m(4-6m)}{2\rho}\le \frac1\rho .
\]
Cauchy–Schwarz and the Dirichlet Green kernel on \([-1,1]\), bounded by \(1/2\), yield
\[
 E^2\le (1-\rho)/\rho,\qquad Q_{\max}\le2E. \tag{2}
\]

For the smooth mode \(w\) from [the compactness theorem](COMPACTNESS.md), use \(ds=dx/\sqrt Q,\ r=Q'/\sqrt Q\). Direct differentiation of \((Q^4w')'=(6-28G)Q^3w\) gives
\[
 Y_{ss}+VY=0,\qquad Y=Q^{7/4}w,\qquad
 V=\frac{35}{2}G-\frac52-\frac{35}{16}r^2. \tag{3}
\]
The zeros of \(Y\) in the interior are exactly the \(n\) mode zeros. On any closed interior interval where \(V\ge v>0\), its \(s\)-length is at most \(\pi(k+1)/\sqrt v\) if it contains \(k\) interior zeros. For example, the angle of \((Y_s,\sqrt v\,Y)\) has derivative \(\sqrt v(Y_s^2+VY^2)/(Y_s^2+vY^2)\ge\sqrt v\), and each multiple of \(\pi\) is a zero.

The set \(|u|\le1/12\) has length at least \(2-24E\) and at most \(n+3\) interval components. For a non-affine profile, Rolle's theorem twice bounds the number of zeros of \(G'\) by \(n+2\). The affine case is immediate. Trim a length \(\sqrt{12Q_{\max}}\) from each end of each good interval, discarding intervals too short to survive. At any remaining \(x\) Taylor's formula a distance \(l=\sqrt{12Q(x)}\) opposite the derivative, using \(Q\ge0\) and \(|Q''|\le1/6\), gives
\[
 |Q'(x)|\le Q(x)/l+l/12,\qquad r^2\le1/3 .
\]
There \(G\ge11/36\), so (3) gives \(V\ge305/144>2\). Summing the length bounds using \(dx\le\sqrt{Q_{\max}}\,ds\) shows
\[
 2\le24E+\sqrt{Q_{\max}}
 \left[2\sqrt{12}(n+3)+\frac{\pi}{\sqrt2}(2n+3)\right]. \tag{4}
\]
This is impossible if \(\sqrt E\le 1/[9(n+3)]\). Indeed by (2) the right side would be at most \(24/(81\cdot9)+(2\sqrt{24}+2\pi)/9<2\). Applying (2) once more proves the finite-\(n\) bound in (1).

## The sharp asymptotic constant

Consider a sequence of profiles with \(n_j\to\infty\) and bounded \(n_j^4(1-K_j/K_*)\). Pass to a subsequence for which \(n_j\sqrt{h_j}\) converges, where
\[
 h_j=\sqrt{1-K_j/K_*},\qquad
 g_j=(G_j-1/3)/h_j,\qquad q_j=Q_j/h_j,\qquad d_j=(1-3m_j)/h_j .
\]
We use \(q_j\) only for this rescaled function. The estimates preceding (2) and \(0<G_j<1\) bound \(g_j\) in \(L^2\). Since \(q_j''=6g_j\) with zero endpoint values, after passage to a subsequence
\[
 g_j\rightharpoonup g\ \text{in }L^2,\qquad q_j\to q\ \text{in }C^1,\qquad
 q''=6g,\qquad d_j\to d=-3\langle g\rangle .
\]
Indeed the bounded \(L^2\) norm of the second derivative gives equicontinuity of the first derivatives by Cauchy–Schwarz, and each first derivative vanishes somewhere. We have \(q\ge0\) and \(q\not\equiv0\). Otherwise (4) would give a contradiction, since \(E_j=O(h_j)\), \(\sqrt{Q_{j,\max}}=o(\sqrt{h_j})\), and \(n_j\sqrt{h_j}\) is bounded.

The [mean bound](MATCHING.md#1-logarithmic-variables-and-necessary-bounds) gives \(K_j\le K_{\rm hom}(m_j)\), where, with \(\delta=1-3m\),
\[
 \frac{K_{\rm hom}(m)}{K_*}=(1-\delta)^3(1+\delta/2)^2(1+2\delta)
 =1-\frac{15}{4}\delta^2+O(\delta^3).
\]
Consequently \(0\le d\le2/\sqrt{15}\).

### Concavity of the limiting perturbation

On compact subintervals of \(\{q>0\}\), \(r_j^2=h_j(q_j')^2/q_j=O(h_j)\). The energy identity
\[
 (F_s-r)^2+(F_s-r)B_s+B_s^2=r^2-D
\]
implies \(D_j\le r_j^2\). Hence \(G_j,L_j,J_j\) there remain in a compact subset of the positive octant by their sum bound and product constraint. They converge uniformly there to \((1/3,4/3,2/3)\). Indeed a limiting triple has product \(G^3L^2J=K_*\) and satisfies
\[
 4\ge6G+L+J\ge6G+\frac{2}{3G}\ge4,
\]
which fixes the unique equality case.

The same estimates give a rate in mean square. Globally
\[
 0\le\left\langle L_j+J_j-\frac{2\rho_j}{3G_j}\right\rangle
 \le\tfrac23(1-\rho_j)\langle1/G_j\rangle=O(h_j^2).
\]
This integrand is the excess of \(L+K_j/(G_j^3L^2)\) above its minimum at \(L=(2K_j)^{1/3}/G_j\). On the compact subintervals under consideration its second derivative with respect to \(L\) is bounded below by a positive constant between the actual and minimizing values. Since \(g_j\) is bounded in \(L^2\), it follows that \(\ell_j=(L_j-4/3)/h_j\) is locally bounded in \(L^2\).

Now \((q_j F_j')'=2g_j+\ell_j\) tends to zero in distributions there. In fact a test function \(\varphi\) gives the integral of \((F_j-\log(1/3))(q_j\varphi')'\), which tends to zero by \(C^1\) convergence of \(q_j\) and uniform convergence of \(F_j\). For \(U=2F+B=3\log G+\log L\), let \(U_*\) be its homogeneous limiting value. Taylor expansion on compact positive ranges gives
\[
 V_j^0:=\frac{U_j-U_*}{h_j}
   =9g_j+\tfrac34\ell_j+O_{L^1_{\rm loc}}(h_j)
   \ \longrightarrow\ \tfrac{15}{2}g
 \quad\text{in distributions}. \tag{5}
\]
In particular the left sides are locally bounded in \(L^1\).

The [weighted monotonicity identity](MATCHING.md#1-logarithmic-variables-and-necessary-bounds) says that \(A_j(V_j^0)'\) is nonincreasing for \(A_j=(G_j P_j^2)^{1/3}\). On each such compact subinterval \(A_j\) converges uniformly to a positive constant. The derivatives \((V_j^0)'\) are locally uniformly bounded. To see this, on either side of a given compact interval choose two disjoint short intervals inside the same positive component. In each short interval the \(L^1\) bound supplies a point with bounded value of \(V_j^0\). The mean value theorem between the chosen points on each side gives a bounded derivative at one point on the left and one on the right. Monotonicity bounds the weighted derivative between them.

Thus in distributions \((A_j(V_j^0)')'\le0\) passes to a positive constant times \(g''\le0\) by (5). It follows that \(g\) has a concave representative on each positive component of \(q\). Equivalently one may convolve with nonnegative smooth kernels on smaller intervals and use the local derivative bounds. In particular \(q''=6g\) there is continuous and concave.

### Oscillation in the limit

On a compact interval \(I\) in a positive component, the potential in (3) converges uniformly to \(10/3\). Applying the angle bound there with any \(v<10/3\) sufficiently close to \(10/3\), multiplying by \(\sqrt{h_j}\), and passing to the limit gives
\[
 \lim n_j\sqrt{h_j}\ \ge\
 \frac{\sqrt{10/3}}{\pi}\int_I\frac{dx}{\sqrt q}. \tag{6}
\]
A positive component cannot have an endpoint \(x_0\) inside \((-1,1)\). At such a point \(q=q'=0\). On the component, \(q''\) is bounded above since a finite concave function on a bounded open interval lies below a supporting line at an interior point. Integrating twice gives \(q(x)\le C(x-x_0)^2\), contradicting (6) as \(I\) approaches the endpoint. Hence \(q>0\) throughout the interior and (6) holds on all of it by exhaustion.

Set \(\bar q(x)=(q(x)+q(-x))/2\). Then \(\bar q''\) is even and concave, hence nonincreasing on \([0,1)\), with mean \(-2d\) on \([0,1]\). Its average on \([0,x]\) is at least \(-2d\), so \(\bar q'(x)\ge-2dx\) there. Integration back from \(1\) gives
\[
 0<\bar q(x)\le d(1-x^2)\qquad(-1<x<1).
\]
In particular \(d>0\). The strict convexity of the inverse square root and (6) give
\[
 \lim n_j\sqrt{h_j}
 \ge \frac{\sqrt{10/3}}{\pi}\int_{-1}^1\frac{dx}{\sqrt{\bar q(x)}}
 \ge\sqrt{\frac{10}{3d}}
 \ge\sqrt{\frac{5\sqrt{15}}3}.
\]
Taking fourth powers gives \(\liminf n_j^4(1-K_j/K_*)\ge125/3\). On the homogeneous resonances \(1-3m_n=10/[3n(n+7)+28]\), so the expansion of \(K_{\rm hom}\) gives equality in the limit. Applying the lower bound to maximizers and using \(M_n\ge K_n\) proves (1).

**Rigidity at equality.** If \(n_j^4(1-K_j/K_*)\to125/3\), then every subsequential limit above has \(d=2/\sqrt{15}\) and \(q(x)=d(1-x^2)\) by the equality cases in the integral comparison. Hence \(Q_j/h_j\) converges in \(C^1\) to this quadratic. In fact
\[
 (G_j-1/3)/h_j\longrightarrow -2/(3\sqrt{15})\qquad\text{in }L^2 .
\]
To prove this, normalize \(G,L,J\) separately by their means and call the ratios \(X_i\) with weights \(w_i=1/2,1/3,1/6\). Their weighted geometric mean is the constant \(\nu=(K/K_{\rm hom}(m))^{1/6}\). Weighted AM–GM for the square roots gives
\[
 \sum_i w_i(\sqrt{X_i}-\sqrt{\nu})^2\le\sum_i w_i X_i-\nu .
\]
At equality in the limit \(1-\nu_j=o(h_j^2)\) by the expansion for \(K_{\rm hom}\). Averaging this inequality and using \(G_j<1,\ m_j\to1/3\) proves \(\|G_j-m_j\|_2=o(h_j)\), as required.

The same conclusion extends to the other coefficients. The [uniform axis and middle estimates](COMPACTNESS.md#1-uniform-axis-bounds) bound \(G,L,J\) above and away from zero when \(K\ge\kappa>0\), independently of the order. Indeed the two uniform germs control the ends, and on the middle the energy bound and product constraint apply before using the length estimate. Thus the same square-root estimate gives \(\|L_j-\langle L_j\rangle\|_2+\|J_j-\langle J_j\rangle\|_2=o(h_j)\). Using the mean identities and \(P=GL\), with \(d=2/\sqrt{15}\) we obtain in \(L^2\)
\[
 \frac{L_j-4/3}{h_j}\to\frac{2d}3,\qquad
 \frac{J_j-2/3}{h_j}\to\frac{4d}3,\qquad
 \frac{P_j-4/9}{h_j}\to-\frac{2d}9 .
\]
Since \(q_j''=6g_j\), convergence of \(q_j\) is strong in \(W^{2,2}\) and \(C^{1,1/2}\).

**Distribution of the zeros.** For any of the bounded-deficit subsequences considered above, write \(Z_j\) for its \(n_j\) interior mode zeros. Then as finite measures on \([-1,1]\)
\[
 \sqrt{h_j}\sum_{x\in Z_j}\delta_x
 \ \rightharpoonup\ \frac{\sqrt{10/3}}{\pi\sqrt{q(x)}}\,dx .
\]
Indeed on compact interior intervals (6) gives the lower bound for the local count by the same angle argument. For the upper bound, on an interval with \(V\le v\) and \(v>0\) the distance in \(s\) between successive zeros is at least \(\pi/\sqrt v\), by integrating the equation against \(Y\) between the zeros and applying the Dirichlet Poincaré inequality. Thus the convergence of \(V_j\) to \(10/3\) gives the matching upper bound there. Neither endpoint slope of \(q\) can vanish. Otherwise the same upper bound on \(q''\) used at an interior zero would contradict finiteness of the integral in (6). It follows by \(C^1\) convergence and interior positivity that \(q_j(x)\ge c(1-x^2)\) for some \(c>0\) and all sufficiently large \(j\). Applying the spacing bound with \(V_j\le15\) from \(G_j<1\), the mass in either end interval of length \(\delta\) is at most \(O(\sqrt\delta)+O(\sqrt{h_j})\). Hence no mass escapes at the ends. In particular, at the sharp asymptotic constant the empirical probability measures \(n_j^{-1}\sum_{x\in Z_j}\delta_x\) tend to the arcsine law \(dx/(\pi\sqrt{1-x^2})\).

### Which orders are possible near the extremal value?

Let \(N(K)\) be the least order of a non-affine profile at \(K\), which exists by [the continuation theorem at fixed angular constant](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant). Equation (1) implies the sharp transition law
\[
 \boxed{\displaystyle
 \lim_{K\uparrow K_*} (1-K/K_*)^{1/4}N(K)=(125/3)^{1/4}.} \tag{7}
\]
More precisely, write \(T(K)=[125/(3(1-K/K_*))]^{1/4}\). For any fixed \(0<\eta<1\) and \(K\) sufficiently close to \(K_*\), every order \(n\le(1-\eta)T(K)\) is excluded and **every** order \(n\ge(1+\eta)T(K)\) occurs. Indeed a feasible order must have \(K\le M_n\) and every order with \(K<K_n\) is feasible. Both comparison sequences have the same leading deficit. The strict gap at each fixed order excludes any bounded exceptions as \(K\uparrow K_*\). The upper assertion holds on each side of the affine graph and by the parity argument in [COMPACTNESS.md](COMPACTNESS.md), each odd order in that range admits even profiles on both sides.

## Two even solutions just above every odd threshold

For each odd \(n\), \(M_n>K_n\). There exists \(\eta_n>0\) such that for \(K_n<K<K_n+\eta_n\) the order-\(n\) component through the local branch near the homogeneous resonance contains a cycle and at least two distinct reflection-fixed profiles. Both are non-affine, lie on the side \(W(-1)<0\), and remain distinct on the spherical cover under [the isometry rules](GEOMETRY.md#isometries-of-horizon-data). At \(K=K_n\) the component through the homogeneous seed contains at least one other reflection-fixed profile, which is non-affine. Here \(W=G'''/G\).

### The sign at all odd orders

Use the coordinates \((t,\epsilon)\) of the [local non-affine sheet](BIFURCATION.md), including the resonances at \(\epsilon=0\). At \(t=0\) we show \(K_\epsilon(0,0)<0\). Use dots for \(\epsilon\) derivatives at this point. Set
\[
 l=n+3,\quad \lambda=l(l+1),\quad A=1-x^2,\quad
 b=\frac{10}{3\lambda-8},\qquad m=m_n=\frac{\lambda-6}{3\lambda-8}.
\]
Let \(p\) be the ordinary Legendre polynomial of even degree \(l\ge4\), with \(p(1)=1\). Write \(p_j=p^{(j)}\) for derivatives. Differentiating the Legendre equation \(j\) times gives
\[
 A p_{j+2}-2(j+1)x p_{j+1}+[\lambda-j(j+1)]p_j=0 .
 \tag{8}
\]
The normalized mode at the seed is \(p_3/p_3(-1)\) by (8) at \(j=3\). Also \(p_3(-1)=-\lambda(\lambda-2)(\lambda-6)/48<0\) by (8) at \(x=1\) and parity.

Write \(a=m/p_3(-1)<0\) and \(d=\langle\dot G\rangle\). Differentiating \(QW'+3Q'W+10G''=0\) with \(W=\epsilon w\) and using (8) at \(j=2\) gives \(\dot G''=a p_2\). The linear term vanishes by \(G'(0)=0\) and evenness of \(p\). Since \(p\) has zero mean, the equations and endpoint values give
\[
 \dot G=d+a p,\qquad
 \dot Q=-3d A+\frac{6a}{\lambda(\lambda-2)}A^2p_2,\qquad
 \dot Q'=6dx-\frac{6a}{\lambda}A p_1 .
 \tag{9}
\]
Indeed the last two expressions satisfy \(\dot Q''=6\dot G\) by (8).

Differentiate \(Q w''+4Q'w'+(28G-6)w=0\) along the sheet. Testing against the seed mode with weight \(A^3\) eliminates the term involving \(\dot w\) by self-adjointness. After cancellation of the normalization factors,
\[
 0=\int_{-1}^1 A^3 p_3(\dot Q p_5+4\dot Q'p_4+28\dot G p_3)\,dx
  =(3\lambda-8)d\int_{-1}^1 A^3p_3^2\,dx + a\,T ,
\]
where, writing \(I_{ij}=\int_{-1}^1 A^{i+j}p_i p_j p_{i+j}\,dx\),
\[
 T=\frac{6 I_{32}}{\lambda(\lambda-2)}
       -\frac{24 I_{31}}{\lambda}+28 I_{30}
   =-\lambda(\lambda-6)(13\lambda-8) I_{00}. \tag{10}
\]

Here is a derivation of the last equality. Put \(c_k=\lambda-k(k-1)\). Integration by parts using \((A^k p_k)'=-c_k A^{k-1}p_{k-1}\) gives
\[
 I_{ij}+I_{i-1,j+1}=c_{i+j} I_{i-1,j}\qquad(i\ge1).
\]
A second identity for \(i=1,2\) is
\[
 c_i I_{i+1,i-1}=-(\lambda/2+i^2)I_{ii}.
\]
Indeed \(U_k=A^{k/2}p_k\) satisfies \(H_k U_k=\lambda U_k\) with \(H_k f=-(Af')'+k^2f/A\) by (8). Expanding \(H_{2i}(U_i^2)\), testing against \(U_{2i}\), and integrating by parts gives
\[
 \int_{-1}^1 U_{2i}\big(i^2 U_i^2/A-A(U_i')^2\big)\,dx
   =-\lambda I_{ii}/2 .
\]
The boundary terms vanish since \(U_{2i},U_i^2\) are polynomials divisible by \(A^i\). From (8) one has \(c_i U_{i+1}U_{i-1}=i^2x^2 U_i^2/A-A(U_i')^2\), proving the second identity. Together with \(I_{ij}=I_{ji}\) these give
\[
 \begin{aligned}
 I_{10}&=\lambda I_{00}/2,& I_{11}&=\lambda^2 I_{00},
 & I_{20}&=-\lambda(\lambda+2)I_{00}/2,\\
 I_{21}&=c_3 I_{11}/2,& I_{30}&=c_3 I_{20}-I_{21},\\
 I_{22}&=2c_2 I_{21},& I_{31}&=-(\lambda+8)I_{21},
 & I_{32}&=c_5 I_{22}/2 .
 \end{aligned}
\]
The divisions in solving these relations are valid since \(\lambda\ge20\). Substitution gives (10), including \(l=4\) where \(I_{32}=0\).

For even \(l\), the cubic Legendre integral is strictly positive. By [DLMF 34.3.21](https://dlmf.nist.gov/34.3.E21) and the [zero-index formula 34.3.5](https://dlmf.nist.gov/34.3.E5),
\[
 I_{00}=\frac{2(l!)^3}{(3l+1)!}
          \left(\frac{(3l/2)!}{((l/2)!)^3}\right)^2>0 .
\]
Thus \(T<0\) and \(a<0\), forcing \(d<0\). As a check, \(l=4\) gives \(d=-27/241670\), agreeing with the [first odd calculation](COMPACTNESS.md#a-cycle-above-the-first-odd-threshold). The differentiable nonnegative gap \(K_{\rm hom}(\langle G\rangle)-K\) is zero at the seed, so \(\dot K=K_{\rm hom}'(m)d<0\).

### The component and its reflection

By the implicit function theorem the nearby sheet at fixed \(K\) is an arc with parameter \(t\). Its \(\epsilon\) is negative for \(K\ge K_n\) except at the seed, because the resonance value \(K(t,0)\) is strictly below \(K_n\) for small nonzero \(t\). Reflection sends \(t\) to \(-t\) by the definition of \(t\). After shrinking the neighborhood, the fixed point at \(t=0\) is unique on this local arc and its two incident edges are interchanged. These statements hold in the initial data plane as well. The axis evaluation is continuous and injective by germ uniqueness, and its inverse on each compactified fixed-order set with a positive lower cutoff on \(K\) is continuous by compactness.

Consider the containing component in the compact graph at this \(K\), including the seed at equality. All its valences are even by [the local analytic graph argument](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant), including valence two at the seed when it is present. Thus each edge is in a cycle, since deleting a bridge would leave one odd-degree vertex on each side. Reflection preserves this component. Suppose the displayed fixed point were its only fixed point. The quotient is locally a graph of unchanged valence at every other point, since a point and its image have disjoint small neighborhoods. At the fixed point it has valence one. This compact quotient is a finite graph, as one sees by cutting out finitely many disjoint vertex stars and using compactness of the remaining one-dimensional manifold with boundary. A finite graph cannot have just one vertex of odd degree. Thus there is a second fixed point, outside the chosen local arc. When \(K>K_n\) there are no order-\(n\) resonances, and at equality the sole resonance has two incident edges on the negative side. So the entire component away from that possible seed stays on the negative side. Reflection-fixed solutions have even \(G,P,Q\) in the normalized interval by uniqueness from the first germ.

## The local maximum at order zero

At the homogeneous order-zero seed \(K=K_0\), the angular constant restricted to the additional sheet has a strict nondegenerate local maximum. Use \(u=G'(0)\) and \(\epsilon=W(-1)\) as coordinates there. This is valid since \(u=t(1-3G(0))\) and the factor is positive at the seed. The Taylor expansion is
\[
 K=K_0-\frac{3}{48941984}
   \left(11160240 u^2+393120 u\epsilon+8221\epsilon^2\right)
   +O\big((|u|+|\epsilon|)^3\big). \tag{11}
\]
Thus for \(K\) just below \(K_0\) there is a whole connected component homeomorphic to a circle in the compactified order-zero graph. Its two affine points separate two open non-affine arcs, interchanged by reflection. At \(K=K_0\) the seed is isolated in this graph. The [global bound](ORDER_ZERO.md) proves \(M_0=K_0\). The [order-zero derivative proof](ORDER_ZERO_CONNECTIVITY.md) gives the complete fiber for every \(0<K<K_0\).

Here is the coefficient calculation. Restrict to \(u=a\epsilon\) for arbitrary real \(a\). Set \(m=3/14,\ b=5/14,\ A=1-x^2\), and write \(G=m+\epsilon g_1+\epsilon^2g_2+\cdots,\ Q=bA+\epsilon Q_1+\epsilon^2Q_2+\cdots,\ w=1+\epsilon v+\cdots\), with \(W=\epsilon w\). At first order \(g_1'''=m,\ g_1''(0)=0\), and projection of the mode equation on the constant seed mode gives \(\int_{-1}^1 A^3g_1=0\). Hence
\[
 g_1=ax+x^3/28,\quad Q_1=a(x^3-x)+3(x^5-x)/280,\quad
 v=\tfrac7{300}(x+1)(420a+4x^2-4x+7).
\]
These satisfy \(Q_1''=6g_1,\ Q_1(\pm1)=0,\ b(Av''-8xv')=-28g_1,\ v(-1)=0\). At second order
\[
 g_2'''=g_1+mv,\qquad
 g_2''(0)=-[b v'(0)+3Q_1'(0)]/10,\qquad g_2'(0)=0 .
\]
The projected equation
\[
 \int_{-1}^1 A^3\left(Q_1 v''+4Q_1'v'+28g_1v+28g_2\right)\,dx=0
\]
gives \(g_2(0)=-7a^2/45-7a/13200-631/14414400\). Use \(Q_2''=6g_2,\ Q_2(\pm1)=0\). On the left axis the reconstruction gives
\[
 P=Q'G'+2G(1-G),\quad
 G P'=G(2GG'+2Q'G'')-Q'(G')^2,\quad
 K=P Q'(GP')-2G^2P^2+P^3.
\]
Substitution yields the quadratic term of (11) along every line \(u=a\epsilon\), which determines the two-variable polynomial. The [symbolic check](verify_ads_branches.py) performs these integrations and the endpoint substitution with exact coefficients.

The quadratic form inside parentheses has positive leading coefficient and negative discriminant. Analyticity then gives strictly decreasing \(K\) along each outward ray on a sufficiently small common punctured disk. Every level sufficiently close below \(K_0\) cuts each ray once inside the disk, with continuous radius and no intersection with the boundary circle. The local completeness theorem and the homeomorphism with the initial data plane give an isolated connected component. The resonances in the disk have \(\epsilon=0\), and reflection exchanges signs of \(\epsilon\) at order zero. This proves the asserted local topology.

### Every even order

The same isolated maximum and circle conclusion holds at **every even order**. The [uniform proof](EVEN_ORDERS.md) eliminates the second variations in the logarithmic equations, then uses seven fixed polynomial inequalities to control every Legendre degree. The [integer coefficient certificates](verify_even_orders.py) can be checked independently of a cutoff in the order.

The calculation below gives another check through order 26 directly from the third derivative equation, using exact rational polynomial operations in [even_quadratic](verify_ads_branches.py).

Use \(\lambda,l,b,m,A\) from (8) with \(l=n+3\) now odd. Write \(p=P_l'''/m\), where \(P_l\) is the ordinary Legendre polynomial. Along directions transverse to the affine curve, normalize the parameter \(\eta\) so that
\[
 G=m+\eta g_1+\eta^2 g_2+\cdots,\quad
 Q=bA+\eta q_1+\eta^2 q_2+\cdots,\quad
 W=\eta p+\eta^2 v+\cdots,\quad
 g_1=a x+P_l(x).
\]
Indeed \(W\) at first order is the normalized Jacobi mode up to scale. The linearization of \(QW'+3Q'W+10G''=0\) gives \(g_1''=P_l''\). The mean of \(g_1\) is zero by projection of the first mode variation, since the nonconstant contributions to the projection are odd. More explicitly a constant \(d\) in \(g_1\) contributes \((3\lambda-8)d\int A^3p^2\), as in (9)–(10). The tangent with \(p=0\) is the affine direction. Thus \(K\) is stationary on the sheet at the seed by the mean inequality and the stationarity on the affine curve.

We may choose \(v\) odd and \(g_2'(0)=0\). Reflection acts by \(G(x)\mapsto G(-x)\), \(W(x)\mapsto-W(-x)\). For even \(n\) its differential on the two sheet coordinates is minus identity. Replacing the coordinates \(z\) by \((z-Rz)/2\) for this involution \(R\) gives an analytic coordinate change with identity differential. Along straight lines in the new coordinates, sending \(\eta\) to \(-\eta\) acts by reflection, giving precisely these parities. The quadratic term of \(K\) depends only on the tangent by stationarity.

Let \(D(g,q)y=qy''+4q'y'+28gy\). For \(j=1,2\) take \(q_j''=6g_j,\ q_j(\pm1)=0\). The second coefficient in the mode equation is
\[
 b\{Av''-8xv'+n(n+7)v\}=-D(g_1,q_1)p .
\]
On an odd monomial of degree \(j\) the diagonal before multiplication by \(b\) is \(n(n+7)-j(j+7)\ne0\). Descending in degree gives the unique odd polynomial solution, also the unique smooth odd solution by simplicity of the even kernel. Now
\[
 g_2'''=g_1p+mv,\qquad
 g_2''(0)=-[bv'(0)+3q_1'(0)p(0)]/10 .
\]
The remaining constant \(g_2(0)\) is fixed by projecting the next mode equation,
\[
 \int_{-1}^1 A^3p\left[D(g_1,q_1)v+D(g_2,q_2)p\right]\,dx=0 .
\]
Its coefficient is \((3\lambda-8)\int A^3p^2>0\). Finally evaluate \(g=G(-1),\ r=Q'(-1),\ P_-=rG'(-1)+2g(1-g)\) and
\[
 K=2gP_-\big[r^2G''(-1)+2(1-g)(P_--g)\big].
\]
The coefficient of \(\eta^2\) is quadratic in \(a\). For example at \(n=2\) it is
\[
 -\frac{480}{486480187999}
 (673321601a^2-25638030a+734697223).
\]
For each even \(n\le26\) the script verifies vanishing linear term, negative quadratic leading coefficient and negative discriminant. This proves negative definiteness, including on the affine tangent by the leading coefficient. The separate all-order proof gives the same coefficients at the first four even orders tested in both scripts.

## Finitely many changes away from zero

Fix \(n\) and \(\kappa>0\). For \(\kappa\le K\le K_*\) the ordered profile graphs, including resonances, have only finitely many topological types. The parameter interval can be split into finitely many open intervals and points so that over each open interval the family is topologically a product over \(K\). The same conclusions hold for the non-affine family alone, for either sign of \(W(-1)\), for the reflection-fixed set and for the quotient by reflection. In particular the numbers of connected components and of independent cycles are uniformly bounded on the strip.

Here are the details needed to apply definable triviality. Use [the o-minimal structure of restricted analytic functions, Lợi, Example 1.5](https://maths.anu.edu.au/files/CMAProc43_Loi1.pdf#page=2). A function analytic on a neighborhood of a closed bounded box is definable on that box after affine rescaling. Identify the compactified set of ordered profiles of count \(n\) in the strip with its image in the three initial data \((g,p,K)\). This is a homeomorphism by compactness and germ uniqueness. Use the axis bounds from [compactness](COMPACTNESS.md#1-uniform-axis-bounds) to put the endpoint data strictly inside one large log-coordinate box and take a common sufficiently large \(N\) for the inverse and velocity estimates at the right axis. Thus every solution in the strip passes the same section test. Around each point take a sufficiently small box in a [matching chart](MATCHING.md#3-one-scalar-test-for-the-other-end), with closure in the open chart. In that box the non-affine profiles are the zeros of an analytic function with the explicit affine graph \(p=p_{\rm a}(g,K)\) removed, subject to the strip inequalities. The graph is given by the initial jet in [COMPACTNESS.md](COMPACTNESS.md#4-fixed-k-slices). All those non-affine zeros have order \(n\) after shrinking. At a non-affine center this follows from smooth dependence and simple zeros. At a resonance this follows from the local classification in [BIFURCATION.md](BIFURCATION.md). The needed smooth dependence at a matched profile follows by matching in one common chart, continuing on a compact interior segment and using the regular germs on both ends. A finite subcover now makes the non-affine set definable.

To recover exactly the compactified set at the lower boundary, first do this with cutoff \(\kappa/2\), take closure, and intersect with \(K\ge\kappa\). This works because each resonance is reached by local non-affine profiles of its order and compactness excludes other limits. No definability of \(b_n(t)\) at a degenerate endpoint is required.

Reflection \(R\) is definable in the same finite collection of charts. It sends the initial values to the opposite axis values given by the analytic inverse of the right germ evaluation. The quotient can be represented using the map
\[
 z\longmapsto \left(K,\ z+Rz,\ (z-Rz)(z-Rz)^{\mathsf T}\right),
 \qquad z=(g,p,K)^{\mathsf T}.
\]
Its values recover the unordered pair \(\{z,Rz\}\) since the outer product recovers the difference up to sign. The continuous map factors through a homeomorphism on the compact quotient and restricts to the corresponding quotient on invariant open subsets. Apply [definable Hardt triviality, Theorem 1.3](https://arxiv.org/pdf/2110.05759#page=4) to each of the indicated families over the \(K\)-axis and take a common refinement. Definable subsets of the real line are finite unions of intervals and points. This proves the claim. The theorem supplies finiteness without explicit transition values.

## Finiteness of the even profiles

**At fixed \(K>0\) and order \(n\) there are only finitely many reflection-fixed profiles, even allowing components disjoint from the resonances.** For fixed \(n\) the number is uniformly bounded on every strip \(K\ge\kappa>0\). For \(0<K<K_*\), if all orders are allowed, there are exactly countably infinitely many even non-affine profiles, also after the isometry identifications on the sphere. There is one further homogeneous profile.

Here the choice of initial section matters. At the center of an even profile \(G'=P'=Q'=0\). Translate the center to zero and use a positive coordinate rescaling to make \(Q(0)=1\), allowing the symmetric endpoints to move. This leaves the center values of \(G\) and \(L=P/G\) unchanged. The energy at zero imposes
\[
 \Phi(X,Y)=6e^X+e^Y+Ke^{-3X-2Y}=4,
 \qquad (X,Y)=(\log G(0),\log L(0)).
\]
Conversely each point on this level specifies full ordinary initial data for [the interior system](MATCHING.md#1-logarithmic-variables-and-necessary-bounds), with zero energy. Its local solution is even by uniqueness. The missing requirement is smooth closing in the positive direction, which by reflection suffices at both ends.

For \(0<K<K_*\) this level is a connected compact regular analytic curve. The function is strictly convex with positive definite Hessian from the first two terms alone. Its sublevel sets are bounded since \(X,Y\) are bounded above and \(3X+2Y\) is bounded below there. At \((\log(1/3),\log(4/3))\) its value is strictly below four. Each ray from that point crosses the level exactly once, transversely by convexity. These facts give the claimed oval. No profile can have \(K\ge K_*\).

At fixed \(K,n\) let \(S\) be the image of the compactified even profiles in this oval. This is compact by [the compactness theorem](COMPACTNESS.md) and is homeomorphic to the profile set. Indeed the evaluation is continuous and injective by ordinary uniqueness with \(Q(0)=1\), since the endpoints are the first zeros and returning to \([-1,1]\) fixes the coordinate scale.

Near each point of \(S\) the set \(S\) itself is cut out on the oval by one real analytic function. To verify this, start at the center with \(r=0,\ z=0\) in the notation of [the crossing test](MATCHING.md#3-one-scalar-test-for-the-other-end). Follow the positive half to \(r=-N\), using \(N\) large enough to be in an inverse right germ chart at the reference profile. The transverse crossing and chart persist analytically on a neighborhood. Use the same residual (6) of that test. The proof of sufficiency uses only zero energy at the crossing, so applies unchanged with the center as starting point. In particular a zero closes to a nearby smooth profile by germ gluing and reflection. After shrinking the neighborhood every point of \(S\) there uses this same chart by continuity of the inverse center evaluation. At a non-affine reference profile the count persists. At a resonance every nearby non-affine closing has this same count by the local bifurcation theorem. Any even affine closing is homogeneous, and there is only one such profile at fixed \(K\), since \(K_{\rm hom}\) is strictly increasing from zero to \(K_*\) on \(0<m<1/3\). This verifies the local zero-set assertion also at possible affine limits.

If \(S\) were infinite it would have an accumulation point. The one-variable analytic identity theorem would make that point interior to \(S\) relative to the oval. The interior is also relatively closed, since each limit point lies in \(S\) by compactness and the same local identity theorem applies. Thus the entire oval would close.

There is an explicit point that does not close. Choose \(1/3<m<1/2\) with \(K_{\rm hom}(m)=K\), possible by continuity at the two ends of this range. Put \(G=m,\ P=2m(1-m)\). Then \(L=2(1-m),\ J=2(1-2m)\), so this is a point of the oval. Both logarithmic sources vanish. The unique center solution has \(G,P\) constant and \(Q=1+(3m-1)x^2\), with no zeros at all. This contradiction proves finiteness. The strip bound follows from the finite partition for the reflection-fixed family proved above. Finally the [fixed-\(K\) continuation theorem](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant) supplies even non-affine profiles at every sufficiently large odd order. Different orders survive reflection. This proves the countability and existence statements.

**Parity on the quotient graph.** For odd \(n\) and \(0<K<K_n\), on each sign side with the two resonances adjoined, the number of reflection-fixed vertices of valence \(2\bmod 4\) is odd, counting regular fixed points as vertices of valence two. For \(K\ge K_n\), in any invariant connected component of the compactified order-\(n\) graph this number is even. Indeed the fixed points are isolated by the preceding result. An incident half-edge at a fixed vertex cannot be preserved individually. An involution of an interval fixing the endpoint and preserving the germ is increasing there, hence is the identity on a smaller interval, contradicting isolation. Thus the quotient halves each fixed valence. All non-fixed valences are unchanged locally. Below \(K_n\) the two resonances give one additional odd-valence vertex in the quotient of each side. At and above \(K_n\) there are none of this kind. The assertions follow by parity of the total number of odd-valence vertices.

## Finite fibers from one axis datum

At fixed \(K,n\) evenness can be dropped if any **one** of the following data is prescribed at the first axis in the inward coordinate with \(Q'_-=1\).
\[
 g=G_-,\qquad p=P_-,\qquad
 G'_- = p-2g(1-g),\qquad
 W_-=-\frac{10}{3}\left(\frac{K}{2gp}-2(1-g)(p-g)\right).
\]
Each prescription leaves only finitely many profiles of that order, including its resonances. For each fixed \(n\) and \(\kappa>0\) the four bounds can be made uniform in both the prescribed value and \(K\ge\kappa\). This derivative is taken at an axis. The slope condition at the normalized midpoint in [CONTINUATION.md](CONTINUATION.md) is different.

Indeed in \(0<g<1,\ p>0\) a nonempty level of any displayed datum is a connected, relatively closed, noncompact embedded analytic curve. For the first two this is immediate. For \(G'_-\) it is a graph \(p=G'_-+2g(1-g)\) on the open interval where the right side is positive. For \(W_-\) the expression is strictly increasing from \(-\infty\) to \(+\infty\) in \(p\) for each \(g\), giving a graph on \(0<g<1\).

The compactified order-\(n\) set intersects this curve in a compact subset. If the curve lies on \(W_-=0\), only the at most two affine resonances at this \(K,n\) are available. Otherwise its intersections with \(W_-=0\) are locally isolated by analyticity. Near each point of the compact subset, restrict a matching chart residual to the curve. As in the center argument, all its nearby non-affine zeros have the given order, and one may exclude all affine intersections except possibly the reference point itself. Thus the compact subset is locally analytic in the curve at each of its points. An accumulation would force the whole connected curve into that compact subset, impossible by noncompactness. This proves finiteness.

For uniformity, the four displayed quantities are definable functions of the axis data. Apply [definable triviality](https://arxiv.org/pdf/2110.05759#page=4) to each family over the pair consisting of \(K\) and the prescribed value. Its finite partition gives a uniform bound on the finite fibers. In particular, on each strip the compactified order-\(n\) parameter set admits a **finite decomposition into continuous graphs of \(p\) over cells in \((K,g)\)** by [cell decomposition](https://maths.anu.edu.au/files/CMAProc43_Loi1.pdf#page=6). No cell can have a vertical interval of \(p\)-values. This does not determine the number of graphs or their joining pattern.

## A path to zero from every admissible resonance

Fix an admissible resonance, a sign \(\sigma\), and the slope constraint \(G'(0)=t(1-3G(0))\) of [CONTINUATION.md](CONTINUATION.md). There exists a continuous path parametrized by \([0,\infty)\) starting at the seed, with non-affine profiles of its order and \(\sigma W(-1)>0\) thereafter, on which \(K\to0\). In particular the smaller of the two axis warp values tends to zero by [the degeneration theorem](CONTINUATION.md#what-must-degenerate-as-k-tends-to-zero). The path need not have monotone \(K\).

Consider the compactified order-\(n\) set subject to the slope constraint and \(\sigma W(-1)\ge0\). Its only affine point is the chosen seed, since the slope constraint fixes the affine parameter \(t\) and then the order fixes the resonance. On every closed positive strip it is compact and definable by the preceding argument. In a matching chart the normalized center values and derivatives also depend analytically on matched initial data. Indeed the endpoint positions and the relative scale at the opposite axis are analytic by the two germ formulas, the transverse crossing time and matching \(q=\sqrt Q\) there. The center is interior, so ordinary analytic dependence gives its values in the affinely normalized volume coordinate. These formulas extend to a neighborhood of the matched point for the purpose of restricting to the zeros. For the sign one can equally use the unit-slope initial jet since the scale multiplier is positive.

Such a compact definable set is a finite union of path-connected compact sets. Take a finite cell decomposition compatible with the set and close each included cell. Each cell is path connected, and a path from any boundary point into the cell follows by curve selection. See Lợi on [cell decomposition](https://maths.anu.edu.au/files/CMAProc43_Loi1.pdf#page=6) and [curve selection](https://maths.anu.edu.au/files/CMAProc43_Loi1.pdf#page=9). Grouping intersecting closures gives finitely many connected components, each path connected.

Let \(k_0\) be the seed value of \(K\) and \(k_j=2^{-j}k_0\). Use first the closed strip \([k_1,K_*]\), then \([k_{j+1},k_j]\) for \(j\ge1\). Form a graph whose vertices are the connected components of these strips in the constrained profile set, joining two vertices from successive strips when their components meet. Each strip contributes finitely many vertices. The [degree continuation theorem](CONTINUATION.md#the-degree-argument) provides connected sets containing the seed and reaching \(k_j\) within \(K\ge k_j\) for every \(j\). Thus the vertex containing the seed is connected to vertices at arbitrarily large levels. Indeed a separation of the relevant finite graph would separate its finite unions of compact components.

This locally finite graph therefore has an infinite simple path from the seed vertex. For example, take a diagonal subsequence of increasingly long shortest paths, successively fixing each initial segment. Choose a common profile at every junction and join successive chosen profiles by paths inside their component. Start from the seed and trim the first path at its last visit there. All later components avoid the seed, and the levels of the simple path tend to infinity since each bounded collection of levels has finitely many vertices. Concatenation over consecutive unit parameter intervals proves the assertion. Continuity also holds for the smooth profiles by the compact-strip homeomorphisms. This gives no exclusion of additional components disjoint from all the resonances.

## All orders together at fixed K

Fix \(0<K<K_*\). Use the smooth topology on normalized \((G,P,Q)\) on \([-1,1]\), first with the two axes ordered, and then modulo reflection. This describes spherical profiles. Discrete lens labels can be reinstated by the [quotient rule](LENS_SPACES.md).

**The full fixed-\(K\) space is a countable locally finite graph. It has exactly one noncompact component, the one containing the affine family. This component has one end and free fundamental group of countably infinite rank.** The same assertions hold after reflection. Every other component is a compact finite graph contained in a single non-affine order. The assertions allow isolated vertices. The [all-angle count](FULL_PROJECTION.md#counting-components-with-kerr-included) now gives a uniform finite bound on the number of components and isolates the contribution of the known odd maxima.

### Building the graph

For fixed \(-1<t<1\) the affine family has exactly one point with the specified \(K\). Indeed set \(m=(1-b)/3,\ a=bt\) and let \(0<b<1/(1+3|t|)\). Then
\[
 K=K_{\rm hom}(m)(1-a^2/m^2)(1-a^2/(1-m)^2).
\]
The right side decreases strictly from \(K_*\) to zero. The first factor decreases strictly with negative derivative, the other two are positive and nonincreasing. Thus the affine set is parametrized by an open interval in \(t\), with continuous inverse \(G'(0)/(1-3G(0))\). Neither endpoint is regular, since \(|t|=1\) would destroy the simple-zero condition, while \(b=0\) would give \(Q\equiv0\).

For each \(n\) take the fixed-order graph with any order-\(n\) resonances at this \(K\) adjoined. It is a finite graph by the [local analytic argument](COMPACTNESS.md#4-fixed-k-slices), including at a resonance. At a resonance one keeps the local additional sheet with the affine point adjoined. In particular the adjoined point may be isolated within the fixed-order slice. Distinct orders never share an attachment point, by the simple ordered spectrum. For every \(K<K_n\) the two attachments are at \(\pm\tau_n\), \(0<\tau_n<t_n\), by [transversality](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant). These positive parameters increase strictly with \(n\). At fixed \(t=\tau_n\) the next resonance has smaller \(b\), hence larger \(K\), and the resonance value decreases strictly with positive \(t\).

There is no accumulation of different orders at a regular solution. On a sufficiently small \(C^1\) neighborhood relative to the space of profiles, \(Q(x)\ge c(1-x^2)\) for some \(c>0\). This follows from strict inward slopes, common endpoint zeros and positivity on a closed middle interval. The length in \(s\) is therefore at most \(\pi/\sqrt c\). The spacing estimate following (6), using \(V\le15\), gives
\[
 n\le1+\sqrt{15/c}.
\]
This applies also to affine resonances via their modes. In particular \(\tau_n\to1\). Each fixed-order graph is compact in the smooth topology and homeomorphic to its initial-data image. The affine interval is relatively closed since \(G''=0\) is closed. These closed pieces are locally finite by the spacing bound. Thus the topology of the union is exactly the graph topology obtained by attaching the finite graphs along the indicated points. To see this directly, a set closed on each piece is a locally finite union of closed sets. The attachments are locally finite on the affine interval, which can be subdivided at them and at zero.

### The component containing Kerr

Each attached component is finite, and all components disjoint from the affine interval are compact. For every sufficiently large \(n\), the two affine attachments are joined along each sign side by a path with non-affine interior. Exhaust the component containing the affine interval by its closed segments \([-\tau_N,\tau_N]\) together with the attached components of all orders at most \(N\), taking \(N\) sufficiently large. This exhaustion is cofinal among compact subsets by local finiteness. The complement at each stage consists of two affine tails and their remaining attached graphs. These tails are connected to one another by every higher-order link. Thus the complement is connected, giving one end.

Reflection preserves the exhaustion and exchanges the two affine tails. The quotient still has one end and is noncompact, since the missing limits of the affine interval remain missing. The fixed set on each attached graph is finite by the oval argument above. Away from it the quotient is locally a graph, and at a fixed point the incident half-edges are paired. Subdividing if needed therefore gives a locally finite graph in the quotient as well.

In the ordered space each sufficiently high order gives a simple cycle by joining the two paths with disjoint non-affine interiors, taking simple paths within each side. After reflection, at each sufficiently high **even** order the two sides are exchanged. A simple path on one side then has its endpoints identified and its interior mapped injectively, so its image is a simple cycle. These cycles are edge-disjoint across orders. Every maximal tree misses at least one edge of each cycle and the whole graph has only countably many edges. The [maximal-tree basis theorem, Hatcher, Proposition 1A.2](https://math.uchicago.edu/~farb/algtop2023/Hatcher.pdf#page=47) gives the stated rank in both cases.

### Removing Kerr

The non-affine space has **countably infinitely many connected components** at each admissible \(K\), and continuum many profiles. Indeed order is locally constant off the affine locus, every order has finitely many components, and every sufficiently high order contains arcs. The same holds after reflection.

For each \(K<K_n\) there are precisely two noncompact components of order \(n\) in the ordered non-affine space. Each sign side has just two valence-one affine endpoints in its compactification. The two belong to the same component by [the path theorem](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant). Removing these leaves keeps that component connected and makes it noncompact. No other component on this side can lose a point. In the quotient the number is one for even \(n\), two for odd \(n\). For \(K>K_n\) all components of that order are compact, since there are no resonances of that order at this level.

At \(K=K_n\) the only affine point of order \(n\) is the homogeneous seed. On the local additional sheet the restriction \(K(t,0)-K_n\) vanishes to precisely second order in \(t\). Indeed \(b_n\) is even analytic with a minimum at zero, so \(K_{\rm hom}(m)\) cannot increase to second order, and both spin factors decrease strictly to second order. By Weierstrass preparation in \(t\), the fixed-level equation near the seed reduces to a monic quadratic with analytic coefficients in \(\epsilon\) vanishing at zero. On either sufficiently small punctured half-interval of \(\epsilon\) there are zero, one or two distinct real roots, by the discriminant. They all tend to zero. Exactly one would give a single odd-valence vertex in the compact graph for that side with the seed adjoined. Every other valence is even, ruling this out. With two half-arcs the seed has degree two in an even-valence component. Removing it leaves the rest connected, since separating it into two pieces would give a bridge. It therefore leaves exactly one noncompact component on that side.

For odd \(n\) the sign calculation (10) gives two incident half-arcs on the negative side alone, hence exactly one noncompact component. At every even order there are none, by [negative definiteness at the seed](EVEN_ORDERS.md). This determines the number of noncompact components at all levels for all orders. Counting other compact components still requires further information.

## Components when K varies

Take the normalized non-affine space over the **whole** range \(0<K<K_*\). At each order \(n\) and each sign \(\sigma\) of \(W(-1)\) there is **exactly one component whose closure contains a regular affine profile**. Its closure contains the entire admissible order-\(n\) resonance curve. Thus the branches incident to Kerr are enumerated by \((n,\sigma)\) with the first axis distinguished. On the sphere modulo reflection this gives one incident component at each even order and two at each odd order.

Indeed the order and sign are locally constant off the affine family by smooth dependence, simplicity of the interior zeros and nonvanishing at the ends. Near each admissible point of the resonance curve the [local completeness theorem](BIFURCATION.md#1-the-statement) gives just one additional sheet. Its half on the specified side has connected neighborhoods in the sheet coordinates \((t,\epsilon)\) with \(\sigma\epsilon>0\). These neighborhoods vary continuously in the smooth topology by the endpoint and interior equations. Hence the component selected this way is locally constant along the admissible curve, which is an interval. Every sequence on this side converging to a regular affine limit must eventually lie on that local half-sheet. This proves both uniqueness and the closure assertion. Reflection acts on signs by \(\sigma\mapsto(-1)^{n+1}\sigma\).

The distinguished component on each side meets **every** level \(0<K<K_n\). One can either use the paths at fixed \(K\) or the path to zero starting at the homogeneous seed. At odd orders the negative side also meets an open interval above \(K_n\). In particular the cycles just above those thresholds do not prove the existence of a component disjoint from Kerr when \(K\) varies.

Here are restrictions on any remaining components. At a given order and sign only finitely many components meet each strip \(K\ge\kappa>0\), since the strip on that side is definable and has finitely many connected components, each contained in a component of the full space. Any component disjoint in closure from Kerr is closed in the compactified regular order-\(n\) set at positive \(K\). Indeed a non-affine limit lies in the same component by relative closedness, and affine limits have been excluded. Consequently it attains its positive maximum \(M<K_*\) by compactness above a positive cutoff. Either it is compact with range \([m,M]\) for some \(m>0\), or its range is \((0,M]\). In the latter case the smaller axis warp tends to zero along sequences with \(K\to0\). The case \(m=M\) is not excluded.

It follows that the non-affine space has countably infinitely many components also when \(K\) varies, with or without reflection. The lower bound comes from the incident components, and the upper bound from countably many orders and positive strips. The [high-order connectivity theorem](FULL_PROJECTION.md) and [fixed-order finiteness](ADS_PASSAGE.md) imply that there are only finitely many additional components across all orders. Their existence remains open. Including the whole affine family gives the [finite count](FULL_PROJECTION.md#counting-components-with-kerr-included).
