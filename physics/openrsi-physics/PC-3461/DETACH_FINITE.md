# A common explicit upper interval at every even order

Use the normalized negative-Λ problem on \([-1,1]\) with ordered axes.
The order counts interior zeros of the regular mode, and the sign is
that of \(G'''(-1)/G(-1)\). Completion of an order adjoins only its
affine resonances. Write
\[
 \ell=n+3,\quad \lambda=\ell(\ell+1),\quad b=\frac{10}{3\lambda-8},
 \quad m=(1-b)/3,\quad \alpha=2-2m,\quad \beta=2-4m,\quad
 K_n=m^3\alpha^2\beta,\qquad
 \epsilon_n=\frac{10^{-44}}{(\lambda\ell)^2}.
\]

**Theorem.** At **every even \(n\ge0\)** the completed order space
over \(K\ge K_n\exp(-\epsilon_n)\) is one closed disk, with the
homogeneous seed as its only angular critical point. Every level in
\[
           K_n\exp(-\epsilon_n)\le K<K_n
\]
is a circle with two Kerr resonances. Removing them gives one open
arc per sign. At \(K_n\) only the seed remains, and above it the
fiber is empty. No detached component of this order intersects
the stated region. For every even \(n\ge2\),
\[
                    M_{n-1}<K_n\exp(-\epsilon_n).
\]
Here \(M_j\) is the angular supremum on the non-affine locus of
order \(j\). The [signed counts with prescribed slope ratio](ANGULAR_SWEEP.md#7-signed-counts-with-prescribed-slope-ratio)
hold on the same interval at every even order.

The new cases are \(0,2,4,6,8,10\). For even \(n\ge12\) the
[earlier proof](ANGULAR_SWEEP.md) already gives these statements.
The method below strengthens the spectral certificates at all six
orders, retaining a positive fraction of the exponential remainders.
This yields a quantitative estimate for every candidate in the
interval, including any outside the component obtained by continuation.
The width is very small. The proof does not decide connectivity at
any of these orders over the entire angular range, nor compute the
odd maxima. It is computer-assisted and outside Lean.

## 1. Uniform boxes just below the maxima

Take one of the six new even orders. Let a regular profile with mode
of order **at most** \(n\) have \(K\ge K_n e^{-\epsilon_n}\).
Write \(k=\log(K/K_n)\), so \(-\epsilon_n\le k\le0\) by
[even-order rigidity](FINITE_EVEN.md). We use uniform means
\(\langle\cdot\rangle\) on \([-1,1]\). Set
\[
 \begin{gathered}
 A=1-x^2,\quad L=P/G,\quad J=K/(GP^2),\quad
 f=\log(G/m),\quad v=\log(L/\alpha),\\
 \zeta=-3f-2v,\qquad j=k+\zeta=\log(J/\beta),\qquad
 u=3f+v,\quad e=e^f-1,\quad R(q)=e^q-1-q .
 \end{gathered}
\]
The old spectral certificates use the names \(u,v\) for our
\(f,f+v\), respectively. In this note \(D_x y=-(Ay')'\).
All terminating decimals denote exact rationals.

First, the old box bounds continue to hold. For clarity, put
\(T=\langle G/m\rangle-1\) and
\(a=2m/(3(1-m))+2m/(3(1-2m))<.96\).
Hölder and arithmetic-geometric mean as in
[the phase bound](ORDER_PHASE.md#1-the-upper-bound-by-averaging)
give
\[
 m\langle G^{-1}\rangle\le e^{-k/3}(1-aT)
                \le 1-aT+2\cdot10^{-15}.
\]
Indeed \(T>-1\) and \(\epsilon_n<10^{-15}\). Jensen gives the
lower bound \(1-T\), hence \(T\ge-2\cdot10^{-15}/(1-a)\)
and \(m\langle G^{-1}\rangle\le1+10^{-12}\).
For \(n=0\) the [Green kernel argument](ORDER_ZERO.md#1-normalization-and-a-global-bound-on-q)
therefore gives
\[
 Q/(bA)\le\frac{1-8m/[3(1+10^{-12})]}{b}
           \le 6/5+1/10000<e^{47/256}.
\]
The final exponential comparison is rechecked in the C++ driver.

For the five other orders, let \(H\) be squared \(\pi\) divided by
squared proper length. In §1 of the phase bound the extra additive
term changes the upper estimate to
\[
 \frac Hb\le 1+\frac{3m}b\left[
 \frac{(1-a)(32/(3\pi^2)-1)}{(1+\sqrt a)^2}
 +\frac{2\cdot10^{-15}}{1-a}\right].
\]
This is less than \(1.05\) at order two and \(1.06\) at the
other orders. Here \(K\ge(1-10^{-15})K_2>26/625\).
The [bound on \(G^2P\)](ORDER_LENGTH.md) and
[lower phase estimate](ORDER_PHASE.md#2-a-phase-with-controlled-drift)
use only the latter rational threshold, and are unchanged for
modes of order at most \(n\). The additional polynomial tests
for the upper bound on \(f+v\) at \(n\ge4\) in
[the Jacobi proof](ORDER_HIGHER.md#2-uniform-construction-of-the-boxes)
are redone at \((1-10^{-15})K_n\).
This proves coverage by the original sets of boxes.

## 2. Retaining a quadratic remainder in the spectral bound

The common estimate is
\[
 \boxed{\quad
    \langle R(f)+R(v)+R(\zeta)\rangle
           \le 2^{20}\,64000\,\epsilon_n .\quad}                \tag{1}
\]

We describe exactly how the old tests change. The trial
mode inequality in [order zero](ORDER_ZERO.md#2-the-zero-free-mode-test-and-its-adjoint)
or [the matrix construction](ORDER_TWO.md#2-the-trial-space-and-its-integrated-matrix)
is \(\mathcal E\ge0\). For the matrix choose a nonzero polynomial
vanishing on the mode nodes. Denote its coefficient vector by \(a_i\).
The scalar case uses \(a_0=1\). In both constructions, adding
integrated identities to \(-\mathcal E\) produces the following
diagonal terms with strictly positive weights \(\eta_i\)
(\(\eta_0=1\) in the scalar case):
\[
 \eta_i\big[g_* R(f)+l_*R(v)+j_* R(\zeta)\big].
\]
The starred coefficients are the old \(g,l,j\). The term involving
\(J\) has here been evaluated provisionally at
\(\beta e^\zeta\), while its actual value is \(\beta e^{k+\zeta}\).
The change to the actual integrand is exactly
\[
            -\eta_i (j_*/\beta)(e^{-k}-1)J .
\]
Indeed the multiplier on \(J\) is \(-B=j_*/\beta\)
in each proof. The other terms and all boundary conditions for
the total derivatives are unchanged.

**New interval test.** Subtract \(2^{-20}\) from each of
\(g_*,l_*,j_*\) in the three remainder terms, with no change
to the linear cancellations or any other term. The resulting
provisional form is still nonnegative on every box. The C++
checks also give \(j_*<10001\), hence \(j_*/\beta<16000\).

* At order zero make the three subtractions before checking the
  polynomial bounds in the [pointwise certificate](ORDER_ZERO.md#3-pointwise-certificate).
  The reduced weights of \(R(v)\) and \(R(\zeta)\) still exceed
  \(1/4\) and the other one is positive. Thus the same tail
  comparisons and the bounded-box test apply.
* At the five positive orders the [minimization over \(\log(P/(m\alpha))\)](ORDER_TWO.md#3-logarithmic-multipliers-and-elimination-of-v)
  uses the reduced weights throughout, including in \(h,\Gamma\),
  the quadratic coefficient and the correction for clipping the
  minimum. The original generated polynomial terms are unchanged,
  as they contain the **linear** cancellations and the term \(C_u e\).
  The terms involving \(h,\Gamma\) are recomputed by the modified
  interval code. The reduced weights are checked strictly positive.
  All [Bernstein and lifted tests](ORDER_TWO.md#5-finite-verification-and-rigidity)
  pass. Convexity between endpoint checks in a phase band holds
  before eliminating the log variable. The same weights \(\eta_i\)
  are used at both endpoints of each band.

In the phase coordinates the measure is \(t\,dX=dx\).
Recover the removed remainder and the actual \(J\) term and divide
the integrated inequality by \(2\sum_i\eta_i a_i^2>0\). This yields
\[
  2^{-20}\langle R(f)+R(v)+R(\zeta)\rangle
  \le\big\langle(j_*/\beta)(e^{-k}-1)J\big\rangle
  \le 16000\cdot2\epsilon_n\cdot2 .
\]
The last step uses \(\langle J\rangle=2-4\langle G\rangle<2\).
This proves (1) even when the polynomial vanishes on fewer than
\(n\) nodes.

## 3. Confinement in the Legendre graph norm

Let \(d=400000\sqrt{\epsilon_n}\),
\(\|y\|_X=\|y\|_2+\|D_x y\|_2/\lambda\). The measure in these
norms is the uniform probability measure. Each of \(f,v,\zeta\)
has positive part of \(L^2\) norm at most \(d\) by (1), since
\(y_+^2\le2R(y)\). Using \(3f+2v+\zeta=0\) to bound the negative
parts gives
\[
 \|f\|_2\le2d,\quad \|v\|_2\le3d,\quad
 \|\zeta\|_2\le6d,\quad \|j\|_2\le7d,\quad \|u\|_2\le9d .
\]
Also \(\|e\|_2\le10d\) by \(0<G<1\). As in
[the graph norm argument](ANGULAR_SWEEP.md#2-from-the-mean-to-a-small-graph-norm)
the two flux equations read
\[
 (Qf')'=2me+\alpha(e^v-1),\qquad
 (Qu')'=6me+\alpha(e^v-1)+\beta(e^j-1).
\]
Their sources have mean absolute values at most \(14d,36d\),
respectively, using \(|e^v-1|\le |v|+R(v)\) and
\(|e^j-1|\le|\zeta|+R(\zeta)+|k|\).
We have \(\|(Q-bA)'\|_\infty\le4\|e\|_2<.01b\) by the Dirichlet
kernel for the second primitive of \(6me\), hence
\(|Q-bA|\le.01 bA\). Integrating each flux from both ends bounds
its supremum by the mean absolute source. For \(y=v,j\) this gives
\[
 |y'|\le120d/(bA),\qquad
 |y(x)|\le(200d/b)(1+|\log(1-|x|)|).
\]
The second bound follows by starting in the middle half at a
point with \(|y|\le\sqrt2\|y\|_2\). Consequently
\[
 \|R(y)\|_2^2\le\|y\|_2\,\|y^3e^{2|y|}\|_2
      \le7d\,10^3(200d/b)^3<d^2,
\]
using \(4\cdot200d/b<1/2\) and
\(e^{1/2}\int_0^\infty(1+s)^6 e^{-s/2}ds<10^6\).
Thus \(\|e^v-1\|_2\le4d,\ \|e^j-1\|_2\le8d\), and the same
source bounds hold in \(L^2\). Hardy averaging
from each end, followed by \(|AQ'/Q-A'|\le.03/.99\), gives
\(\|D_x y\|_2\le1.2\|(Qy')'\|_2/b\) for the two fluxes.
As \(b\lambda>10/3\),
\[
                       \|f\|_X<8d,\qquad \|u\|_X<22d .           \tag{2}
\]

## 4. A chart with explicit radii down to degree three

Use the [exact equations and Legendre notation](HIGH_ORDERS.md#1-notation-and-the-reduced-equations),
with the equivalent graph norm in §3. Write
\[
 \eta=\sqrt{2\ell+1}\,P_\ell,\qquad
 f=c+t x+h\eta+F,\qquad
 u_{\rm lin}=(b/\alpha)(\lambda c+(\lambda-2)t x).
\]
The polynomial \(P_\ell\) has endpoint value one at \(1\).
Here \(c,t\) are chart parameters. The unknowns are \(F\)
orthogonal to \(1,x,\eta\), and \(u-u_{\rm lin}\). Define
\(\mathcal I g\) as the Dirichlet second primitive and
\(\mathcal J(g,f)\) as the second primitive of \(g'f'\)
orthogonal to \(1,x\). Write \(H(g,f)=-[(\mathcal I g)f']'\)
and let \(\Pi\) project to \(1,x\). Let \(\mathcal R\) be
the multiplier \(1/[b(\lambda-i(i+1))]\) off degrees \(0,1,\ell\),
zero on these three degrees. Apply the exact update
\[
 \begin{aligned}
 U_*&=-\mathcal J(u,u)+3\mathcal J(u,f)-3\mathcal J(f,f),\\
 N&=2mR(f)+\alpha R(u-3f),\\
 D_*&=\alpha U_*+N+6mH(e^f-1,f),\qquad \rho=\langle\eta D_*\rangle,\\
 (F,u-u_{\rm lin})_{\rm new}&=(\mathcal R D_*,\,U_*-\Pi D_*/\alpha).
 \end{aligned}                                                   \tag{3}
\]
At a fixed point only \(\rho=0\) remains, and then
\[
       k=\log(1-4m\langle e^f-1\rangle/\beta)
             -\log\langle\exp(3f-2u)\rangle .                    \tag{4}
\]
This follows by projection and the mean flux equation as in
[the earlier chart](ANGULAR_SWEEP.md#3-an-effective-chart).

### Bounds for the iteration

The estimates from that chart use only \(\ell\ge3\) here. In detail,
\[
\begin{aligned}
 \|f\|_\infty&\le 2\sqrt\lambda\|f\|_X,\qquad
 \|\sqrt A f'\|_2\le(\sqrt\lambda/2)\|f\|_X,\\
 \|\mathcal J(g,f)\|_X&\le20\lambda\|g\|_X\|f\|_X,\qquad
 \|\mathcal J(g,f)\|_2\le(\lambda/2)\|g\|_X\|f\|_X,\\
 \|H(g,f)\|_2&\le9\lambda\|g\|_2\|f\|_X,\qquad
 |\langle\eta H(g,f)\rangle|\le(\lambda/2)\|g\|_2\|f\|_X .
\end{aligned}
\]
For the first estimate split the evaluation sum before degree
\(\ell\), using \(\sum_{i\ge\ell}(2i+1)/(i(i+1))^2=1/\ell^2\).
The second follows by integration by parts. For unit graph norms
Hardy averaging gives \(\|f'\|_2\le2\lambda\) and integrating from
the nearer end gives \(\|\sqrt A f'\|_\infty\le\sqrt2\lambda\).
The Dirichlet second primitive of \(g'f'\) has sup norm at most
\(2\langle A|g'f'|\rangle\le\lambda/2\), derivative at most
\(8\lambda^2\) and \(A\)-weighted second derivative of \(L^2\)
norm at most \(3\lambda^2\). Projection off degrees zero and one
only decreases both terms of the graph norm. For \(H\), use
\(\|(\mathcal I g)'\|_\infty\le2\|g\|_2\) and
\(\|(\mathcal I g)/A\|_\infty\le\|g\|_2\) by the Green kernel.
The last bound follows by integrating against \(\eta\) by parts
and using \(\|\sqrt A\eta'\|_2=\sqrt\lambda\).
Also \(\|\mathcal R\|_{2\to X}\le(1/\ell+1/\lambda)/b\le\ell\)
by the nearest gaps and \(\|\Pi\|_{2\to X}\le7/6\).

Take
\[
             r_0=\frac{10^{-4}}{\lambda\ell},\qquad
             r_1=\frac{r_0}{4096}.
\]
On \(|c|,|t|,|h|\le r\le r_0\) use the complex ball of radius \(r\)
in the maximum of the two unknown norms. The graph norm of
\(c+t x+h\eta\) is bounded by
\((\sqrt{7/3}+\sqrt{1+4/(3\lambda^2)})r<2.54r\).
Likewise \(\|u_{\rm lin}\|_X<3.76r\) since
\(b\lambda/\alpha<3\). On the double ball
\(\|f\|_X\le5r,\ \|u\|_X\le6r\).
Every exponential argument in (3) has sup norm below \(.01\).

For bounds \(F_0 r,U_0 r\) on the last two graph norms put
\(Z=U_0^2+3U_0F_0+3F_0^2\). Then
\[
 \|U_*\|_X\le20\lambda Zr^2,\qquad
 \frac{\|D_*\|_2}{\lambda r^2}\le
 \frac{1.58}2 Z+
 \frac{1.02}{\sqrt\lambda}
 \left(\tfrac23 F_0^2+1.58(U_0+3F_0)^2\right)
        +18\cdot1.01 F_0^2 .
\]
Indeed \(|R(y)|\le.51|y|^2\) for \(|y|\le.01\).
With \(F_0=5,U_0=6\) the last bound is below 830 and
\(Z=201\). Hence (3) updates into radius \(.16r\), using
\((7/6)/\alpha<7/8\). Cauchy from the double ball gives a
Lipschitz bound \(.16\) on the original one. The unique fixed
point depends holomorphically on the parameters.
There \(\|f\|_X\le2.75r,\ \|u\|_X\le4r\).
For the scalar \(\rho\) use the projected estimate of \(H\),
replacing the factor 18 in the last summand by 1. This gives
\[
                      |\rho|\le150\lambda r^2.                  \tag{5}
\]

### Removing the affine solutions

For \(|c|,|t|\le r\) write the affine profile as
\(G=G_0(1+a x)\), \(G_0=m e^C\), with
\(f_A=C+\log(1+a x)\). Fix \(a\) by
\(t=3\langle x\log(1+a x)\rangle\) and \(C\) by \(\langle f_A\rangle=c\).
For \(r\le s=.001\) the small inverse has \(|a|\le2r\) by
Rouché using \(|t(a)-a|\le6|a|^2\).
Thus \(|C|\le2r\) and \(|h_A|=|\langle\eta f_A\rangle|\le8r^2\).
With
\[
             L_A=1+\frac{(1-a^2)(1-2G_0)}{(1+a x)^2},
             \qquad u_A=3f_A+\log(L_A/\alpha)
\]
we have on \(|x|\le2\) at scale \(s\)
\(|f_A|\le7s,\ |L_A-\alpha|\le13s,\ |u_A|\le32s\).
Cauchy in \(x\) gives both graph norms at most \(43s\).
The linear parts are \(c+tx,u_{\rm lin}\) by the affine formulas.
Cauchy along parameter lines bounds the remainders for \(r\le r_0\)
by \(44r^2/s<r\). Orthogonal projection gives the same estimate
for the \(F\) remainder. Thus these profiles lie in the contraction
ball, and \(\rho(c,t,h_A)=0\), first on real data by the equations
and then by holomorphy.

Put \(z=h-h_A\) and \(\Psi=\rho(c,t,h_A+z)/z\).
On the polydisk of radius \(.99r_0\) this is holomorphic and
bounded by \(150\lambda r_0/.99\) by (5) and maximum modulus
in \(z\). Its linear term is \((6-\lambda)c\) by the
[quadratic residual calculation](EVEN_ORDERS.md#coordinates-on-the-additional-family)
using odd parity of \(\eta\). In particular
\(B=c+\Psi/(\lambda-6)\) vanishes through first degree and
is bounded by \(310r_0\). By Schwarz on complex lines
\[
         |B|\le310r_0(2r_1/(.99r_0))^2 <.31 r_1
\]
on radius \(2r_1\). Its derivative in \(c\) on radius \(r_1\)
is thus bounded by \(.31\). Solving \(c=B\) gives a unique
holomorphic \(c(t,z)\) on the latter disk. Here
\(|h|\le r_1+8r_1^2\), so the fixed point bounds apply at scale
\(r=1.01r_1\). Equation (4) gives \(|k|\le32r_1\) on the complex
disk. Indeed the two logarithms are
bounded by \(1.03(4m/\beta)2.75r\) and \(1.03(3\cdot2.75+8)r\),
respectively.

On real data \(Q/A>0\) by \(\|6m\mathcal I e/A\|_\infty\le
2\|e\|_2\ll b\). The [bootstrap and reconstruction](HIGH_ORDERS.md)
from (3)–(4) produce smooth regular solutions. The line \(z=0\)
consists of affine resonances. Indeed nearby \(z\ne0\) gives
non-affine solutions since an affine function has \(h=h_A\).
On each open half-disk the mode order is constant by endpoint
uniqueness and node simplicity. Near the seed, variation in \(z\)
gives the degree-\(\ell\) Legendre mode in \(f\), whose third
derivative has \(\ell-3=n\) simple interior zeros and positive
left endpoint value. This gives the order and identifies the
sign as \(\operatorname{sgn}z\).

## 5. Counting the entire level

As in [the higher orders](ANGULAR_SWEEP.md#7-signed-counts-with-prescribed-slope-ratio)
choose the slope coordinate
\[
 \mathfrak r=\log(-Q'(1)/Q'(-1)),\qquad
 y=-\frac{3b}{1-b}\tanh(\mathfrak r/2)
   =\frac{3\langle x(e^f-1)\rangle}{1-(1-b)T/b}.
\]
The last identity follows by integrating \(Q''=6G-2\).
On the complex disk of radius \(r_1\), (3) gives
\(\|f\|_2\le2.75\cdot1.01r_1\), so
\(|T|\le3r_1,\ \langle|R(f)|\rangle\le5r_1^2\).
Consequently \(|y-t|\le500r_1^2/b<.001r_1\). By Rouché in \(t\)
there is a unique holomorphic inverse \(t(y,z)\) on the disk
of radius \(.99r_1\). Its differential at zero is \((1,0)\).
The function \(\widetilde k(y,z)=k(t(y,z),z)\) is even under
central reflection by uniqueness, since \(\eta\) is odd.
It is bounded by \(32r_1\) there.

Its quadratic part is at most \(-y^2+2|yz|-6z^2\),
hence at most \(-(y^2+z^2)/2\), on real data. Indeed, at \(n=0\)
substitution of the linear terms
\(G'(0)=m(y-\tfrac32\sqrt7 z)\) and \(W(-1)=15\sqrt7 z\)
in [the order-zero expansion](BRANCH_TOPOLOGY.md#the-local-maximum-at-order-zero)
and division by \(K_0\) give
\[
   -\frac{1095}{968}y^2+\frac{585\sqrt7}{968}yz
                       -\frac{26915}{1573}z^2.
\]
For \(n\ge2\) the [all-order bounds](EVEN_ORDERS.md#bounding-the-quadratic-form)
are \(X<-1,\ |Y_*|<2/\ell,\ Z_*<-3/\ell\) in the coordinates
\(y,\sqrt{2\ell+1}z\) to first order. This gives the claim.

Set \(s_*=4\cdot10^{-8}r_1\). At a real point \(p\) of maximum
norm \(0<s\le s_*\) let \(w\) be a real vector of maximum norm one.
By radial Cauchy each homogeneous term of degree \(i\) on
\(p+\xi w,\ |\xi|\le s\) is bounded by
\(32r_1(2s/(.99r_1))^i\). Cauchy in \(\xi\) now bounds the tail
of the second directional derivative at \(p\) by
\[
       \frac{64r_1}{s^2}\sum_{i\ge4}(2s/(.99r_1))^i<.17 .
\]
Here the worst case is the smallest \(r_1\), at \(n=10\).
The quadratic term contributes at most \(-1\), so the Hessian
is strictly negative and \(\widetilde k\le-.4s_*^2<-\epsilon_n\)
on the square boundary.

Every candidate of §1 lies **strictly inside** this square. In
fact (2) and the \(L^2\) bounds give \(|c|\le2d,\ |t|\le4d,\
|h|\le2d,\ |z|\le3d\), and
\[
        \|F\|_X\le8d,\qquad
        \|u-u_{\rm lin}\|_X\le(22+4\cdot3.76)d<38d .
\]
Since \(64d<r_1\), these data belong to the domain of both
uniqueness arguments in §4. Non-affine candidates have \(z\ne0\)
by the first uniqueness result and therefore satisfy \(\Psi=0\).
An affine resonance satisfies \(\Psi=0\) as well by approximation
by [nearby non-affine profiles](BIFURCATION.md), which need
only stay inside the open uniqueness bounds, irrespective of
their angular values. Thus every candidate lies on the chart.
Using \(|T|\le10d,\ \langle R(f)\rangle\le d^2\) in the exact
slope formula gives \(|y|\le5d<s_*\).

Strict concavity gives one disk by taking the superlevel at
\(-\epsilon_n\), with the origin as its only critical point.
Each lower level in the specified interval cuts each ray from
zero once, transversally. Thus the two affine points split each
level circle into one open interval of either sign. This supplies
a path towards an affine point on the closure of each such
interval. The chart has order \(n\) everywhere, so no lower order
occurs. The strict gap for the odd supremum follows by
[attainment](BRANCH_TOPOLOGY.md).

For completeness let \(\mathfrak r_a>0\) be the positive affine
value and \(\mathfrak r_m\) the maximum on a level circle. Then
\(\mathfrak r_m>\mathfrak r_a\). At \(z=0\) we have
\(\partial_z W(-1)>0\). This derivative starts positive and
cannot vanish, since endpoint uniqueness for the linearized mode
equation would force the entire mode variation to vanish.
Linearizing \(QW'+3Q'W+10G''=0\) would then imply an affine
variation of \(G\), incompatible with unit variation in \(z\).
At the positive affine value, [the transverse sign](AFFINE_SIGN.md)
therefore gives \(\partial_z\widetilde k<0\) at fixed \(y\).
The vertical section through this point continues strictly into
negative \(z\). Strict convexity of the superlevel body gives
a unique extreme at more negative \(y\), where
\(\partial_z\widetilde k=0\). Both section endpoints towards
this extreme are negative, since there is no further affine point.
This proves the following counts. For negative \(\mathfrak r\)
exchange the two signs by reflection.

| \(\mathfrak r\) | Negative sign | Positive sign |
|---|---:|---:|
| \(0\le\mathfrak r<\mathfrak r_a\) | 1 | 1 |
| \(\mathfrak r=\mathfrak r_a\) | 1 | 0 |
| \(\mathfrak r_a<\mathfrak r<\mathfrak r_m\) | 2 | 0 |
| \(\mathfrak r=\mathfrak r_m\) | 1 | 0 |
| \(\mathfrak r>\mathfrak r_m\) | 0 | 0 |

## 6. Arithmetic and replay

The [new driver](detach_finite.py) makes only the stated substitutions
in temporary copies, with checks on the input sources. It uses
the original coefficient files and the same arithmetic assumptions
as the order-zero, order-two and [higher certificates](ORDER_MAXIMA.md).
In particular the interval part needs IEEE binary64 with strict
evaluation, assertions enabled, no fast math and no contraction.
Use Python with SymPy and a C++17 compiler. The printed angular
guards for orders 6, 8 and 10 are the slightly lowered input for
the box bounds in §1. The homogeneous normalization in §2 remains
\(K_n\).

| \(n\) | Box visits in [full replay](detach_finite_replay.txt) |
|---:|---:|
| 0 | 2,812,448 |
| 2 | 6,176,888 |
| 4 | 529,308 |
| 6 | 1,917,076 |
| 8 | 2,190,678 |
| 10 | 4,325,428 |
| Total | 17,951,826 |

Run the following from the repository directory.

~~~sh
python3 -B verify_order_zero_identities.py
python3 -B verify_order_length.py
python3 -B verify_order_phase.py
python3 -B detach_finite.py --audit
python3 -B detach_finite.py --jobs 2 > fresh_finite.txt
cmp fresh_finite.txt detach_finite_replay.txt
~~~

The audit checks rational bounds, source digests and saved counts.
The last two commands regenerate and compare the interval results.
Use the optional flag `--order 2` for a single case. The chart and
topology arguments are mathematical proofs outside the executable
checks.
