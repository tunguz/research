# An explicit interval of exact counts at every even order from twelve

Use ordered axes, \(c=1,\ \Lambda=-1\) and the volume interval \([-1,1]\).
The counts below are for the profile space used in
[the transition diagram](TRANSITION_DIAGRAM.md), with affine resonances
adjoined only where specified. All terminating decimals are exact.

**Theorem.** For every even \(n\ge12\) put
\[
 l=n+3,\quad \lambda=l(l+1),\quad b=\frac{10}{3\lambda-8},
 \quad m=(1-b)/3,\quad \alpha=2(1-m),\quad \beta=2(1-2m),
 \quad K_n=m^3\alpha^2\beta,\quad
 \boxed{\varepsilon_n=10^{-44}/(\lambda l)^2.}
\]
At \(K_n e^{-\varepsilon_n}\le K<K_n\) there is exactly one
non-affine arc of **each sign** at order \(n\). The two arcs complete
to one circle by adding the two affine resonances. There are no
lower orders, even with resonances adjoined. Over the entire closed
interval up to \(K_n\), adjoining the resonances gives a single closed
disk with no critical point of \(K\) except the homogeneous maximum.
At and above \(K_n\) the only possible profile of orders at most
\(n\) is this maximum at equality.
Section 7 gives exact signed point counts throughout the same
interval when the endpoint slope ratio is prescribed as well.

In particular any other component of the signed order-\(n\) locus
stays strictly below this interval, and
\(M_{n-1}<K_n e^{-\varepsilon_n}\) by attainment.
The exponent of \(l\) matches [the asymptotic result](HIGH_ORDERS.md)
with an explicit onset and constant for even orders. The constant
is extremely small. This theorem leaves the wider intermediate
range and the higher orders at the same angular level undecided.

The proof combines a stability estimate for the spectral exclusions
with a quantitative two-coordinate chart. A fractional linear change
of variable makes the tilted affine mode equation exactly reflection
symmetric. This avoids a loss of one power of \(l\) in the width.

## 1. Stability of the global exclusion

Let \(k=\log(K/K_n)\ge-\varepsilon\), where
\(0<\varepsilon\le\varepsilon_n\), and suppose a regular profile has
a mode of order at most \(n\). Use uniform means, set \(A=1-x^2\),
and write
\[
 F=G/m=1+e,\quad f=\log F,\quad T=\langle e\rangle,
 \quad v=\log(P/(\alpha G)),\quad u=3f+v,\quad
 j=\log(K/(\beta GP^2))=k+3f-2u,\quad R(y)=e^y-1-y .
\]
We claim
\[
                         T<10^6\varepsilon/b .                  \tag{1}
\]
The [mean identities](PHASE_LOWER.md#mean-bounds) and weighted
arithmetic-geometric mean give, also for negative \(T\),
\[
 \begin{split}
 a&=\tfrac{4m}{3\alpha}+\tfrac{4m}{3\beta},\quad
 1-a=\frac{b(4b+5)}{(b+2)(2b+1)}\le 2.5 b-3b^2,\\
 \langle 1/F\rangle
 &\le e^{\varepsilon/3}(1-aT),\qquad
 \langle e^2/F\rangle\le(1-a)T+\varepsilon,\\
 \mathcal S&=3R(f)+2R(v)+R(j)+k,\qquad
 \langle\mathcal S\rangle=3(1-a)T .
 \end{split}                                                     \tag{2}
\]
Here \(-1<T<b/(1-b)\) and \(e^{\varepsilon/3}-1\le\varepsilon/2\).
For the reciprocal bound apply Hölder to
\(1/F=e^{-k/3}e^{2v/3}e^{j/3}\).

Suppose (1) fails. Set \(T=b\sigma^2>0\), so
\(\varepsilon\le10^{-6}bT\). The length bounds in
[the medium proof](MEDIUM_PHASE.md) at \(n\ge12,18\) and in
[the large proof](EFFECTIVE_EVEN.md) at \(n\ge200\) still apply
since the three fixed lower thresholds are strictly below
\((1-10^{-40})K_{12},(1-10^{-40})K_{18},(1-10^{-40})K_{200}\),
respectively. We detail the changes to the remaining inputs.

* For \(15\le l\le201\), \(b>8\cdot10^{-5}\) and
  \(\varepsilon\le b^2T/10\). Thus (2) gives
  \(\langle1/F\rangle\le1\), \(\langle e^2/F\rangle\le2.5bT\)
  and \(\langle\mathcal S-k\rangle\le7.5bT\).
  To recover the stronger mean square bound in
  [the finite proof, §2](FINITE_EVEN.md), put
  \(z=e^u/F^2\) and \(S_0=3F+(2z+z^{-2})/F-6\).
  Now \(S_0+6\le e^{\varepsilon}(\mathcal S+6)\), so
  \(\langle S_0\rangle\le3(1-a)T+14\varepsilon\le7.5bT\).
  The same bound on \(G^2P\) and the pointwise calculation there
  give \(3e^2\le1.05 S_0\). This recovers the original constants.
* For \(l\ge203\), (2) instead gives
  \(\langle1/F\rangle\le1\), \(\langle e^2/F\rangle\le2.501bT\)
  and \(\langle\mathcal S-k\rangle\le3\cdot2.501 bT\).
  Use \(2.501\) for \(5/2\) in the initial estimates in
  [the large proof](EFFECTIVE_EVEN.md). The comparison constants
  \(2.75,1.6,0.92,5.03,8,15.1\) for the two norms, kernel,
  first remainder, mean of \(|u|\) and energy still work. The
  smoothed estimate still uses \(4.44,7.8,1.73\).
  In §2 there, \(2.501+0.3\cdot10.06<6\), and in §4
  \(2.501/0.85<3\).
* In both proofs the second flux remainder
  \(D=6mR(f)+\alpha R(v)+\beta R(j)+\beta k\)
  can be negative. The needed bound is on its **absolute** mean.
  Since \(D\ge-\beta\varepsilon\) and
  \(\langle v\rangle\le-2mT/\alpha\), one has
  \[
   \langle |D|\rangle\le2b\langle u\rangle+2\beta\varepsilon
   \le (6-4m/\alpha)bT+2\beta\varepsilon\le6bT .
  \]
  The first remainder \(N=2mR(f)+\alpha R(v)\) stays nonnegative.

The smoothed length tests now give the same \(\sigma<0.54\)
and \(\sigma<0.155\), respectively. All the subsequent tests use
these estimates and the differential equations. Thus the contradictions
in [§§3–5 of the finite proof](FINITE_EVEN.md) and
[§§2–5 of the large proof](EFFECTIVE_EVEN.md) apply verbatim.
This proves (1).

## 2. From the mean to a small graph norm

Let \(D_x y=-(Ay')'\) and
\(\|y\|_X=\|y\|_2+\lambda^{-1}\|D_x y\|_2\), with the polynomial
completion as in [the high-order calculation](HIGH_ORDERS.md).
Set \(d=10^3\sqrt\varepsilon\le 10^{-19} b^{3/2}\).
Then (1)–(2) give
\[
 \langle e^2/F\rangle\le2.501 d^2,\quad
 \langle\mathcal S-k\rangle\le7.501d^2,\quad |k|\le7.501d^2 .
\]
Use \(0<G<1\) from [the maximum test](MATCHING.md) and
\(f^2\le e^2/F\). This gives
\[
 \|e\|_2\le2.8d,\quad \|f\|_2\le1.6d,\quad
 \|v\|_2\le8d,\quad \|j\|_2\le22d,\quad \|u\|_2\le13d.
\]
Indeed positive parts satisfy \(y_+^2\le2R(y)\). Use
\(2v_-\le j_++3|f|+|k|\) and \(j=k-3f-2v\).

The flux sources are
\[
 (Qf')'=2me+\alpha(e^v-1),\quad
 (Qu')'=6me+\alpha(e^v-1)+\beta(e^j-1).
\]
Since \(|e^y-1|\le |y|+R(y)\), their mean absolute values
are bounded by \(15d,35d\), respectively. Also
\(Q=bA+6m\mathcal I e\), with \(\mathcal I\) the Dirichlet
second primitive. Therefore
\(\|(Q-bA)'\|_\infty\le4\|e\|_2\le0.01b\)
and \(|Q-bA|\le0.01bA\).
Integrating each flux from both ends bounds its sup norm by the
mean absolute value of the source. Thus for \(y=v,j\)
\[
 |y'|\le 120d/(b A),\qquad
 |y(x)|\le(200d/b)(1+|\log(1-|x|)|).
\]
Use a point in the middle half with \(|y|\le\sqrt2\|y\|_2\)
and integrate through zero. This logarithmic envelope rules out
narrow exponential spikes at an axis. In fact
\[
 \|R(y)\|_2^2\le\|y\|_2\,\|y^3 e^{2|y|}\|_2
 \le22d\cdot 10^3 (200d/b)^3\le d^2.
\]
For the middle step use \(4\cdot200d/b<1/2\) and
\(e^{1/2}\int_0^\infty(1+s)^6e^{-s/2}\,ds<10^6\).
The same flux source bounds \(15d,35d\) now hold in \(L^2\),
using \(\|e^v-1\|_2\le9d,\ \|e^j-1\|_2\le23d\).

For \((Qy')'=g\), Hardy averaging from each endpoint yields
\(\|y'\|_2\le2\|g\|_2/(0.99b)\).
Since \(|AQ'/Q-A'|\le0.03/0.99\), substitution gives
\(\|D_x y\|_2\le1.2\|g\|_2/b\). Hence
\[
                 \|f\|_X\le8d,\qquad \|u\|_X\le26d .             \tag{3}
\]

## 3. An effective chart

Use \(\eta_j=\sqrt{2j+1}P_j\) for the orthonormal Legendre
polynomials, \(\eta=\eta_l,\ \mu_j=j(j+1)\), and write
\[
 f=c+t x+h\eta+F_*,\qquad u_{\rm lin}
    =(b/\alpha)(\lambda c+(\lambda-2)t x).
\]
Here \(c\) denotes the mean of \(f\), separate from the initial
normalization. \(F_*\) is orthogonal to \(1,x,\eta\).
Use the exact equations (2), (15)–(17) in
[HIGH_ORDERS.md](HIGH_ORDERS.md). For clarity,
\(\mathcal J(g,f)\) is the second primitive of \(g'f'\)
orthogonal to \(1,x\), \(\Pi\) projects onto \(1,x\),
\(H(g,f)=-[(\mathcal I g)f']'\), and
\(\mathcal R\) is the multiplier \(1/[b(\lambda-\mu_j)]\)
off degrees \(0,1,l\), zero on those three degrees. Set
\[
 \begin{split}
 U_*&=-\mathcal J(u,u)+3\mathcal J(u,f)-3\mathcal J(f,f),\\
 D_*&=\alpha U_*+N+6mH(e^f-1,f),\qquad
 \rho=\langle\eta D_*\rangle,\\
 (F_*,u-u_{\rm lin})_{\rm new}
    &=(\mathcal R D_*,\ U_*-\Pi D_*/\alpha).
 \end{split}                                                     \tag{4}
\]
At a fixed point only \(\rho=0\) remains, with \(k\) determined
by the mean flux.

### Constants for the contraction

With norms \(X\) on all inputs of \(\mathcal J\), and
\(L^2,X\) respectively on the two inputs of \(H\),
\[
 \|\mathcal J\|_{X}\le20\lambda,\qquad
 \|H\|_2\le9\lambda,\qquad
 \|\mathcal R\|_{2\to X}\le l .
\]
Indeed for unit \(X\)-norm,
\(\|f\|_\infty\le 2\sqrt\lambda\) by Cauchy–Schwarz,
splitting the squared evaluation sum at \(l\) and using
\(\sum_{j\ge l}(2j+1)/\mu_j^2=l^{-2}\).
Integration by parts gives \(\|\sqrt A f'\|_2\le\sqrt\lambda/2\).
Hardy averaging gives \(\|f'\|_2\le2\lambda\), and
integrating from the nearer end gives
\(\|\sqrt A f'\|_\infty\le\sqrt2\lambda\).
The Dirichlet primitive of \(g'f'\) then has sup norm at most
\(2\langle A|g'f'|\rangle\le\lambda/2\), derivative at most
\(8\lambda^2\), and \(\|Ag'f'\|_2\le3\lambda^2\).
Projection off \(1,x\) can only decrease each graph norm term.
For \(H\) use \(\|(\mathcal I g)'\|_\infty\le2\|g\|_2\),
\(\|\mathcal I g/A\|_\infty\le\|g\|_2\) by the Green kernel,
and \(\|Af''\|_2\le5\lambda\).
The multiplier estimate follows from the nearest gaps \(2l,2l+2\)
by bounding the two parts of the graph norm separately.
On degrees \(j<l/2\) the multiplier norm is at most one.

Put
\[
         r_0=10^{-5}/(\lambda l),\qquad r_1=10^{-6}r_0 .
\]
For complex \(|c|,|t|,|h|\le r\le r_0\) take a ball of radius
\(r\) for the maximum of the two unknown norms in (4).
On its double \(\|f\|_X\le6r,\ \|u\|_X\le8r\), so all exponential
arguments in (4) have sup norm below \(0.01\). Consequently
\[
 \|U_*\|_X\le6320\lambda r^2,\qquad
 \|N\|_2\le2100 l r^2,\qquad
 \|D_*\|_2\le10^4\lambda r^2 .
\]
Use \(|R(y)|\le |y|^2\) there and \(\|e^f-1\|_2\le12r\).
The update has norm at most \(0.1r\).
The directional Cauchy estimate from the double ball gives
Lipschitz constant at most \(0.1\) on the original ball.
Thus the fixed point is holomorphic and unique in that ball.

### Dividing by the affine root

Take \(f_A=C+\log(1+a x)\), with \(C\) fixing the mean and
\(t=3\langle x\log(1+a x)\rangle\). For \(|t|\le10^{-4}\)
the small inverse satisfies \(|a|\le2|t|\), by Rouché on that
circle using \(|t(a)-a|\le6|a|^2\).
Then \(h_A=\langle\eta f_A\rangle\) satisfies
\(|h_A|\le8|t|^2\).

The affine profiles belong to the fixed point ball at their own
\((c,t,h_A)\) for \(|c|,|t|\le r\le r_0\). To see this, write
\(G_0=m e^C,\ G=G_0(1+a x),\ Q=A(1-3G_0-G_0a x)\).
Use \(L=2-2G+(Q f_A')'\) and \(u_A=3f_A+\log(L/\alpha)\).
For \(|c|,|t|\le s=10^{-4},\ |x|\le2\),
\(|C|\le2s,\ |G-m|\le3s,\ |Q|\le0.1,\ |Q'|\le0.08\).
These give \(|f_A|\le7s,\ |L-\alpha|\le7s,\ |u_A|\le30s\).
Cauchy in \(x\) bounds both graph norms by \(31s\).
Their linear parts are \(c+tx,u_{\rm lin}\), so the remainders
at scale \(r\le r_0\) are bounded by \(62r^2/s<r\).
For real data at this smaller scale \(Q/A>0\) and the affine
equations give \(\rho(c,t,h_A)=0\). Holomorphy gives the same
identity on the complex polydisk.

Let \(z=h-h_A(c,t)\) and \(\Psi=\rho(c,t,h_A+z)/z\).
On the polydisk of radius \(r_0/2\) in \((c,t,z)\), the maximum
principle in \(z\) gives \(|\Psi|\le2\cdot10^4\lambda r_0\).
Its linear part is \((6-\lambda)c\) by (17) of the high-order
calculation and odd parity of \(\eta\). Thus
\(B=c+\Psi/(\lambda-6)\) vanishes through first degree.
Schwarz on complex lines gives on the polydisk of radius \(2r_1\)
\[
 |B|\le 21000 r_0(4r_1/r_0)^2<0.34r_1.
\]
On radius \(r_1\) the derivative in \(c\) is at most \(0.34\).
Solving \(c=B\) gives a unique holomorphic \(c(t,z)\) in this
disk. On real data \(Q/A>0\). The smooth bootstrap, flux
reconstruction and simple-zero persistence in
[HIGH_ORDERS.md, §3](HIGH_ORDERS.md) apply directly. In particular
the two open half-disks \(z>0,z<0\) consist of non-affine profiles
of order \(n\) and opposite signs, exchanged by reflection.
The diameter \(z=0\) consists of affine resonances of that order.

## 4. The affine mode at arbitrary tilt

Here is an exact identity also valid away from the chart. For a
tilted affine profile \(Q=b_0 A(1-q x),\ b_0=1-3G_0,\ |q|<1\)
write \(E=10/(3b_0)\). Let
\[
 q=\frac{2a_0}{1+a_0^2},\quad |a_0|<1,\qquad
 x=\frac{X+a_0}{1+a_0X},\quad p=dx/dX,\quad
 T_0=1-qx,\quad g=p^{3/2}T_0^2,\quad Y(X)=g w(x).
\]
Put \(A_X=1-X^2\) and
\(\mathcal L Y=-(A_X^4Y')'/A_X^3+(28/3)Y\), with derivatives
in \(X\). For the regular divided mode \(w\) one obtains
\[
 \mathcal L Y=(E+V)Y,\quad
 V=E\frac{a_0^2(1+X^2)}{1-a_0^2 X^2}
 -\frac{8a_0^2(a_0^2X^4+a_0^2X^2-4X^2+2)}
       {3(1-a_0^2 X^2)^2}.                                      \tag{5}
\]
In fact with \(B=A(1-qx)\) the mode equation is
\(-(B^4 w_x)_x/B^3-(14/3)B_{xx}w=Ew\). Use \(A(x)=p A_X\)
and \(B_{xx}=-2+6qx\) to obtain
\[
 V=(E-28/3)(p/T_0-1)+28qx\,p/T_0-(A_X^4g')'/(A_X^3g).
\]
Substituting \(p/T_0=(1+a_0^2)/(1-a_0^2 X^2)\) and
\(g'/g=-2a_0/(1-a_0X)-5a_0/(1+a_0X)\) gives (5).
In particular the potential is even in \(X\) and quadratic in
tilt to leading order, including the endpoints. At any real
affine resonance \(Y\) therefore has parity \((-1)^n\) by
simplicity and nodal count.

Apply this identity on \(z=0,\ |t|\le r_1\).
Here \(q=G_0a/b_0,\ |b_0-b|\le4r_1,\ |q|\le2r_1/b\).
Use the analytic small inverse \(a_0=q/(1+\sqrt{1-q^2})\).
Put \(E_n=10/(3b)=\lambda-8/3\). Even on the complex disk,
\[
 |E-E_n|\le5\lambda r_1/b<l,\qquad
 \|V\|_\infty\le4\lambda |q|^2<l/4 .
\]
On \(L^2(A_X^3\,dX)\), \(\mathcal L\) has the orthogonal
basis \(P_{i+3}'''\), \(i\ge0\), by the differentiated Legendre
equation and polynomial density. Its eigenvalues are
\((i+3)(i+4)-8/3\). Write \(Y_n\) for its real unit mode and
\(P_\perp\) for orthogonal projection off this mode.
The inverse of \(\mathcal L-E\) on the complement has norm
at most \(1/l\). Thus
\[
 Z=(\mathcal L-E)^{-1}_{\perp} P_\perp V(Y_n+Z)
\]
has a unique holomorphic solution of norm at most one.
For real \(t\), the actual regular mode has nonzero projection
onto \(Y_n\), by the same contraction applied to a hypothetical
orthogonal mode. After normalizing that projection to one, it equals
\(Y_n+Z\). The last scalar equation
\(E_n-E=\langle Y_n,V(Y_n+Z)\rangle_{A_X^3}\)
then extends by holomorphy. Hence \(|E-E_n|\le8\lambda |q|^2\),
so \(|b_0-b|\le 10b|q|^2\). Using
\(C=\log[(1-b_0)/(1-b)]\) and the mean of \(\log(1+a x)\) now gives
\[
                    |c(t,0)|\le100r_1^2/b .                     \tag{6}
\]

## 5. The transverse estimate

We quantify the high-mode argument of [HIGH_ORDERS.md, §3](HIGH_ORDERS.md).
Write \(r=r_0\) and let \(P_H\) denote projection to degrees
\(j\ge l/2\). The identity
\(\mathcal I P_j=A^2P_j''/[\mu_j(\mu_j-2)]\) and the Legendre
equation give \(\|\mathcal I\eta_j/A\|_\infty\le6j^{-3/2}\)
there. Indeed \(|P_j'|\le\mu_j\) by integration from the nearer end.
The squared bounds sum to at most \(100/l^2\) using
\(\lceil l/2\rceil-1\ge 0.45l\). Therefore
\[
 \|\mathcal I P_H g/A\|_\infty\le(10/l)\|g\|_2,\qquad
 \|P_H\mathcal J(g,f)\|_2
       \le(10/l)\|\sqrt A g'\|_2\|\sqrt A f'\|_2 .
\]
For the latter integrate twice using the double endpoint zeros.
Also \(V_g=\mathcal I g/A\) satisfies
\(\|\sqrt A V_g'\|_\infty\le\|g\|_2\) by differentiating the
two linear pieces of the Green kernel in
[the effective proof](EFFECTIVE_EVEN.md). Their squared derivative
norms sum to \(1/(3A)\) at the evaluation point. Thus
\[
 \|H(P_H g,f)\|_2\le12l\|g\|_2\|f\|_X
\]
by \(H(g,f)=V_gD_xf-A V_g'f'\).

Put \(v_0=c+tx\). The low-degree resolvent bound in §3 gives
\(\|(1-P_H)F_*\|_X\le10^4\lambda r^2\). Hence
\[
 e^f-1=v_0+P_H f+g_e,\qquad
 \|g_e\|_2\le11000\lambda r^2 .
\]
For \(D_e=D_*-6mH(v_0,f)\), the preceding estimates give
\[
 \|D_e\|_2\le11000\lambda r^2,\qquad
 \|P_H D_e\|_2\le5000 l r^2 .
\]
For the second bound use \(\|P_H U_*\|_2\le860l r^2\)
and \(\lambda^2 r/l\le(16/15)10^{-5}\).
Define \(F_a\) by
\[
 F_a=6m\mathcal R H(v_0,v_0+h\eta+F_a).
\]
The operator in \(F_a\) has norm at most \(36l\lambda r<0.01\).
Subtracting this equation from (4), using the two bounds for
\(D_e\) after projection to low and high degrees, gives
\(\|F_*-F_a\|_X\le30000\lambda r^2\). Consequently
\[
 \left|\rho-6m\langle\eta H(v_0,v_0+h\eta+F_a)\rangle\right|
        \le6000l r^2.
\]
The subtracted expression is affine in \(h\). Cauchy on radius
\(r/2\) thus bounds \(|\rho_{hh}|\) by \(48000l\) throughout the
half polydisk. It vanishes at zero by (17) in the high-order
calculation. Schwarz gives \(|\rho_{hh}|\le192000l r_1/r\)
when all three coordinates have modulus at most \(2r_1\).
Since \(\Psi=\int_0^1\rho_h(c,t,h_A+s z)\,ds\), this gives
\[
 |\Psi(c,t,z)-\Psi(c,t,0)|\le96000l r_1^2/r .
\]
Apply the contraction in \(c\) from §3. On \(|t|,|z|\le r_1\)
we conclude
\[
 |c(t,z)-c(t,0)|
 \le \frac{96000 l r_1^2}{0.66(\lambda-6)r}
 \le 160000 r_1^2/(lr).                                         \tag{7}
\]

## 6. Counting every profile in the interval

The last mean equation
\[
 k=\log(1-(4m/\beta)\langle e^f-1\rangle)
      -\log\langle\exp(3f-2u)\rangle
\]
is analytic with \(|k|\le 300r_1\) on our complex disk.
Indeed use (4) at scale \(2r_1\) and \(|e^y-1|\le1.01|y|\)
for the small arguments. The mean identity (2) extends analytically,
giving
\[
 |k-3(1-a)c|\le 2\cdot10^5 r_1^2 .
\]
Here \(a\) is from (2), and we used
\(\|f\|_2\le12r_1,\ \|u\|_2\le16r_1\)
to bound the quadratic remainders. By (6)–(7) and
\(3(1-a)\le25/\lambda\),
\[
                         |k|\le10^{12}r_1^2 .                    \tag{8}
\]
On reflection \((t,z)\mapsto(-t,-z)\). Along each real ray
\((t,z)=s(t_0,z_0)\), \(\max(|t_0|,|z_0|)=1\), the function
\(k(s)\) is even. Its quadratic coefficient is at most \(-1/2\)
by [the even Hessian calculation, (9)](EVEN_ORDERS.md).
Indeed its coordinates to first order there are
\((t_0,\sqrt{2l+1}\,z_0)\), and the bounds
\(X<-1,\ |Y_*|<2/l,\ Z_*<-3/l\) give that estimate by
\(2|t_0z_0|\le t_0^2+z_0^2\).

Let \(s_*=10^{-7}r_1\). By Cauchy applied to (8), the derivative
of all terms of degree four and higher has absolute value bounded by
\[
 10^{12}s\sum_{i\ge4}i(s/r_1)^{i-2}<0.05s
 \qquad (0<s\le s_*).
\]
Thus \(k'(s)<-0.95s\) and the outer boundary lies below
\(-0.47s_*^2<-\varepsilon_n\). Each lower level in the theorem
intersects every ray exactly once with continuously varying radius.

Finally (3) gives \(d\le s_*/10\) and
\(|c|,|t|,|h|\le3d\) for every candidate in the interval, using
\(t=3\langle xf\rangle\). In particular \(|z|\le4d\).
The two unknowns of (4) have norms at most \(50d<r_1\),
so they coincide with the unique fixed point. A non-affine profile
must have \(z\ne0\), since otherwise the affine solution has these
same coordinates. It satisfies \(\Psi=0\), hence it lies inside
the chart just counted. Any affine resonance in this small ball
also satisfies \(\Psi=0\) by approximation by nearby non-affine
profiles from [local bifurcation](BIFURCATION.md). Those profiles
need only lie inside the chart bounds for the two uniqueness
arguments, which hold on an open neighborhood of the resonance.
This excludes every lower order and every other component.
The diameter splits the circle into the two claimed arcs.
For higher levels the result also follows from
[the exact even maxima](FINITE_EVEN.md).

## 7. Signed counts with prescribed slope ratio

Fix a level in the interval strictly below \(K_n\), and write
\(\mathfrak r=\log(-Q'(1)/Q'(-1))\).
Let \(\mathfrak r_a>0\) be its positive affine value and
\(\mathfrak r_m\) its maximum on the circle.
Then \(\mathfrak r_m>\mathfrak r_a\) and the following are
the exact counts of ordered non-affine profiles at order \(n\).

| Ratio parameter | Negative sign | Positive sign |
|---|---:|---:|
| \(0\le\mathfrak r<\mathfrak r_a\) | 1 | 1 |
| \(\mathfrak r=\mathfrak r_a\) | 1 | 0 |
| \(\mathfrak r_a<\mathfrak r<\mathfrak r_m\) | 2 | 0 |
| \(\mathfrak r=\mathfrak r_m\) | 1 | 0 |
| \(\mathfrak r>\mathfrak r_m\) | 0 | 0 |

For negative ratios in this logarithmic convention reflect and
exchange signs. Both thresholds depend on \(K,n\). They are
uniquely specified by the chart below, with the second obtained by
a tangency condition.

Indeed direct integration of \(Q''=6G-2\) gives
\[
 y=-\frac{3b}{1-b}\tanh(\mathfrak r/2)
   =\frac{3\langle x(e^f-1)\rangle}{1-(1-b)T/b},
 \qquad T=\langle e^f-1\rangle.
\]
On the complex disk of radius \(r_1\) we have \(|T|\le13r_1\)
and \(\langle|R(f)|\rangle\le144r_1^2\), so
\(|y-t|\le500r_1^2/b<0.001r_1\).
By Rouché in \(t\) there is a unique analytic inverse \(t(y,z)\)
for \(|y|,|z|\le0.99r_1\). Its differential in these variables
at zero is \((1,0)\). Thus the function
\(\widetilde k(y,z)=k(t(y,z),z)\) has the same Hessian at zero,
the same bound (8) and the same central symmetry.

On the real square of radius \(s_*\), its Hessian is negative
definite. To see this, let \(p\) have maximum norm \(s\le s_*\)
and let \(v\) have maximum norm one. Each homogeneous Taylor term
of degree \(i\) on \(p+\zeta v,\ |\zeta|\le s\), is at most
\(10^{12}r_1^2(2s/(0.99r_1))^i\) in absolute value by the radial
Cauchy estimate. Cauchy again in \(\zeta\) bounds the tail of the
second directional derivative for \(s>0\) by
\[
 2\cdot10^{12}\frac{r_1^2}{s^2}
       \sum_{i\ge4}(2s/(0.99r_1))^i<0.34 .
\]
The quadratic part contributes at most \(-1\).
The square boundary therefore has
\(\widetilde k\le-0.33s_*^2<-\varepsilon_n\).
All profiles of the specified levels lie strictly inside this
square by (3) and the formula for \(y\).

Consequently the closed superlevel body is strictly convex, its
vertical sections are intervals, and the extremal \(y\)-values
occur at unique points with \(\partial_z\widetilde k=0\).
At \(z=0\), the derivative in \(z\) of \(G'''(-1)/G(-1)\)
is positive. At the seed this follows from \(P_l'''(-1)>0\).
It cannot vanish anywhere on the diameter since linearizing
the regular mode equation at an affine profile would then give
identically zero mode variation by endpoint uniqueness. The
variation of \(G\) would be affine by linearizing
\(QW'+3Q'W+10G''=0,\ W=G'''/G\) from
[the divided system](BIFURCATION.md), forcing zero variation of
\(h-h_A(c,t)\), a contradiction. The same argument holds at
fixed \(y\) because \(z\) is unchanged by the inverse chart.
Hence \(z\) has the first-axis sign, and at the affine point
with \(\mathfrak r>0\) the
[fixed-ratio transverse sign](AFFINE_SIGN.md) gives
\(\partial_z\widetilde k<0\).
The section there extends strictly into \(z<0\), so its \(y\)
value is interior to the projection of the body. Farther towards
the negative \(y\)-extreme both endpoints of every nonempty
section have negative \(z\), by continuity and absence of another
affine point. This gives precisely the table.

### Replay and scope

Run `python3 -B verify_angular_sweep.py` with SymPy for the new
identities and constant comparisons. This supplements the existing
replays in [FINITE_EVEN.md](FINITE_EVEN.md),
[EFFECTIVE_EVEN.md](EFFECTIVE_EVEN.md) and
[EVEN_ORDERS.md](EVEN_ORDERS.md), plus the transverse signs checked
in [AFFINE_SIGN.md](AFFINE_SIGN.md). The analytic arguments are outside
Lean. The new quantitative exclusion concerns only a narrow interval
at each specified even order.
