# Effective global rigidity for all large even orders

Use \(\Lambda=-1,\ c=1\) and the ordered volume interval \([-1,1]\).
The regular modes include the Kerr resonances by the divided-mode
convention of [the compactness theorem](COMPACTNESS.md). Put
\[
 l=n+3,\quad \lambda=l(l+1),\quad b=\frac{10}{3\lambda-8},\qquad
 m=(1-b)/3,\quad \alpha=2(1-m),\quad\beta=2(1-2m),\quad
 K_n=m^3\alpha^2\beta .
\]

**Theorem.** Let \(n\ge200\) be even. If a regular mode has at
most \(n\) interior zeros and \(K\ge K_n\), then
\[
 G=m,\qquad Q=b(1-x^2),\qquad P=m\alpha,\qquad K=K_n .
\]
In particular this is an order-\(n\) homogeneous resonance. With
\(M_j\) the supremum on non-affine profiles of order \(j\),
\[
                 K_{n-1}<M_{n-1}<K_n=M_n<K_{n+1}.
\]
The non-affine range at this even order is exactly \((0,K_n)\).

This gives an explicit onset for the even maximum in the earlier
[asymptotic theorem](HIGH_ORDERS.md). The proof uses just one
analytic estimate on a whole half-line of orders. There is no search
for polynomial multipliers of increasing degree. It does use the
[computer-assisted upper length bound](TRANSITION_DIAGRAM.md#9-an-explicit-interval-and-a-finite-order-exclusion).
The [companion](verify_effective_even.py) checks the constants and
several identities. The proof is outside Lean.

## 1. Initial bounds

Use normalized uniform means and norms in the indicated variable.
Thus \(\langle g\rangle_x=\int_{-1}^1 g\,dx/2\).
Write
\[
 A=1-x^2,\ F=G/m,\ e=F-1,\ f=\log F,\ L=P/G,\ J=K/(GP^2),
 \quad v=\log(L/\alpha),\quad u=3f+v,\quad
 k=\log(K/K_n),\quad R(y)=e^y-1-y .
\]
Here \(e\) is a dependent variable. Let \(T=\langle e\rangle_x=b\sigma^2\)
with \(\sigma\ge0\). By the [mean estimates](PHASE_LOWER.md#mean-bounds),
\(0\le T\le b/(1-b)\), \(0<F<1/m<3.01\), and
\[
 \left\langle e^2/F\right\rangle_x\le\eta=\tfrac52 bT,\qquad
 \langle 3R(f)+2R(v)+R(3f-2u+k)\rangle_x\le 3\eta .
\]
In particular \(\langle 1/F\rangle_x\le1\).
Also \(\|e\|_{2,x}\le2.75 b\sigma,\ \|f\|_{2,x}\le1.6 b\sigma\)
using \(f^2\le e^2/F\), and \(\langle R(f)\rangle_x\le\eta\).

Let \(ds=dx/\sqrt Q,\ 0\le s\le\ell,\ H=(\pi/\ell)^2\) and
\(L_*=\log(3l)\). Throughout \(l\ge200,\ 3/l^2\le b\le 10/(3l^2)\).
Since \(K_n>0.043895589\), the length estimate cited above gives
\[
 \ell<0.54915\pi(n+1)+5.642,\qquad H/b>0.982 .
\]
Indeed \(1/\sqrt b\ge l\sqrt{3/10}\) and \(n+1=l-2\).
The [smoothed square-root bound](PHASE_LOWER.md#testing-with-a-smoothed-square-root)
before completing the square gives
\[
 0.982<H/b\le 1-(1-b)(0.76\sigma^2-1.73 b S\sigma),
 \qquad S=\sqrt{\log(1+4/b)} .
\]
Since \(bS<0.0003\) this implies \(\sigma<0.155\).

Write \(\Delta=Q-bA\) and \(q=\|\Delta/(bA)\|_\infty\).
The Dirichlet inverse of \(\Delta''=6me\) gives
\[
 \Delta(x)/A(x)=-6m\langle h_x(y)e(y)\rangle_y,\qquad
 h_x(y)=
 \begin{cases}
 (1+y)/(1+x),&y\le x,\\
 (1-y)/(1-x),&y>x .
 \end{cases}
\]
The mean of \(h_x\) is \(1/2\) and its variance is \(1/12\).
Since \(\langle|e|\rangle_x\le2.75b\sigma\),
\(\langle F(h_x-1/2)^2\rangle_y\le0.084\), with \(F\) evaluated at
\(y\). Cauchy–Schwarz now gives
\[
                   q\le \sigma^2+0.92\sigma\le1.08\sigma .       \tag{1}
\]
In particular \(Q\ge0.83 bA\) and \(|H/b-1|\le q\) by integrating.

The [logarithmic equations](HIGH_ORDERS.md#1-notation-and-the-reduced-equations)
give
\[
 \begin{aligned}
  (Q f_x)_x&=-b\lambda f+\alpha u+N,\qquad N=2mR(f)+\alpha R(v),\\
  (Q u_x)_x&=-2b u+D,\qquad
  D=6mR(f)+\alpha R(v)+\beta R(3f-2u+k)+\beta k,\qquad u_{xx}\le0 .
 \end{aligned}                                                    \tag{2}
\]
Both remainders are nonnegative. We have
\[
 \langle N\rangle_x\le5.03 b^2\sigma^2,\quad
 \langle D\rangle_x=2b\langle u\rangle_x\le6b^2\sigma^2,\qquad
 \langle|u|\rangle_x\le8b\sigma.
\]
Indeed \(\langle v\rangle_x\le0\) by the mean flux, \(f\le e\), and
\(|v|\le R(v)+\sqrt{2R(v)}\) by considering its two signs.
Thus \(\|(Qu_x)_x\|_{1,x}\le17 b^2\sigma\). Its integral is zero, so
\(\|Q u_x\|_\infty\le17 b^2\sigma\). Consequently
\[
 \langle\sqrt A |u_x|\rangle_x\le33 b\sigma,\qquad
 \langle\sqrt A |f_x|\rangle_x\le4.3\sqrt b\,\sigma .             \tag{3}
\]
Use \(\alpha\le1.334\). For the second inequality test the \(f\) flux against \(e\). Since
\(-e(e^v-1)\le e^2/2+2R(v)\), we have
\[
 \langle Q F f_x^2\rangle_x
 =-\langle e(2me+\alpha(e^v-1))\rangle_x\le15.1b^2\sigma^2 .
\]
The pointwise estimate follows for \(v\ge0,\ e<0\) from \(-e\le1\)
and \(v\le\sqrt{2R(v)}\), and for \(v<0,\ e>0\) from
\(1-e^v\le\sqrt{2R(v)}\). Now use \(\langle1/F\rangle_x\le1\)
and Cauchy–Schwarz.

## 2. The length shift is strictly quadratic

The crucial improvement over an additive length error is
\[
              \delta=(b-H)/b\ \ge\ 0.98\sigma^2 .                \tag{4}
\]
Use the Legendre operator \(\mathcal D_x g=-(A g_x)_x\).
Its regular eigenfunctions \(P_j\) have \(P_j(1)=1\) and eigenvalues
\(\mu_j=j(j+1)\). Since \(l\) is odd, \(\lambda-\mathcal D_x\)
is invertible on even functions. Set
\[
 h=4\sqrt A/\pi-1,\qquad
 \widetilde h=\lambda(\lambda-\mathcal D_x)^{-1}h .
\]
Both have mean zero. We claim
\[
 \|h-\widetilde h\|_\infty\le 0.18,\qquad
 \|\sqrt A\,\widetilde h_x\|_\infty\le16 L_* .                  \tag{5}
\]

Here are details of the bounds. The expansion \(h=\sum h_jP_j\)
has only even \(j\ge2\). With \(a_i=4^{-i}\binom{2i}i\), its
coefficients satisfy
\[
 h_j=-\frac{2(2j+1)a_{j/2}^2}{(j-1)(j+2)},\qquad |h_j|\le3/j^2 .
\]
In fact \((\mathcal D_x-2)\sqrt A=-1/\sqrt A\).
The mean of \(P_{2i}(\cos\theta)\) on \([0,\pi]\) equals \(a_i^2\)
by expanding the two factors \((1-re^{\pm i\theta})^{-1/2}\) in
the Legendre generating function and taking the constant Fourier
term. Integration by parts gives the coefficient and induction
gives \(a_i^2\le1/(3i+1)\).
We have \(\|P_j\|_\infty\le1\) and
\(\|\sqrt A\,P_j'\|_\infty\le\sqrt{\mu_j}\) by differentiating
\(P_j^2+A(P_j')^2/\mu_j\).
For \(j\le 2l,\ j\ne l\) use
\[
 \frac{\lambda}{|\lambda-\mu_j|}\le\frac{l}{|l-j|},
 \qquad
 \frac{|h_j|\mu_j}{|\lambda-\mu_j|}
       \le\frac{4.5}{l|l-j|}.
\]
In the derivative sum the bound is \(3.7l/(j|l-j|)\).
The sums of \(1/|l-j|\) and \(l/(j|l-j|)\) on this range are
at most \(2+\log l\) (with the even restriction)
and \(3L_*\) respectively by harmonic sums. For the first sum,
the distances to \(l\) are odd, with
\(\sum_{k=1}^{(l-1)/2}(2k+1)^{-1}\le\frac12\log l\).
For \(j>2l\) use \(\lambda/|\lambda-\mu_j|\le2l^2/j^2\).
The two tails are bounded by \(2.25/l\) and \(1\). Thus the sup error in (5)
is bounded by \((4.5(2+\log l)+2.25)/l\le0.18\). This proves
(5) and justifies termwise testing, also by the convergence of
the Legendre expansions in the operator domain for \(\widetilde h\).

The integral of \(h\) from 0 to \(x\in[0,1]\) is at least
\(h(0)x(1-x^2)\). Indeed the nonconstant coefficients of its
even power series are negative, and the integral vanishes at one.
By (5) the change in this integral for \(\widetilde h\) is bounded
by \(0.18\min(x,1-x)\). Since
\(x(1-x^2)\ge(3/4)\min(x,1-x)\) and \(h(0)>1/4\), the latter
integral is still nonnegative. Since the even part of \(u\) is nonincreasing on
\([0,1]\) by concavity, \(\langle\widetilde h u\rangle_x\ge0\).

For the derivative error use
\[
             \langle A\widetilde h_x^2/F\rangle_x\le 2.1 .       \tag{5a}
\]
In fact the mean without \(1/F\) is the sum of
\(\mu_j h_j^2\lambda^2/((2j+1)(\lambda-\mu_j)^2)\).
At \(j\le l/2\) use \(\lambda/(\lambda-\mu_j)\le1.34\) and
\(\langle A (\partial_x h)^2\rangle_x=16/(3\pi^2)\), where the derivative
here is that of \(h\). The low sum is less than one by orthogonality
of \(\sqrt A P_j'\) and Bessel's inequality. For \(j>l/2\)
use \(\mu_j/(2j+1)\le0.51j\) and
\(\lambda/|\lambda-\mu_j|\le l/|j-l|\).
The remaining sum is at most \(0.51\cdot9\cdot8\pi^2/(3l)<122/l\).
The change caused by \(1/F\) is at most
\((16L_*)^2\cdot1.6 b\sigma\) by Cauchy–Schwarz and
\(\langle 1/F\rangle_x\le1\). This proves (5a).

Test the first equation of (2) against \(\widetilde h\) and use
self-adjointness. Inserting (1), (5), (5a) and the energy estimate
in §1 gives
\[
 \begin{aligned}
 b\lambda\langle h f\rangle_x
 &=\langle \widetilde h(\alpha u+N)+\widetilde h_x\Delta f_x\rangle_x\\
 &\ge -10.06 b^2\sigma^2-1.08 b\sigma\sqrt{2.1\cdot15.1b\sigma^2/0.83}.
 \end{aligned}
\]
As \(e=f+R(f)\), the arcsine Jensen inequality
\(H\le1-3\langle(1+h)G\rangle_x\) of
[the phase estimate](ORDER_PHASE.md#1-the-upper-bound-by-averaging)
now gives, using \(b\lambda\ge10/3\),
\[
 \delta\ge(1-b)(1-6b-2.1\sqrt b)\sigma^2\ge0.98\sigma^2 .
\]
This proves (4). Since \(H/b>0.982\), we can use
\[
                 \sigma<0.136,\qquad q\le1.06\sigma
\]
from now on, by the first inequality of (1).

## 3. Phase coordinates and the trial functions

Put
\[
 \theta=\sqrt H s,\quad X=-\cos\theta,\quad d=1-X^2,\quad x=x(X),
 \quad t=dx/dX,\quad w=d\,t_X/t,\quad r=\sqrt{Q/H}=t\sin\theta .
\]
In particular
\(t>0\) extends smoothly through the endpoints. If
\(\varphi=\arccos(-x)\), then
\[
  \sqrt{(1-q)b/H}\le \varphi_\theta=\sqrt{Q/(HA)}
                                  \le \sqrt{(1+q)b/H}.
\]
The same bounds hold for \(\sin\varphi/\sin\theta\) by integrating
from the nearer endpoint and using concavity of sine. More explicitly,
\(\min(\varphi,\pi-\varphi)\) is between these factors times
\(\min(\theta,\pi-\theta)\), by integrating from both endpoints.
The lower factor is at most one and the upper factor at least one.
Since \(t=\varphi_\theta\sin\varphi/\sin\theta\), (1), (4) and
\(H/b>0.982\) give
\[
    0.85\le t\le1.17,\qquad \|t-1\|_\infty\le2.16\sigma .         \tag{6}
\]
In (3) the derivative bounds become
\[
 \langle\sqrt d\,|f_X|\rangle_X\le5\sqrt b\,\sigma,\qquad
 \langle\sqrt d\,|u_X|\rangle_X\le37 b\sigma .                  \tag{7}
\]
Indeed in these integrals the \(t\) in the derivative cancels
the Jacobian, leaving a factor \(\sin\theta/\sin\varphi\le1.1\).

Define
\[
 a=\frac{(1-b)e-b\delta}H,\qquad p=\frac{r_\theta}r,\qquad
 h_1=p-\cot\theta=\frac w{\sqrt d}.
\]
Since \(r_{\theta\theta}=(3G-1)r/H\),
\[
 h_{1,\theta}+2\cot\theta\,h_1+h_1^2=a,\qquad
 (\sin^2\theta\,t_\theta)_\theta=\sin^2\theta\,t a .
\]
We have \(\|a\|_{2,X}\le3.3\sigma\) by (1), (6) and the norm of \(e\).
Indeed in the \(x\)-mean square of \(Ha\) the cross term is
nonpositive as \(\langle e\rangle_x=T\ge0\).
The second equation yields
\[
 \|h_1\|_\infty\le5.3\sigma .                         \tag{8}
\]
In detail, integrate from 0 on the left half and from \(\pi\)
on the right. Cauchy–Schwarz gives on the left
\[
 |h_1|\le\frac{1.17}{0.85}\|a\|_{2,X}
       \frac{\sqrt{2\int_0^\theta\sin^3 z\,dz}}{\sin^2\theta}
       \le\frac{1.17}{0.85}\sqrt{4/3}\|a\|_{2,X},
\]
using the elementary integral of \(\sin^3 z\). Introduce the linear operator
\[
 (\mathcal T v)(X)=
 \frac{-X}{d^{3/2}}\int_{-1}^X\sqrt{1-y^2}\,v(y)\,dy
 \quad(-1<X\le0),
\]
extended to the other half by reflection. This operator preserves
nonnegativity and \(\|\mathcal T\|_{\infty\to\infty}\le1/2\)
since \(\sqrt{1-y^2}\le\sqrt d\) in the integral and
\(-X/(1-X)\le1/2\). Its adjoint has sup norm at most one, since
on the left half
\[
   \mathcal T^*1(y)=\sqrt{1-y^2}
          \int_y^0\frac{-X\,dX}{(1-X^2)^{3/2}}=1-\sqrt{1-y^2}.
\]
The first differential equation yields
\[
                     h_1\cot\theta=\mathcal T(a-h_1^2).          \tag{9}
\]

### The mode

Write \(Y=Q^{7/4}W\) with \(W\) the regular mode. The
[Liouville equation](HIGH_ORDERS.md#length-from-the-oscillation-mode)
takes the form
\[
 -Y_{\theta\theta}+(V_0+V)Y=E Y,\qquad
 V_0=35(\cot^2\theta/4+1/6),\quad E=10/(3H),
\]
\[
 V=35[-a/6+(h_1\cot\theta)/2+h_1^2/4],
 \qquad \|V\|_{2,X}\le19.25\sigma .                              \tag{10}
\]
The numerical bound in (10) uses \(\|a\|_{2,X}\le3.3\sigma\) above.
For every order, regardless of parity or the size of \(K\), the
regular phase geometry alone gives the **exact contraction**
\[
 \|V\|_{2,X}\le (35/6)\|a\|_{2,X}.
\]
To verify it let \(h=h_1,\ c=h\cot\theta,\ v_0=V/35\).
In the mean \(\sin\theta\,d\theta/2\), integration by parts gives
\[
 \langle ac\rangle=2\langle c^2\rangle+\tfrac12\langle h^2\rangle+
       \langle c h^2\rangle,\qquad
 \langle ah^2\rangle=\tfrac53\langle c h^2\rangle+\langle h^4\rangle .
\]
Indeed \(a=h_\theta+2c+h^2\) and \(h\) vanishes at both ends.
Expanding the square now gives
\[
 \langle a^2/36-v_0^2\rangle
 =\left\langle \frac{c^2+h^2}{12}
                 +\frac{c h^2}{18}+\frac{h^4}{48}\right\rangle
 \ge0
\]
by positive definiteness of the quadratic in \(c,h^2\).
The linear operator \(\mathcal T/2-I/6\) also has \(L^2\)
norm at most \(1/6\). Indeed, for a smooth input \(v\) solve
\(h_\theta+2\cot\theta\, h=v\) separately on each half starting
at its outer endpoint. This gives \(c=h\cot\theta=\mathcal T v\)
and the first integration by parts without the \(c h^2\) term.
The two middle boundary terms vanish separately since
\(\cos(\pi/2)=0\). It follows that
\(\langle v^2/36-(c/2-v/6)^2\rangle
=\langle(c^2+h^2)/12\rangle\ge0\), proving the bound by density.

In the reference case \(V=0\) use the real eigenfunctions \(Y_j\) of norm one
for **ordinary integration in \(\theta\)** and eigenvalues
\[
 E_j=(j+3)(j+4)-8/3,\qquad
 Y_j=c_j\sin^{7/2}\theta\,P_{j+3}'''(\cos\theta).
\]
The expression follows by differentiating the Legendre equation
three times. The reference at our chosen degree is
\(E_n=10/(3b)\), so
\[
                     E-E_n\ge l^2\delta .                      \tag{11}
\]
We need only the following variational fact. If the mode has at
most \(n\) interior zeros, some nonzero element of the span
\(Y_0,\dots,Y_n\) has perturbed Rayleigh quotient at least \(E\).
Indeed choose a combination vanishing at every such zero. Completing
the square against \(Y_\theta/Y\) on each nodal interval proves
the bound as in [the trial-space argument](ORDER_TWO.md#2-the-trial-space-and-its-integrated-matrix).
The combinations vanish to order at least \(7/2\) at both ends.

### Uniform bounds on the reference basis

We use
\[
  \|Y_j\|_\infty\le1.5,\qquad
  \|(Y_j)_\theta\|_\infty\le r_j,\qquad r_j=j+7/2 .              \tag{12}
\]
For details put \(y=Y_j,\ R_0=r_j,\ Q_0=R_0^2-(35/4)\csc^2\theta\),
so \(y''+Q_0 y=0\). The energy \(y'^2+Q_0y^2\) increases up to
\(\pi/2\). Its value there is at most \(0.7R_0^2\). Indeed
\[
 c_j^2=R_0\,j!/(j+6)!,
\]
by three integrations by parts using the differentiated Legendre
equations. For \(j=2h\) the center value \(y^2\) is
\(R_0 a_h a_{h+3}\), and for \(j=2h+1\) the center value \(y'^2\)
is \(R_0(2h+1)(2h+7)a_h a_{h+3}\), from the explicit Legendre
coefficients. The other center datum vanishes by parity.
Use \(a_i^2\le1/(3i+1)\). After squaring and clearing denominators
both bounds have positive polynomial differences in \(h\), checked
in [the arithmetic companion](verify_effective_even.py).

While \(Q_0<0\) on the left, take the sign positive, so \(y'>0\)
is increasing up to the turning point
\(\theta_0=\arcsin(\sqrt{35/4}/R_0)\). Thereafter the energy bounds
\(|y'|\le R_0\), proving the derivative bound by reflection.
For \(j=0,1\) the squares are respectively
\((35/32)\sin^7\theta\) and \((315/32)\sin^7\theta\cos^2\theta\).
Both satisfy the claimed bound, using
\(x^2(1-x^2)^3\le27/256\) in the second case. For \(j\ge2\), so
\(R_0\ge5.5\), the derivative stays positive to
\(\theta_1=\theta_0+0.89/R_0\). Indeed until a first derivative zero
we have \(y\le\theta y'(\theta_0)\), and
\(Q_0\le2R_0^2(\theta-\theta_0)/\theta_0\) by concavity of sine.
Integrating \(-y''=Q_0y\) from \(\theta_0\) shows a relative
decrease of the derivative of at most
\(0.89^2+2(0.89)^3/(3R_0\theta_0)<1\).
Since \(\theta_1<0.75\), \(\cos\theta_1>0.71\),
we have \(R_0\sin\theta_1\ge\sqrt{35/4}+0.63\), hence
\(Q_0\ge0.316 R_0^2\) from \(\theta_1\) to the center. The energy
bound now proves (12).

For \(0\le i,j\le n\) define \(k_{ij}=2Y_iY_j/\sin\theta\).
Then
\[
 \|k_{ij}\|_{2,X}\le4.5\sqrt{L_*},\qquad
 \|k_{ij}\|_\infty\le5l .
\]
For the sup bound use \(|Y_i|\le1.5\) and
\(|Y_j|\le(l+1/2)\min(\theta,\pi-\theta)\).
For the first bound, the integral of \(Y_i^2/\sin\theta\)
from 0 to \(1/l\) is less than 0.8 using the derivative estimate
and \(\sin\theta\ge2\theta/\pi\). From \(1/l\) to the center it
is at most \(2.25\log(2l)\). Thus the whole integral is bounded by
\(4.5L_*\), and \(\|k_{ij}\|_{2,X}^2=2\int Y_i^2Y_j^2/\sin\theta\,
d\theta\le20.25L_*\).

## 4. Removing the linear mode shift

Write \(\mathcal D=-(d\partial_X)'\) in \(X\). All remaining means
and norms without an indicated variable refer to \(dX/2\).
The perturbation matrix has entries
\[
   D_{ij}=\langle k_{ij}V\rangle,\qquad
   |D_{ij}|\le M=87\sqrt{L_*}\,\sigma .
\]
The estimate linear in \(\sigma\) is adequate except for the
last diagonal. On that diagonal, by (9)–(10) put \(p_*=k_{nn}\),
\[
 B=35(-p_*/6+\mathcal T^*p_*/2),\quad
 C=35(p_*/4-\mathcal T^*p_*/2),\qquad
 D_{nn}=\langle B a+C h_1^2\rangle .                          \tag{13}
\]
The two kernels are even by parity. With \(P_*=27\sqrt{L_*}\),
\[
 \|B\|_2\le P_*,\quad \|B\|_\infty\le117l,\quad
 |\langle B\rangle|\le15,\quad \|C\|_2\le41\sqrt{L_*}.
\]
For the first bound use the adjoint of the linear contraction
after (10), and for the last use \(C=35p_*/12-B\).
The mean bound uses \(p_*\ge0,\ \langle p_*\rangle=1\) and
\(0\le\mathcal T1\le1/2\). Let \(B_0=B-\langle B\rangle\).
Then \(\|B_0\|_2\le P_*,\ \|B_0\|_\infty\le118l\).
Since \(\langle te\rangle=b\sigma^2\), (6) gives
\[
 |\langle e\rangle|\le b\sigma^2+
    2.16\sigma\langle|e|\rangle\le 8 b\sigma^2.
\]
The constant contribution in (13) therefore has absolute value
at most \(125\sigma^2+16\delta\). The \(C\) term is bounded by
\(1152\sqrt{L_*}\,\sigma^2\).

### Two complementary inverses

Set \(\nu=2b/H\in[2,2.1]\). On the even mean-zero subspace put
\[
 \rho=(\lambda-\mathcal D)^{-1}B_0,\qquad
 \rho_2=(\mathcal D-\nu)^{-1}\rho .
\]
In particular neither inverse sees the odd resonant degree \(l\)
or degree 1. We have
\[
 \|\rho\|_2\le \frac{P_*}{2l},\qquad
 \|\rho\|_\infty\le\frac{1.3P_*}{\sqrt l},\qquad
 \|\rho_2\|_\infty\le\frac{1.1P_*}{l^2}.                       \tag{14}
\]
For the \(L^2\) bound the nearest Legendre eigenvalue is at least
\(2l\) away. For the first sup bound, apply Cauchy–Schwarz in
the orthonormal basis \(\sqrt{2j+1}P_j(X)\), with the sum
\[
 \sum_{j\ne l}\frac{2j+1}{(\lambda-\mu_j)^2}
 \le\frac1{2l+1}\sum_{j\ne l}\frac1{(l-j)^2}
 \le\frac{\pi^2}{3(2l+1)} .
\]
Here the index in the upper bound can include every \(j\ge0\)
except \(l\), since \((j+l+1)^2-(2j+1)(2l+1)=(j-l)^2\).
Similarly \(\sum_{j\ge2,\ j\ {\rm even}}(2j+1)/(\mu_j-\nu)^2<1\)
by taking \(j=2\) separately and bounding the tail by
\(\sum_{j\ge4}3/j^3\). The partial fraction identity
\[
   \rho_2=\big(\rho+(\mathcal D-\nu)^{-1} B_0\big)/(\lambda-\nu)
\]
proves the final estimate.

The flux equations (2) in \(X\) take the exact form
\[
 \begin{aligned}
 H(\lambda-\mathcal D)f&=\alpha u+N-\lambda b\delta f-Hw f_X,\\
 H(\mathcal D-\nu)u&=-D+Hw u_X .
 \end{aligned}                                                  \tag{15}
\]
Indeed \((Q f_x)_x=H((df_X)_X+w f_X)\) and similarly for \(u\).
Notice that the small perturbation of the first resonance is
retained explicitly. We never invert the operator shifted to a
moving resonant degree.

Testing the second equation of (15) against \(\rho_2\) gives
\[
 |\langle\rho u\rangle|\le
 \frac{1.1P_*}{l^2}\big(7.1 b^2/H+197b\big)\sigma^2
 \le225 P_* b\sigma^2/l^2 .
\]
Here \(\langle D\rangle\le7.1 b^2\sigma^2\) by (6), and
\(\langle|w u_X|\rangle\le197b\sigma^2\) by (7)–(8).
By the same bounds,
\[
 \|f\|_2\le1.74 b\sigma,\quad
 \langle N\rangle\le6 b^2\sigma^2,\quad
 \langle R(f)\rangle\le3 b^2\sigma^2,\quad
 \langle d F f_X^2\rangle\le19 b\sigma^2 .
\]
For the last inequality use \(Q=Hdt^2\), the energy bound of
§1 and \(t\ge0.85\). Also
\[
 \langle\rho^2/F\rangle
 \le\|\rho\|_2^2+\|\rho\|_\infty^2\langle|1/F-1|\rangle
 \le (0.52P_*/l)^2 .
\]
Indeed \(\langle|1/F-1|\rangle\le1.6b\sigma/0.85\) by
Cauchy–Schwarz in \(x\) and (6). Consequently
\[
 |\langle\rho w f_X\rangle|
 \le 5.3\sigma\sqrt{\langle\rho^2/F\rangle\langle d F f_X^2\rangle}
 \le 12.1 P_*\sqrt b\,\sigma^2/l .
\]
Use \(e=f+R(f)\), test the first equation of (15) against
\(\rho\) and use (14). The result is
\[
 \begin{aligned}
 |\langle B_0 a\rangle|
 &\le \frac{118l}{H}\,3 b^2\sigma^2+
 \frac{P_*}{H^2}\left[
  \frac{225\alpha b}{l^2}\sigma^2+
  \frac{7.8b^2}{\sqrt l}\sigma^2+
  \frac{12.1H\sqrt b}l\sigma^2+
  \frac{1.74\lambda}{2l} b^2 \sigma\delta\right]\\
 &\le (1250/l)\sigma^2+
       P_*\big[115\sigma^2+l\sigma\delta\big].
 \end{aligned}                                                 \tag{16}
\]
This bound uses \(H/b>0.982,\ \alpha<1.334,\ b\ge3/l^2\).
No derivative of either test function is needed in the estimates
because (15) puts all deviations from the reference differential
operators in terms of first derivatives of the profile.

## 5. Closing the spectral gap

Suppose \(\sigma>0\). In the trial space of §3 let \(z\) be
the coefficient of \(Y_n\), let \(z_j\) denote the other
coefficients, and put
\[
  R_*=\sum_{j<n}(E-E_j)z_j^2,\qquad
  S_*=\sum_{j<n}\frac1{E-E_j}\le L_*/l.
\]
Indeed \(E_n-E_j=(n-j)(n+j+7)\) and the harmonic sum is
at most \(1+\log n\). We also need \(MS_*<1/2\). For this
use the positive energy gap \(G_*=E-E_n\ge0.98 l^2\sigma^2\)
from (4), (11). At \(k=n-j\) the denominator satisfies
\[
 G_*+k(2l+1-k)\ge (k+G_*/(2l))(2l-k).
\]
Use partial fractions and compare the two harmonic sums to integrals,
on \([0,l]\) for the decreasing summand and \([1,l]\) for the
increasing summand. Thus
\[
 S_*\le\frac1{2l}\left[
        \log(1+2/(0.98\sigma^2))+\log 2\right].
\]
The bracket times \(\sigma\) increases for \(0<\sigma\le0.136\),
since the bracket exceeds 2 and its derivative times \(\sigma\)
is at least \(-2\). At \(0.136\) the bracket is below 5.5.
This gives \(MS_*<1/2\).

Now \(\sum_{j<n}|z_j|\le\sqrt{S_*R_*}\).
Subtract \(E\) times the norm squared from the perturbed form.
The result is at most
\[
 (D_{nn}-G_*)z^2-(1-MS_*)R_*+2M|z|\sqrt{S_*R_*}
 \le z^2(D_{nn}-G_*+2M^2 S_*) .
\]
The bound before the last inequality is strictly negative for
\(z=0,\ R_*>0\). For the other case (4) and (13)–(16) give
\[
 \frac{D_{nn}+2M^2 S_*}{l^2\delta}
 \le
 \frac{16+0.136lP_*}{l^2}
 +\frac{
    125+1152\sqrt{L_*}+1250/l+
       115P_*+2(87)^2 L_*^2/l
       }{0.98 l^2}<1 .
\]
All terms on the right decrease with \(l\). One can use \(L_*<6.4\)
at \(l=200\). The variational test and (11) now contradict
\(\sigma>0\), since every nonzero trial vector has quotient below
\(E\). Therefore \(T=0\). The mean and remainder bounds of §1
force \(F=1,\ v=0,\ k=0\). The profile is the homogeneous seed.

The resonant seed is approached by non-affine profiles by
[local bifurcation](BIFURCATION.md), and all lower positive levels
occur by [fixed-level continuation](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant).
An equality \(M_{n-1}=K_n\) would, by the same compactness result,
supply an order-\((n-1)\) regular mode at \(K_n\), which is now
excluded. The strict lower bound \(M_{n-1}>K_{n-1}\) follows from
[the odd-order sign](AFFINE_SIGN.md). This proves the theorem.
In particular the maxima are strictly increasing from order 199
onwards. As in [the finite even certificates](ORDER_MAXIMA.md),
compactness and [the even Hessian](EVEN_ORDERS.md) yield a disk
near each of these even maxima with one critical point.

The proof does not give the exact odd maxima. It does not handle
the intervening even orders between the low-order certificates and
the cutoff here. The even projection used twice in this proof would
hit the Legendre resonance at odd orders.

## Replay

Run from the project folder with Python and SymPy, with assertions
enabled. The first two commands check the inherited phase bounds.
The last checks the new algebra and the uniform numerical constants.

~~~sh
python3 -B verify_diagram_strip.py
python3 -B verify_phase_lower.py
python3 -B verify_effective_even.py
~~~
