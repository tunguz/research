# Global confinement at an odd resonance

Use \(\Lambda=-1,\ c=1\) and the ordered interval \([-1,1]\).
This note bounds **all** profiles competing for the angular
maximum, including any on other connected components.
The new step is to leave one Legendre coefficient out of each
of the two spectral tests in [the even argument](EFFECTIVE_EVEN.md).
The difference of the two omitted linear terms can be evaluated
exactly by differentiating a known branch. Its sign fixes the side
of the resonant projection.

## 1. Result

Take odd \(n\ge197\) and write
\[
 l=n+3,\quad \lambda=l(l+1),\quad
 b=\frac{10}{3\lambda-8},\quad m=\frac{1-b}{3},\quad
 \alpha=2(1-m),\quad\beta=2(1-2m),\quad K_n=m^3\alpha^2\beta.
\]
For a regular profile with \(K\ge K_n\) admitting a mode with at
most \(n\) interior zeros, put
\[
 f=\log(G/m),\quad u=\log(G^2P/(m^3\alpha)),\quad
 k=\log(K/K_n),\quad e=G/m-1,\quad
 b\sigma^2=\langle e\rangle_x,\qquad \sigma\ge0 .
\]
Use normalized means \(dx/2\) or \(dX/2\), and the phase coordinates
\[
 \ell=\int_{-1}^1 Q^{-1/2}dx,\quad H=(\pi/\ell)^2,\quad
 \theta=\sqrt H\int_{-1}^x Q^{-1/2}dy,\quad X=-\cos\theta,\quad
 d=1-X^2,\quad t=dx/dX.
\]
Henceforth unmarked means and \(L^2\) norms refer to \(X\). Set
\[
 F=f/b,\quad U=u/b,\qquad
 \eta=\sqrt{2l+1}\,P_l,\quad Z=\langle\eta F\rangle,\quad
 s=\langle\sqrt3 X F\rangle,\quad
 C_l=\frac{13\lambda-8}{(\lambda-2)(3\lambda-8)}\langle\eta^3\rangle .
\]
Here \(P_l\) is the Legendre polynomial with \(P_l(1)=1\).
The profile logarithms use the **fixed** reference values at \(b\).

**Theorem.** Apart from the homogeneous resonance, we have
\[
 0<0.90\sigma^2<C_l Z,\qquad
 \sigma<10 l^{-5/2},\qquad
 0<Z,\qquad
 0\le\log(K/K_n)<270 l^{-9}.
\]
For \(l\ge1000\) replace \(0.90,270\) by \(0.99,220\), respectively.
In particular the global odd supremum \(M_n\) satisfies the strict
upper bounds on its logarithmic gain, by attainment as in
[the all-even theorem](FINITE_EVEN.md#1-what-follows-about-the-transition-diagram).
Compare the limit \(21125/108\) of the rescaled gain in
[the asymptotic theorem](HIGH_ORDERS.md).

For use with a local chart the following simultaneous estimates
also hold, with \(F_\theta=\sqrt d F_X\) and similarly for \(U\).
They include the homogeneous seed.
\[
 \begin{gathered}
 |\langle F\rangle|\le5\sigma^2,\quad
 (s^2+Z^2)^{1/2}\le\|F\|_2\le1.6\sigma,\quad
 \|F_\theta\|_2\le2l\sigma,\qquad \|F\|_\infty\le12l\sigma,\\
 \|U\|_2\le8\sigma,\quad
 \|U_\theta\|_2\le15\sigma,\quad \|U\|_\infty\le l\sigma,\quad
 \|\sqrt d U_\theta\|_\infty\le18\sigma .
 \end{gathered}                                                    \tag{1}
\]
These estimates give confinement. Uniqueness of an optimizer
additionally requires control of the surface in this neighborhood.

## 2. Initial estimates

Use \(A=1-x^2,\ v=u-3f,\ R(z)=\exp z-1-z,\ L=\log(3l)\),
and set \(h=H/b=1-\delta\). We use the following parts of
[the effective argument, §1](EFFECTIVE_EVEN.md#1-initial-bounds)
which do not require parity. They follow from the mean inequalities,
the smoothed test and the upper length bound there, applied with
\(l\ge200\) and at most \(n\) nodes. We recall them here.
\[
 \begin{gathered}
 0.982<h\le1+b^2\log(1+4/b)<1.0001,\qquad
 \sigma<0.155,\quad
 |\delta|\le\|Q/(bA)-1\|_\infty\le1.08\sigma,\\
 \langle 1/(1+e)\rangle_x\le1,\qquad
 \langle e^2/(1+e)\rangle_x\le2.5 b^2\sigma^2,\qquad
 \|f\|_{2,x}\le\sqrt{2.5}\, b\sigma,\\
 \langle 3R(f)+2R(v)+R(3f-2u+k)\rangle_x+k\le7.5b^2\sigma^2 .
 \end{gathered}                                                    \tag{2}
\]
If \(\sigma=0\) this forces the homogeneous resonance, so suppose
\(\sigma>0\). The equations are
\[
 (Q f_x)_x=-b\lambda f+\alpha u+N,\qquad
 (Q u_x)_x=-2bu+D,\qquad u_{xx}\le0,
\]
\[
 N=2mR(f)+\alpha R(v),\quad
 D=6mR(f)+\alpha R(v)+\beta R(3f-2u+k)+\beta k.
\]
We also use [the mean-square improvement](FINITE_EVEN.md#2-inputs-and-a-stronger-mean-square-estimate)
which only needs \(G^2P<0.05127\), valid by the \(N=12\) row of
[the phase estimates](MEDIUM_PHASE.md). Thus
\[
 \begin{aligned}
 \|e\|_{2,x}^2&\le2.625 b^2\sigma^2,\qquad
 \langle|e|\rangle_x\le1.6b\sigma,\quad \langle|u|\rangle_x\le8b\sigma,\\
 \langle N\rangle_x,\ \langle Q(1+e) f_x^2\rangle_x
   &\le5.04 b^2\sigma^2,\qquad
 \langle D\rangle_x\le6b^2\sigma^2,\quad
 \|Q u_x\|_\infty\le17b^2\sigma .
 \end{aligned}                                                     \tag{3}
\]
For the last inequality integrate the flux derivative, of zero
mean, from either endpoint and use its mean absolute value.

The change of variables of
[the phase construction](EFFECTIVE_EVEN.md#3-phase-coordinates-and-the-trial-functions)
gives \(Q=Hdt^2\) and
\[
 .83<t<1.2,\qquad |t-1|\le2.2\sigma .
\]
Indeed \(ht\) lies between \(1\pm1.08\sigma\). Put
\(a=((1-b)e-b\delta)/H,\ h_1=t_\theta/t,\ w=\sqrt d\,h_1\).
The cross term in the squared \(x\)-norm of \(Ha/b\)
is \(-2(1-b)\sigma^2\delta\), at most \(0.0002\sigma^2\).
Using \(t\ge.83/h\) for the change of measure gives
\[
 \|a\|_{2,x}\le1.99\sigma,\quad \|a\|_2\le2.17\sigma,\qquad
 \|F\|_2\le1.74\sigma.
\]
The estimate on \(t_\theta\) from
[the two-ended integral](FINITE_EVEN.md#5-controlling-the-final-diagonal)
applies with \(1.99\sqrt{1.2}/.83<2.63\), hence
\[
 \|h_1\|_\infty\le2.15\sigma,\quad
 \|h_1/\sqrt d\|_2\le2.63\sigma/\sqrt3 .
\]

## 3. The two spectral inequalities

### Upper bound before separating the resonance

In the notation of the effective proof the mode energy is \(E=10/(3H)\),
and the unperturbed values are \(E_j=(j+3)(j+4)-8/3\), with
\(E_n=10/(3b)\). Write \(e_j=\sqrt{2/\sin\theta}\,Y_j\)
as in [the finite spectral test](FINITE_EVEN.md#4-a-spectral-test-with-fourth-moments).
The exact Riccati contraction and the basis bound (12) and its
consequences in [the effective proof](EFFECTIVE_EVEN.md#uniform-bounds-on-the-reference-basis)
give
\[
 \|V\|_2\le(35/6)\|a\|_2,\quad
 |\langle e_i e_j V\rangle|\le M\sigma,\quad M=57\sqrt L
 \quad(0\le i,j\le n).
\]
From (2), \(E-E_n>-.004\), since \(l(l+1)b^2\log(1+4/b)<.004\).
Thus for \(j<n\) the gaps \(E-E_j\) are positive, and
\[
 S=\sum_{j<n}1/(E-E_j)\le.56 L/l,\qquad M\sigma S<.41 .
\]
Indeed \(E_n-E_{n-j}=j(2l+1-j)\), and partial fractions bound
the sum by \(1.001(1+\log l+\log 2)/(2l+1)\).
The factor 1.001 covers the possible loss of 0.004.
The [nodal trial-space comparison](ORDER_TWO.md#2-the-trial-space-and-its-integrated-matrix)
and weighted Cauchy–Schwarz therefore require
\[
 E-E_n\le \langle e_n^2 V\rangle+
          M^2 S\sigma^2/(1-M\sigma S).
\]
This follows by maximizing the cross term minus the lower-block
gap, as at the end of [the finite comparison](FINITE_EVEN.md#final-comparison).
Consequently
\[
 E_n\delta\le h\langle e_n^2 V\rangle+2.1 M^2 S\sigma^2,
 \qquad |\delta|\le 2M\sigma/l^2 .                              \tag{4}
\]
For the second estimate, when \(\delta\ge0\) use the preceding
inequality before rounding and \(h\le1\). When \(\delta<0\),
the [smoothed estimate](PHASE_LOWER.md) gives
\(-\delta\le1.73b\sqrt{\log(1+4/b)}\sigma\le 2M\sigma/l^2\)
as \(b\le10/(3l^2)\) and \(\log(1+4/b)\le2L\).

### Lower bound with the resonant term retained

Let \(H_*=4\sqrt A/\pi-1\) and \(h_l=\langle\eta H_*\rangle_x\).
Take \(\mathcal D_x=-\partial_x(A\partial_x)\) and set
\[
 \widetilde H=\lambda(\lambda-\mathcal D_x)^{-1}(H_*-h_l\eta)
\]
on the orthogonal complement of \(\eta\). Thus the inverse never
meets its pole. The estimates of
[§2 of the effective argument](EFFECTIVE_EVEN.md#2-the-length-shift-is-strictly-quadratic)
give
\[
 \|\widetilde H\|_\infty\le1.18,\quad
 \langle A\widetilde H_x^2/(1+e)\rangle_x\le2.1,\qquad
 \langle \widetilde H u\rangle_x\ge0 .
\]
For clarity, the first and last estimates use a modified harmonic
sum since \(l\) is now even. The absolute sum of Legendre
coefficient differences from \(H_*\) is at most
\((4.5L+2.25)/l+3/l^2<.18\). Indeed for even \(j\) through
degree \(2l\) the nonzero distances to \(l\) are \(2k\) with
multiplicity at most two, so the sum of their reciprocals is at
most \(1+\log(l/2)<L\). The omitted term costs at most \(3/l^2\).
This is less than \(2(4/\pi-1)\), so the primitive of
\(\widetilde H\) on \([0,1]\) is nonnegative by
[the integrated Legendre bound](FINITE_EVEN.md#3-relative-length-shift).
The sign follows by concavity of \(u\).
The derivative and weighted energy bounds there and in the
effective argument already allow all \(j\ne l\) in the sums,
giving \(\langle A\widetilde H_x^2\rangle_x\le 1+122/l<2\)
and \(1+122/l+(16L)^2\,1.6b\sigma<2.1\) with the weight.

Write \(Z_x=\langle\eta f\rangle_x/b\). Testing the first flux
against \(\widetilde H\) and using (3) gives
\[
 b\lambda \langle(H_*-h_l\eta)f\rangle_x
 \ge -\left(2\cdot5.04+
    1.08\sqrt{2.1\cdot5.04/(.83b)}\right)b^2\sigma^2.
\]
Indeed the derivative error pairs \(Q-bA\) with
\(\widetilde H_x f_x\). Use \(e=f+R(f)\),
\(\langle R(f)\rangle_x\le2.5b^2\sigma^2\), and the
[arcsine Jensen bound](ORDER_PHASE.md#1-the-upper-bound-by-averaging)
\(\delta\ge(1-b)(\sigma^2+\langle H_*e\rangle_x/b)\) to get
\[
 \delta\ge (1-b)\left[(1-6b-1.17\sqrt b)\sigma^2+h_l Z_x\right].
\]

To change the resonant coefficient to \(Z\), first replace
\(f\) by \(e\) in each projection. The combined error is at most
\(2.5b(1+1/.83)\sqrt{2l+1}\,\sigma^2\).
The two projections of \(e\) differ by at most
\(\|e(x(X))-e(X)\|_2/b\). In fact
\(\|\sqrt A e_x\|_{2,x}\le4.3\sqrt b\,\sigma\) by (3) and
\(1+e\le3.01\). Interpolating from \(X\) to \(x(X)\) by
\(x_\tau=(1-\tau)X+\tau x(X)\), the derivative \(dx_\tau/dX\)
is at least .83. We have
\[
 |x(X)-X|\le 2.2\sigma(1-|X|),\qquad
 1-|x_\tau|\ge.83(1-|X|).
\]
Integrating the derivative along this interpolation and changing
variable to \(x_\tau\) gives
\(\|e(x(X))-e(X)\|_2\le 2.2\cdot4.3\sqrt b\,\sigma^2/.83^{3/2}\).
It follows that \(|Z_x-Z|\le7.3l\sigma^2\).
The Legendre coefficient bound \(|h_l|\le3/(l^2\sqrt{2l+1})\)
then gives
\[
 \delta\ge(1-b)(d_l\sigma^2+h_l Z),\qquad
 d_l=1-6b-1.17\sqrt b-2.13\cdot7.3/l^{3/2}.                   \tag{5}
\]

### Upper bound with the resonant term retained

Put \(p=e_n^2\), and use the operators of (9)–(13) of
[the effective proof](EFFECTIVE_EVEN.md#4-removing-the-linear-mode-shift).
Thus
\[
 V=35(-a/6+h_1\cot\theta/2+h_1^2/4),\qquad
 B=35(-p/6+\mathcal T^*p/2),\quad
 C=35(p/4-\mathcal T^*p/2),
 \qquad \langle p V\rangle=\langle Ba+C h_1^2\rangle .
\]
Define \(B_m=\langle B\rangle,\ B_l=\langle B\eta\rangle,\quad
\widehat B=B-B_m-B_l\eta\). We have
\[
 |B_m|\le35/6,\qquad \|B\|_2\le P_*=27\sqrt L,\qquad
 \|\widehat B\|_\infty\le117l+35/6+P_*\sqrt{2l+1}\le125l .
\]
These follow from the linear contraction, positivity and the
sup bounds of \(\mathcal T,\mathcal T^*\), using \(p\ge0\),
\(\langle p\rangle=1,\ \|p\|_\infty\le5l\). The same bound
\(125l\) applies to \(B-B_m\). In particular
\[
 \begin{aligned}
 h\langle C h_1^2\rangle&\le1.0001(35/4)2.15^2\sigma^2
   <42\sigma^2,\\
 |B_m\langle e\rangle|/b&\le(35/6)(1+2.2\cdot1.6/.83)\sigma^2
   <31\sigma^2,\\
 |\langle (B-B_m)R(f)\rangle|/b&\le125l\cdot 2.5 b\sigma^2/.83
   <1300\sigma^2/l ,
 \end{aligned}
\]
where the second bound uses \(\langle te\rangle=b\sigma^2\).
Since \(ha=(1-b)e/b-\delta\), this gives
\[
 h\langle pV\rangle\le (1-b)B_l Z-B_m\delta+
 (31+42+1300/l)\sigma^2+|\langle\widehat B f\rangle|/b .
\]

We estimate the last term by the two complementary inverses
from [the effective proof](EFFECTIVE_EVEN.md#two-complementary-inverses).
Set \(\mathcal D_X=-\partial_X(d\partial_X),\ \nu=2b/H\le2.1\), and
\[
 \rho=(\lambda-\mathcal D_X)^{-1}\widehat B,\qquad
 \rho_2=(\mathcal D_X-\nu)^{-1}\rho .
\]
Use the even subspace orthogonal to **both** 1 and \(\eta\).
The bounds in (14) of that proof apply without change since
their majorants omit \(l\) and allow all remaining even \(j\ge2\).
They give
\[
 \|\rho\|_2\le P_*/(2l),\quad
 \|\rho\|_\infty\le1.3P_*/\sqrt l,\quad
 \|\rho_2\|_\infty\le1.1P_*/l^2 .
\]
The exact flux equations in these coordinates read
\[
 H(\lambda-\mathcal D_X)f=\alpha u+N-\lambda b\delta f-Hw f_X,\qquad
 H(\mathcal D_X-\nu)u=-D+Hw u_X.
\]
From (3) and \(Q u_x=Hdt u_X\), we have
\[
 \langle D\rangle/H+\langle |w u_X|\rangle
 \le\frac{6+17\cdot2.63/\sqrt3}{.83\cdot.982}\, b\sigma^2
 <40 b\sigma^2 .
\]
Thus \(|\langle\rho u\rangle|\le44 P_* b\sigma^2/l^2\) by
testing the second flux with \(\rho_2\).
Also \(\langle |1/(1+e)-1|\rangle\le1.6b\sigma/.83\)
by Cauchy–Schwarz and (2). Consequently
\[
 \begin{aligned}
 \langle\rho^2/(1+e)\rangle&\le
 \|\rho\|_2^2+\|\rho\|_\infty^2\,1.6 b\sigma/.83
 \le(.52P_*/l)^2,\\
 \langle d(1+e)f_X^2\rangle&\le5.04 b\sigma^2/(.83\cdot.982),\\
 |\langle\rho w f_X\rangle|&\le2.8P_*\sqrt b\,\sigma^2/l .
 \end{aligned}
\]
Testing the first flux with \(\rho\), using (4) and \(b\ge3/l^2\),
gives
\[
 \frac{|\langle\widehat B f\rangle|}{b}
 \le P_*\sigma^2\left[
 \frac{44\cdot1.334}{.982\cdot3}
 +\frac{1.3\cdot5.04}{.83\cdot.982\sqrt l}
 +\frac{1.74(l+1)M}{.982 l^2}
 +\frac{2.8}{\sqrt3}\right]
 \le25P_*\sigma^2 .
\]
Returning to (4), we conclude
\[
 (E_n+B_m)\delta\le(1-b)B_l Z+J_l\sigma^2,\qquad
 J_l=31+42+1300/l+25P_*+2.1M^2 S.                              \tag{6}
\]

## 4. Exact cancellation by the bifurcating family

The two spectral coefficients satisfy the identity
\[
 \boxed{B_l-(E_n+B_m)h_l=E_n C_l.}                             \tag{7}
\]
To see this, differentiate the local reflection-symmetric branch
at its homogeneous seed. Its existence for each such order follows
from [local bifurcation](BIFURCATION.md#3-existence-regularity-and-local-uniqueness).
Use amplitude \(z=\langle\eta f\rangle_x\) and denote the derivative
at zero by a dot. The [first variation](HIGH_ORDERS.md#first-variation-in-z)
is \(\dot f=\eta+C_l\). This is a fixed-degree identity from
the quadratic solvability equation (17) there. It holds for
each even \(l\ge4\) since \(\lambda-6\ne0\), independently of
any uniform lower bound on chart size. At the seed \(x=X\), and
the same formula holds at fixed \(X\) since \(f\) is constant.
In particular for the **scaled** amplitude \(\langle\eta F\rangle\)
in phase coordinates, the first derivative of \(\langle F\rangle\)
is exactly \(C_l\).

Integrating \((\sin^2\theta\,t_\theta)_\theta=\sin^2\theta\,ta\)
gives \(\langle\sqrt d\, t a\rangle=0\).
At the seed \(t=1,\ a=0\). Differentiation gives
\[
 \dot a=(1-b)(\eta+C_l)/b-\dot\delta,\qquad
 \dot\delta=(1-b)(C_l+h_l)/b.
\]
The regular mode, divided by its vanishing amplitude and
normalized at the seed, satisfies the phase equation
\(-Y_{\theta\theta}+(V_0+V)Y=EY\) with \(Y=Y_n\) at the seed.
This family is differentiable through zero. Indeed the divided
mode is obtained from the smooth local profiles by factoring
out the common zero of \(G'''\) at \(z=0\), with nonzero leading
coefficient proportional to \(\eta'''\). The phase variables are
smooth through both ends by factoring the simple zeros of \(Q\)
in the defining integral and using the square root of endpoint
distance as local variable. Both \(Y\) and its amplitude derivative
vanish to order at least \(7/2\) in endpoint distance in \(\theta\),
by the factor \(Q^{7/4}\). On differentiating and pairing against
\(Y_n\), integration by parts cancels the derivative of the mode.
We obtain
\[
 E_n\dot\delta=\langle p\dot V\rangle
 =\langle B\dot a\rangle=(1-b)(B_l+C_l B_m)/b-B_m\dot\delta .
\]
Eliminating \(\dot\delta\) proves (7).

Combining (5) and (6), using (7), now yields
\[
 \left[\left(1+\frac{B_m}{E_n}\right)d_l-
       \frac{J_l}{(1-b)E_n}\right]\sigma^2\le C_l Z .
\]
Since \(E_n\ge l^2\), the bracket is bounded from below by
\[
 d_l-\frac{35}{6l^2}-
 \frac{31+42+1300/l+25P_*+2.1M^2\cdot.56L/l}{(1-b)l^2}.
\]
This exceeds \(0.90\) at \(l=200\) and \(0.99\) at \(l=1000\).
Each subtracted error decreases thereafter, using the explicit
forms of \(M,P_*,d_l\). In particular \(Z>0\), since \(C_l>0\)
by the Legendre moment formula.

To quantify the bound, put \(a_i=4^{-i}\binom{2i}{i}\).
The same moment formula gives
\[
 \langle\eta^3\rangle
 =\frac{(2l+1)^{3/2}a_{l/2}^3}{(3l+1)a_{3l/2}} .
\]
The recurrence \(a_{i+1}/a_i=(2i+1)/(2i+2)\) gives
\(a_i^2(3.14i+.79)\le1\) for \(i\ge100\) and
\(a_i^2(3.145i)\ge1\) for \(i\ge300\), by exact comparison at
the starting indices and monotonicity thereafter.
The rational prefactor in \(C_l\) is at most \(4.34/l^2\).
Hence
\[
 0<C_l<4.55 l^{-5/2}\quad (l\ge200),\qquad
 C_l<4.53 l^{-5/2}\quad(l\ge1000).
\]
As \(Z\le1.74\sigma\), this proves \(\sigma<10l^{-5/2}\).

## 5. Strong norms in phase coordinates

We now have
\[
 \sigma<.000018,\qquad \sigma/b<.236,\qquad
 h,t,Q/(bA)>L_0=.99995 .
\]
The first two inequalities use \(b\ge3/l^2\). Hence (2) gives
\(\|F\|_2\le1.59\sigma\). From \(\langle te\rangle=b\sigma^2\)
and \(e=f+R(f)\) we have
\[
 |\langle F\rangle|\le (1+2.5b+2.2\cdot1.6)\sigma^2 <5\sigma^2.
\]
Also \(\|\sqrt d U_\theta\|_\infty\le17\sigma/L_0^2\) directly
from (3).

For the remaining estimates we first obtain pointwise control
in the volume coordinate. Put \(r=\operatorname{arctanh}|x|\).
Then \(\|r\|_{2,x}\le1\), using
\(2r\le.7-\log(1-|x|)\). The absolute \(x\)-mean of the
\(f\) flux derivative is at most
\[
 (3.34\cdot1.59+1.334\cdot8+5.04b\sigma)b\sigma .
\]
Since this derivative has zero mean, the same constant bounds
\(\|Q f_x\|_\infty\). Integrating from the center and using (3)
gives
\[
 |u-u(0)|\le18 b\sigma r,\qquad |f-f(0)|\le17\sigma r .
\]
Thus \(\|u\|_{2,x}\le44b\sigma\),
\(|u|\le30b\sigma(1+r)\) and \(|f|\le18\sigma(1+r)\).
Here the center values are bounded using the mean absolute
values and \(\langle r\rangle_x\le1\).

Put \(j=3f-2u+k\). We have \(|v|,|j|\le55\sigma(1+r)\).
Using \(0\le k\le7.5b^2\sigma^2\) and
\(R(z)\le z^2\exp|z|\) in the two flux remainders gives
\[
 0\le N,D\le10^4\sigma^2(1+r)^2 e^{55\sigma(1+r)} .
\]
The \(x\)-mean of \((1+r)^4 e^{.002(1+r)}\) is less than 64,
by replacing \(1+r\) by \(1.35+y/2,\ y=-\log(1-|x|)\),
and integrating with density \(\exp(-y)\).
Thus both remainders have \(L^2_x\) norm at most \(80000\sigma^2\).
Interpolation with (3) gives
\[
 \|N\|_{4/3,x},\ \|D\|_{4/3,x}\le700 b\sigma^{3/2}.
\]

For \((Q\phi_x)_x=g\) with vanishing flux at both ends,
integration from the nearer endpoint and Hölder give
\[
 |\phi_x|\le
 \frac{2^{3/4}\|g\|_{4/3,x}}{L_0 b(1-|x|)^{3/4}},\qquad
 \|\phi\|_\infty\le\|\phi\|_{1,x}+14\|g\|_{4/3,x}/b .
\]
For the latter bound integrate the first over the entire interval.
It follows that
\[
 \begin{aligned}
 \|u\|_\infty&\le [8b+14(88b+700\sqrt\sigma)]\sigma<50\sigma,\\
 \|f\|_\infty&\le
 [1.59b+14(3.34\cdot1.59+1.334\cdot44+700\sqrt\sigma)]\sigma
 <1000\sigma .
 \end{aligned}
\]
In particular \(|v|<.055\), so \(R(v)\ge.945 v^2/2\).
Using (2) yields \(\|v\|_{2,x}\le2.84b\sigma\) and
\(\|u\|_{2,x}\le7.7b\sigma\).

The Hardy averaging inequality on each half gives
\[
 \|\phi_x\|_{2,x}\le2\|g\|_{2,x}/(L_0 b) .
\]
Indeed \(Q\ge L_0 b(1-|x|)\) and the integral from the nearer
endpoint divided by its distance is a Hardy average. Applying
this to \(f\) with \(R(f)\le.019|f|,\ R(v)\le.056|v|\)
gives \(\|f_x\|_{2,x}\le34\sigma\). The elementary bound
\[
 \|\phi\|_\infty^2\le\|\phi\|_{2,x}^2+
                     4\|\phi\|_{2,x}\|\phi_x\|_{2,x}
\]
follows by integrating the derivative of \(\phi^2\).
Hence \(\|f\|_\infty\le15\sqrt b\,\sigma\le.14\sigma\),
which also gives \(\|F\|_\infty\le12l\sigma\).

We now have \(|v|\le51\sigma,\ |j|\le101\sigma\) and
\(\|j\|_{2,x}\le21b\sigma\). Thus \(R(z)\le1.01z^2\) on
the needed range gives
\[
 \|D\|_{2,x}\le
 [1.01(2\cdot.14\cdot1.59+
 1.334\cdot51\cdot2.84+.668\cdot101\cdot21)+.668\cdot7.5 b]b\sigma^2
 \le1950 b\sigma^2.
\]
By Hardy and \(\sigma/b<.236\) this implies
\(\|u_x\|_{2,x}\le1000 b\sigma\), so
\(\|u\|_\infty\le l b\sigma\). Also \(\|U\|_2\le8\sigma\)
by change of measure. Finally, testing the \(u\) flux against
\(u\), and using the earlier bound \(\|u\|_\infty\le50\sigma\),
gives
\[
 H\langle t u_\theta^2\rangle=\langle Q u_x^2\rangle_x
 \le (2\cdot7.7^2+6\cdot50\sigma/b)b^3\sigma^2 .
\]
Similarly \(H\langle t(1+e)f_\theta^2\rangle\le5.04 b^2\sigma^2\)
by (3), where \(1+e\ge1-.14\sigma\).
These prove the remaining derivative bounds in (1).

## 6. Logarithmic gain

Let \(U_l=\langle\eta U\rangle\). Projecting the \(u\) flux in
\(X\), using (1), (3) and \(\|h_1\|_\infty\le2.15\sigma\), gives
\[
 |U_l|\le\frac{6\sqrt{2l+1}/L_0^2+2.15\cdot15}{\lambda-3}\sigma^2
 \le.005\sigma^2 .
\]
Also \(\sigma^2/Z<C_l/.90<.001\). By the final sup bounds,
\(|u|\le l b\sigma,\ |f|\le.14\sigma\), all the arguments in
(2) have modulus below .001. Hence \(R(z)\ge.999 z^2/2\).
Project the three squares onto \(\eta\) using \(t\ge L_0\)
in the change of measure. The constant \(k\) has zero projection.
This yields
\[
 \begin{aligned}
 k/b^2
 &\le7.5\sigma^2-.999 L_0(15Z^2-12Z U_l+3 U_l^2)\\
 &\le7.5\sigma^2-14.95 Z^2 .
 \end{aligned}
\]
Substituting \(\sigma^2<C_l Z/.90\) and maximizing the resulting
quadratic in \(Z\) proves
\[
 l^9 k\le\frac{100}{9}\frac{(7.5\cdot4.55/.90)^2}{4\cdot14.95}<270 .
\]
At \(l\ge1000\), the corresponding constants \(4.53,.99\)
give \(l^9 k<220\). This completes the proof.

## Arithmetic replay

Use Python 3.9 or later with SymPy for the inherited checks. The
last command uses only standard-library rational arithmetic for
the new numerical comparisons. It also independently tests (7)
by exact polynomial integrations for even \(l=4,6,\ldots,20\) and
\(l=200\). In this calculation one takes
\(g=P_l-h_l/\sqrt{2l+1}\) and solves
\(d r_X-3Xr=g\) for an odd polynomial \(r\). Then
\(\mathcal T g=-Xr\), so all terms in (7) divided by
\(\sqrt{2l+1}\) can be computed directly from Legendre coefficients.
The uniform identity is proved in §4.

Bounds of the form \(\log(3l)^a/l^c\) with \(c>0\)
used here decrease for \(l\ge200\), since \(a/c<\log(600)\).
For \(\log(1+4/b)\) use \(2\log(3l)\) as an upper bound.
The earlier commands check the inherited estimates. The proof
of the analytic inequalities and the exact cancellation (7) is
mathematical and remains outside Lean.

~~~sh
python3 -B verify_diagram_strip.py
python3 -B verify_phase_lower.py
python3 -B verify_medium_phase.py
python3 -B verify_effective_even.py
python3 -B verify_odd_rigidity.py
~~~
