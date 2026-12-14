# Global confinement at order seven

Take the normalized negative-\(\Lambda\) profiles with ordered axes.
Use the variables of [the finite proof](ODD_EXTEND.md) and
[the order-nine refinements](NINE_BOUND.md), here with
\[
 n=7,\quad l=10,\quad \lambda=110,\quad b=5/161,\quad r=10^{-9},
 \quad m=(1-b)/3,\quad\alpha=2(1-m),\quad\beta=2(1-2m).
\]
For **all** regular profiles admitting an order-seven mode, including
the affine resonances, we prove
\[
 \boxed{\quad K\ge K_7\exp(-b^2r)\quad\Longrightarrow\quad
         \sigma<.0182,\qquad \sqrt{s^2+Z^2}<.0164 .\quad}            \tag{1}
\]
Here \(K_7=m^3\alpha^2\beta\). We derive this by a length
comparison and a trial space of dimension eight, followed by
a signed estimate using concavity and a bound for a quadratic
integral operator. The [spectral arithmetic](seven_bound.py)
and [kernel checks](seven_kernel.py) use exact rational operations
with outward rounding. The proof remains outside Lean.

## 1. Phase and mean inputs

Use normalized measures \(dx/2\) in the original volume coordinate
and \(dX/2\) in the phase coordinate, indicated by subscript \(x\)
and no subscript respectively. Put
\[
 \begin{gathered}
 H=\left(\pi\bigg/\int_{-1}^1 Q^{-1/2}dx\right)^2,\quad h=H/b=1-\delta,
 \qquad \theta=\sqrt H\int_{-1}^x Q^{-1/2}dy,\quad X=-\cos\theta,\\
 A=1-x^2,\quad d=1-X^2,\quad t=dx/dX,\quad
 g=t_\theta/t,\quad a=((1-b)e/b-\delta)/h,\\
 e=G/m-1,\quad f=\log(1+e),\quad
 u=\log(G^2P/(m^3\alpha)),\quad k=\log(K/K_7),\quad
 v=u-3f,\quad j=3f-2u+k,\\
 T=\langle e\rangle_x=b(\sigma^2-r),\quad
 F=f/b,\quad U=u/b,\quad\eta=\sqrt{21}P_{10}(X),\quad
 s=\langle\sqrt3 X F\rangle,\quad Z=\langle\eta F\rangle .
 \end{gathered}
\]

The [medium phase calculation](MEDIUM_PHASE.md) works with the
following additional row. The first angular entry is the absolute
cutoff, distinguished from the logarithmic \(k\) above.

| \(n\) | cutoff | \(\rho\) | \(g_{\max}\) | \(g_0\) | \(g_-\) | \(g_c\) | \(r_{\max}\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | .0437393 | .99881 | .34484 | .34366 | .321 | .3508 | .0533 |

| phase coefficient | \(\Omega\) | high shift | weight scale | last weight | intercept | \(H/b\) exceeds |
|---:|---:|---:|---:|---:|---:|---:|
| .58 | 1.86 | .21 | 1.22 | 30 | 6.04 | .747 |

The verifier recomputes the [band test](verify_medium_phase.py)
including 163 low-frequency intervals and 780 reciprocal boxes.
Since \(K_7(1-b^2r)>.0437393\), we have
\[
              h>h_0=.747,\qquad G^2P<.0533,\qquad e^u<1.169 .
\]
Let \(R_u(y)=\exp y-1-y,\ S=3R_u(f)+2R_u(v)+R_u(j)\) and
\(c_b=(4b+5)/((2+b)(1+2b))\). Use \(2.375<c_b<\omega=2.38\).
The integrated identities and shifted estimates in
[the order-eleven proof](ELEVEN_BOUND.md#1-mean-and-length-bounds-at-this-degree)
then give
\[
 \begin{aligned}
 T/b&\ge-r/(3c_b),\quad .859r<\sigma^2<1/(1-b)+r<1.02^2,\quad
 |T|\le b\sigma^2,\\
 |k|,\ \langle S\rangle_x&\le3\omega b^2\sigma^2=7.14b^2\sigma^2,\quad
 \|f\|_{2,x}^2\le\langle e^2/(1+e)\rangle_x
              \le bc_bT+b^2r\le c_b b^2\sigma^2,\\
 \langle|e|\rangle_x,\ \langle|1/(1+e)-1|\rangle_x&\le1.6 b\sigma,\quad
 (\|v\|_{2,x},\|j\|_{2,x},\|u\|_{2,x})\le(4,8.8,7.3)b\sigma .
 \end{aligned}                                                      \tag{2}
\]
Here \(\langle1/(1+e)\rangle_x<1.001\) and
\(\omega/(1-b)<1.6^2\). The coefficient in the lower bound
on \(\sigma^2\) uses the actual \(c_b\) at this degree.

For the mean-square test of that proof take \(Y=1+e,\ a_0=1.169\),
\(c=1.10\). There \(S_0\) has mean at most
\(3bc_bT+6b^2r\le3\omega b^2\sigma^2\) and satisfies
\(Y S_0\ge 3e^2+(Y^2-a_0)_+^2/a_0^2\).
Again \(3e^2\le c S_0\). Indeed for \(Y\le c\) this is immediate.
On each of \([c,1.125]\) and \([1.125,a_0]\), with endpoints
\(p,q\), use monotonicity of \((Y^2-a_0)/(Y-1)\) and
\(c(p^2-a_0)^2>3a_0^2(q-c)(p-1)^2\). Above \(a_0\) the ratio is
at least \(Y\) and \(4c^2>3a_0^2\) gives the needed discriminant
inequality. Consequently \(\langle e^2\rangle_x\le e_2 b^2\sigma^2\)
with \(e_2=2.62>c\omega\).

Use the same two flux equations
\((Qf_x)_x=-b\lambda f+\alpha u+N_f,\ (Qu_x)_x=-2bu+D_u\)
as in order nine. From (2), \(N_0=4.84>(2+b)\omega\), and
\(2\beta<6-4m/\alpha\), the same tests give
\[
 \begin{aligned}
 \langle N_f\rangle_x,\ \langle Q(1+e)f_x^2\rangle_x
       &\le N_0 b^2\sigma^2,\qquad \langle|D_u|\rangle_x\le6 b^2\sigma^2,\\
 \langle|u|\rangle_x&\le(\sqrt{12.5}+10 b\sigma)b\sigma<3.9b\sigma,\qquad
 \|Qu_x\|_\infty\le(7.8+6\sigma)b^2\sigma .
 \end{aligned}                                                      \tag{3}
\]
The second line uses \(u=f-v/3-2j/3+2k/3\) as in
[the improved absolute mean](NINE_BOUND.md#1-a-new-length-row-and-the-mean-estimates).

## 2. Lower length shift and the centered Green estimate

Use the [twice-integrated estimate](NINE_BOUND.md#2-a-length-estimate-without-a-positive-lower-bound-on-qba)
at degree 10. For \(\widetilde H\) there the sums with the resonant
degree omitted give \(E_h<2(4/\pi-1),\ E_1<.83,\ E_2<3.36\).
Here \(E_h\) is the absolute coefficient error,
\(E_1=\|\sqrt A\,\widetilde H_x\|_{2,x}\) and
\(E_2=\|\mathcal D_x\widetilde H\|_{2,x}\).
Whenever \(|Q/(bA)-1|\le q\sigma\), (2)–(3) therefore give
\[
 \begin{aligned}
 d_p&=1-\omega b-\frac{(1+E_h)N_0+
                 \sqrt\omega(q E_2+2\sqrt{e_2/3}E_1)}{\lambda},\\
 \delta&\ge(1-b)(d_p\sigma^2-r+H_l Z_x),\\
 H_l&=\langle(4\sqrt A/\pi-1)\eta\rangle_x,\qquad Z_x=\langle\eta f\rangle_x/b,
 \end{aligned}                                                      \tag{4}
\]
where \(\eta\) is evaluated at \(x\). For \(\sigma\le z\), the
elementary Green bound \(q=(1-b)(z+\sqrt{10(1/12+1.6 b z/4)})\)
still holds. At \(z=1.02\) it gives \(d_p>.75\). With
\(|Z_x|\le\sqrt\omega\,\sigma\) the resulting lower bound on \(\delta\)
exceeds \(1-.747\) at \(\sigma=.60\) and increases thereafter.
Thus \(\sigma<.60\). For \(\sigma<.0004\) the same elementary
bound with \(z=.0004\) gives \(t\ge(1-qz)/(1+qz)\), so
\(\sqrt{s^2+Z^2}<.00067\).

For the rest take \(\sigma\ge.0004\) so \(T\ge0\). Use 60 closed
slabs \(y\le\sigma\le z\) of width .01. At fixed \(x\) the
Dirichlet kernel
\[
  K_x(\xi)=
   \begin{cases}(1+\xi)/(1+x)&\xi\le x,\\
                 (1-\xi)/(1-x)&\xi\ge x\end{cases}
\]
is uniformly distributed on \([0,1]\) under \(d\xi/2\).
Writing \(L_x=K_x-1/2\), the Green formula gives
\[
 \frac Q{bA}-1=-(1-b)\left(\sigma^2-r+2\langle L_x e\rangle_x/b\right).
\]
The mean here uses the integration variable \(\xi\).
We sharpen this by centering \(e/(1+e)\) in the weighted measure.
In fact with \(e_0=e-T(1+e)/(1+T)\),
\[
 \begin{aligned}
 \langle L_x e\rangle_x&=(1+T)\langle L_x e_0\rangle_x,\\
 \langle e_0^2/(1+e)\rangle_x
     &=\langle e^2/(1+e)\rangle_x-T^2/(1+T)
       \le b^2\sigma^2 V_0,\qquad
 V_0=c_b-\frac{(y^2-r)_+^2}{z^2(1+b z^2)},\\
 \langle L_x^2(1+e)\rangle_x
     &\le(1+bz^2)/12+\sqrt{e_2/180}\, b z.
 \end{aligned}
\]
For the last inequality \(L_x^2\) has mean \(1/12\) and variance
\(1/180\). By weighted Cauchy–Schwarz the slab therefore admits
\[
 \begin{aligned}
 x_*&=2(1+bz^2)\sqrt{V_0((1+bz^2)/12+\sqrt{e_2/180}\,bz)},\\
 q&=(1-b)(z+x_*),\qquad
 1-q\sigma\le Q/(bA)\le 1+(1-b)x_*\sigma\le1+x_*\sigma .
 \end{aligned}                                                       \tag{5}
\]
Use this \(q\) in (4). The verifier checks \(L=1-qz>0\).

## 3. The full fourth-moment test

Use [the finite spectral comparison](ODD_EXTEND.md#2-finite-comparison-with-one-projection-retained)
with (4), (5) and the constants (2)–(3).
In particular put \(d_c=(1-b)(|H_l|\sqrt\omega+4\cdot10^{-6})\),
\(d_-=(1-b)d_p y-d_c\). Then \(\delta/\sigma\ge d_-\) and
\[
 h_-=\max(.747,L)\le h\le
 h_+=\begin{cases}1-d_-y&d_-\ge0,\\1+d_c z&d_-<0.\end{cases}
\]
Discard if \(h_+<h_-\). For \(E_n=\lambda-8/3\), use
\(G=E_n(1-h_+)/h_+\) as lower bound on \(E-E_n\), since \(E=E_n/h\).
As before \(G>-2l\). In the phase comparison take
\(t_-=L/h_+,\ t_+=(1+x_* z)/h_-\).
The trial products through index 7 have \(k_2<1.364\) in \(L^2\)
by [the Jacobi computation](verify_basis_norms.py).

For the trial potential \(V\), keep the actual \(h\) in
\[
     \|V\|_2\le(35/6)\sqrt{a_2/(Lh)}\,\sigma,
 \qquad M=(35/6) k_2\sqrt{a_2/(Lh_-)} .
\]
The quantity \(a_2\) in the finite proof uses \(e_2=2.62\).
When \(G>0\) use the full
[fourth-moment test](FINITE_EVEN.md#4-a-spectral-test-with-fourth-moments)
with \(g_i=G+E_n-E_i\) and exclude if
\[
       (Mz/k_2)^4(h_-/h_+)^2
       \sum_{i\le j\le k\le p\le n}\frac{c_{ijkp}}{g_i g_j g_k g_p}<1 .
                                                                    \tag{6}
\]
Here \(c_{ijkp}\) bounds the squared fourth moment with all
permutation multiplicities as in [the exact sums](verify_quartic.py).
To justify the extra factor, in the estimate with the actual four
gaps each inverse gap takes one factor \(h^{-1/2}\) from the
potential bound. The resulting factor is
\(\sqrt h/(E_n-E_i h)\), increasing up to \(h=h_+<1\).
Thus substitution of \(h_+\) in all four factors is valid, giving
(6) in terms of \(M\).

On the remaining slabs use the ordinary lower gap sum, the same
four improvements to \(h_-\), and the weighted Gram bound on the
last column from [order nine](NINE_BOUND.md#the-weighted-gram-matrix).
In particular the upper loss after multiplying by \(h\) is bounded
by \(h_+(M/k_2)^2P\sigma^2/(1-MzS_g)\) in that notation.
Use also the [displacement bound](NINE_BOUND.md#displacement-of-the-resonant-projection)
with \(\sqrt\omega\) in place of \(\sqrt{2.5}\), thus
\[
  \|t-1\|_2\le t_d\sigma,\quad
  t_d=Wt_-/\sqrt6,\quad
  Z_c=\sqrt\omega(t_x+t_d\sqrt\lambda/t_-)/t_-,\quad
  |Z_x-Z|\le Z_c\sigma^2 .
\]
Here \(W=A_0\sqrt{t_+}/t_-\), \(A_0=\sqrt{a_2}/h_-\), and
\(t_x\) is the sup error coefficient for \(t-1\) from the finite proof.

## 4. The sign of the inverse kernel

Write \(p_*=e_n^2\) for the normalized reference density, and use
[the diagonal formula](ODD_EXTEND.md#the-diagonal)
\[
 \begin{aligned}
 B&=35(-p_*/6+\mathcal T^*p_*/2),\quad
 C=35p_*/12-B,\qquad \langle p_*V\rangle=\langle Ba+Cg^2\rangle,\\
 B_m&=\langle B\rangle,\qquad B_l=\langle B\eta\rangle,\qquad
 \rho=(\lambda-\mathcal D)^{-1}(B-B_m-B_l\eta),
 \qquad\mathcal D=-\partial_X(d\partial_X).
 \end{aligned}
\]
Here the inverse suppresses degree 10. Instead of testing the
second flux against another inverse, use the signed primitive
\[
              R(X)=\int_0^X\rho(Y)\,dY,\qquad
          R(X)<0\ (0<X<1),\qquad \|R\|_2<.009 .                   \tag{7}
\]
It is odd and vanishes at both endpoints. Since \(u_{xx}\le0\),
integration by parts gives
\[
 \begin{aligned}
 \langle\rho u\rangle
  &=-\langle R\,t\, u_x(x(X))\rangle
   \le -u_x(x(0))\langle R(t-1)\rangle\\
  &\le\frac{.009\,t_d\,J_0}{h_- t_-^2}\, b\sigma^2,\qquad
                                          J_0=7.8+6z.
 \end{aligned}                                                      \tag{8}
\]
Indeed on the right \(R<0\) and \(u_x(x(X))\le u_x(x(0))\),
while both inequalities reverse on the left. For the second line
use (3) with \(Q(x(0))=bh\,t(0)^2\). Only an upper bound is needed.

Here is the verification of (7). Use
[the diagonal expansion](verify_basis_moments.py)
\[
      B=B_{\rm poly}(X)+s_B\sqrt{1-X^2},\qquad s_B>0,
\]
where \(B_{\rm poly}\) has degree at most 20. Let \(c_i\) be
the coefficients of \(\rho\) in the ordinary Legendre basis,
so they vanish at \(0,10\) and at odd indices. Truncate at even
degree \(N=64\). After division by the spectral gaps the sum
of the absolute omitted coefficients is at most
\[
                 \epsilon=s_B(\pi/4)\,2/(3N^3)<.00027
\]
by the same \(3/i^2\) coefficient and \(3i^2/4\) gap bounds used
in the finite proof. Thus the error in the primitive at \(X\ge0\)
is bounded by \(\epsilon\min(X,1-X)\) since both primitives vanish at 1.
The finite primitive \(R_N\) satisfies
\[
       \frac{-R_N(X)}{X(1-X^2)}
       =\sum_{2\le i\le N}\frac{c_i P_i'(X)}{X i(i+1)} > .005 .
\]
Indeed the right side is a polynomial in \(X^2\).
Its Bernstein coefficients exceed .005 on each of 64 equal
subintervals of \([0,1]\), checked at both endpoints of the
[Machin enclosure](verify_basis_moments.py) of \(\pi/4\).
This suffices by affine dependence. Since
\(X(1-X^2)\ge\frac12\min(X,1-X)\), the sign follows.
For the norm, expand \(R_N\) using primitives
\((P_{i+1}-P_{i-1})/(2i+1)\), sum squared coefficients divided
by the respective \(2j+1\), take a square root and add \(\epsilon\).
The norm is convex in the enclosed parameter, so both endpoint
checks again suffice. These are the **primitive** checks in
[the kernel verifier](seven_kernel.py).

## 5. A quadratic bound for the phase derivative

We need the following three estimates, also checked in the same file.
\[
         -2<B_m<-1,\qquad \|B-B_m\|_\infty<25,\qquad
            \langle C g^2\rangle\le1.67 W^2\sigma^2 .               \tag{9}
\]
For the third bound write \(Y=t_\theta\) and \(f_a=ta\).
Then \(Y_\theta+2Y\cot\theta=f_a\),
\(\langle\sqrt d f_a\rangle=0\). As
\(\partial_X(dY)=\sqrt d f_a\), we have
\[
 Y(X)=\langle K_X f_a\rangle,\quad
 K_X(Z)=\frac{2\sqrt{1-Z^2}}{1-X^2}
                 \left(\mathbf1_{Z\le X}-P(X)\right),\qquad
 P(X)=\frac{(1+X)^2(2-X)}4 .
\]
Here \(P\) is the cumulative distribution with density
\(3(1-X^2)/4\). Consequently for \(X\le Y'\),
\[
 \begin{aligned}
 K(X,Y')=\langle K_X K_{Y'}\rangle
   &=\frac{8P(X)(1-P(Y'))}{3(1-X^2)(1-(Y')^2)}
     =\frac{A(X)A(-Y')}{6},\\
 A(X)&=\frac{(1+X)(2-X)}{1-X}.
 \end{aligned}
\]
This local \(A\) is used only for the covariance formula.
It is increasing. On the diagonal \(K(X,X)=(4-X^2)/6\le2/3\),
so \(0\le K\le2/3\) everywhere by Cauchy–Schwarz.

Put \(C_+=\max(C,0)\). The operator from \(f_a\) to
\(\sqrt{C_+}\,Y\) has squared norm bounded by
\[
      \left(\iint C_+(X)C_+(Y')K(X,Y')^2\,dX\,dY'/4\right)^{1/2}
                         <1.67.                                    \tag{10}
\]
This is the Hilbert–Schmidt bound for its product with its adjoint.
Since \(\|f_a\|_2\le\sqrt{t_+} A_0\sigma\) and \(g=Y/t\),
(10) yields (9).

For reproducibility, the **kernel_bounds** check uses 256 equally
spaced cells on \([0,1]\), reflected to give 512 in all.
The polynomial parts of \(B\) and \(C\) are converted to degree-20
Bernstein coefficients on each cell. For \(\sqrt{1-X^2}\) use its
chord as a lower bound and the tangent at the left endpoint
as an upper bound. The chord uses lower bounds on the two heights.
For the tangent at \(a\) with height \(y\) use
\(y-a(X-a)/y\), increasing in \(y\) for \(a\le X\) on this half.
An upper height and upward rounding of the right endpoint of
the tangent therefore suffice. Elevate both affine functions to
degree 20 by taking their values at relative positions \(j/20\).
The radical coefficients in \(B,C\) are \(s_B,-s_B\) respectively.
This gives both bounds on \(B-B_m\) using its enclosed mean, and
an upper bound \(c_i\) on \(C_+\) on each reflected cell.
All heights and shortened positive upper bounds use rational
grid \(10^{-7}\), with integer square roots for the heights.

With \(N=512\) and cells indexed from 0 on \([-1,1]\), let \(a_i\)
bound \(A^2\) from above at the right endpoint of cell \(i<N-1\).
The unused \(a_{N-1}\) can be zero. By monotonicity and reflection
the square of the quantity in (10) is bounded above by
\[
 \frac{16\sum_i c_i^2+
            2\sum_{i<j} c_i c_j a_i a_{N-1-j}}{36N^2}.
\]
Here the diagonal cells use \(K^2\le4/9\). The implementation
computes the second sum by cumulative additions and obtains an
upper bound \(1.663846809355\) for the square root.

## 6. Final diagonal and two-coordinate estimate

Use the [finite diagonal calculation](ODD_EXTEND.md#the-diagonal)
with the following substitutions. The mean term is signed since
\(B_m<0\). From
\(\langle te\rangle=b(\sigma^2-r)\) and
\(\|e\|_2\le b\sigma\sqrt{e_2/t_-}\), we have
\[
 (1-b) B_m\langle e\rangle/b
 \le b_m\max\left(0,t_d\sqrt{e_2/t_-}-1+r/.0004^2\right)\sigma^2
     =J_m\sigma^2 ,
\]
where \(b_m\) is the upper bound on \(|B_m|\) from the Legendre
moments, as in order nine. The \(R_u(f)\) error costs
\(25\omega b\sigma^2/t_-\). For the first flux test use (8) in
the term containing \(u\), whose coefficient is positive.
The full coefficient in place of \(B_*\) is therefore
\[
 \frac{25\omega b}{t_-}
 +\frac{.009\alpha\,t_d J_0}{h_-^2 t_-^2 b}
 +\frac{r_1 N_0}{t_-h_-}
 +\frac{r_0\lambda\sqrt\omega\, d_\delta}{\sqrt{t_-}h_-}
 +\frac{f_g}{b} .
\]
Here \(r_1,r_0\) are the same sup and \(L^2\) bounds on \(\rho\)
from the degree-512 inverse sums, and \(d_\delta,f_g\) are exactly
those of the finite proof with our inputs. The remaining terms
in \(J_*\) are
\[
              J_m+1.67 h_+ W^2+
                        \frac{h_+(M/k_2)^2 P}{1-M z S_g}.
\]
In particular the bound for the last diagonal is one-sided.
The [linear cancellation](ODD_RIGIDITY.md#4-exact-cancellation-by-the-bifurcating-family)
at \(l=10\) gives the same conclusion
\[
 \mathcal A\sigma^2\le C_{10} Z+(1+b_m/E_n)r,\qquad
 \mathcal A=(1-b_m/E_n)(d_p-|H_l|Z_c)-\frac{J_*}{(1-b)E_n}.
\]
For the second flux projection onto degree 10 we still use
\(D_*=(6+J_0 W/\sqrt3)/(t_-h_-)\) by (3).

After diagonal exclusion via \(|Z|\le\sqrt{\omega/t_-}\,\sigma\)
we have \(z\le.05,\ t_->.94\).
Use the [slab entropy test](ELEVEN_BOUND.md#3-projection-estimate-on-each-slab)
with \(q_*=10 b z\sqrt{24}<.08\) since \(8.8/\sqrt{t_-}<10\).
In its notation use
\[
      u_*=\frac{D_*\sqrt{21}}{110-3},\qquad
      A_*=\frac{3\omega}{t_- c_*}+12\sqrt{\omega/t_-}\,z u_* .
\]
The divisor \(\mathcal A-a_*\) is positive where needed.
The proof excludes 1 slab by shift, 36 by the fourth-moment test,
18 by diagonal comparison and 3 by entropy. On the two remaining
slabs the upper bounds on \(\sigma\) and \(\sqrt{s^2+Z^2}\)
are respectively .018068974802 and .016206216302, proving (1).

## Replay

The following single command recomputes the additional length
row, the signed and quadratic kernel estimates and all slab tests.
See the [recorded output](seven_bound_replay.txt).

~~~sh
python3 -B seven_bound.py
~~~
