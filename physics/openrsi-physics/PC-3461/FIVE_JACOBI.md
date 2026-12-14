# A resonant Jacobi comparison at order five

Work on the ordered interval with the normalization of
[the phase estimates](ODD_EXTEND.md#1-bounds-on-all-competitors).
For **every** regular order-five profile including affine resonances,
\[
 K\ge K_5\exp(-10^{-9}b^2)
 \quad\Longrightarrow\quad
 \sigma<.039,\qquad \rho=\sqrt{s^2+Z^2}<.0362 .
\]
The wider result in §4 allows \(K\ge K_5\exp(-10^{-5}b^2)\)
and gives \(\sigma<.039,\ \rho<.037\) with the corresponding shift.
No continuation assumption enters. These are the two inputs to
[the enlarged chart](FIVE_ENLARGED.md). The argument uses a
computer-assisted positivity test and rational bounds.

## 1. Variables and preliminary estimates

Take \(l=8,\ \lambda=72,\ b=5/104,\ m=(1-b)/3,\ \alpha=2(1-m),\
\beta=2(1-2m),\ K_5=m^3\alpha^2\beta,\ c_b=(4b+5)/((2+b)(1+2b))\).
Put \(r=10^{-9},\ \varepsilon=b^2r,\ k=\log(K/K_5)\ge-\varepsilon\).
Use the [volume and phase variables](ORDER_TWO.md#1-a-common-phase-coordinate)
\[
 H=(\pi/\textstyle\int_{-1}^1Q^{-1/2}dx)^2,\quad h=H/b=1-\delta,\quad
 \theta=\sqrt H\int_{-1}^xQ^{-1/2}dy,\quad X=-\cos\theta,\quad
 d=1-X^2,\quad t=dx/dX,\quad g=t_\theta/t,\quad w=\sqrt d\,g .
\]
Means with subscript \(x\) use \(dx/2\), others use \(dX/2\).
In particular \(\langle y\rangle_x=\langle ty\rangle\). Define
\[
 \begin{gathered}
 e=G/m-1,\quad f=\log(1+e),\quad u=\log(G^2P/(m^3\alpha)),\\
 v=u-3f,\quad \zeta=3f-2u,\quad j=\zeta+k,\quad
 T=\langle e\rangle_x,\quad \sigma^2=T/b+r,\\
 F=f/b,\quad U=u/b,\quad p=\sqrt3 X,\quad\eta=\sqrt{17}P_8(X),\quad
 s=\langle p F\rangle,\quad Z=\langle\eta F\rangle .
 \end{gathered}
\]
Here \(P_8(1)=1\). For \(R(y)=\exp(y)-1-y\) put
\(S_0=3R(f)+2R(v)+R(\zeta)\) and \(S=S_0-R(\zeta)+R(j)\).
By [the shifted mean calculation](ODD_BELOW.md#2-the-shifted-mean)
\[
 \begin{aligned}
 -1<T&<b/(1-b),& \langle S\rangle_x+k&=3bc_bT,\\
 \langle e^j\rangle_x&=1-4mT/\beta,&
 \langle S_0\rangle_x&=3bc_bT-(1-e^{-k})\langle e^j\rangle_x,\\
 \langle(1+e)^{-1}\rangle_x&\le e^{\varepsilon/3}(1-a_0T),&
 a_0&=1-bc_b .
 \end{aligned}
\]
Thus \(T/b\ge-r/(3c_b),\ \sigma^2>.85r,\ |T|\le b\sigma^2\),
\(\langle e^j\rangle_x<1.01\).
Use \(e^{\varepsilon/3}-1<\varepsilon/2,\ e^\varepsilon-1<2\varepsilon\)
and \(c_b>2\) to obtain
\[
 \begin{gathered}
 \langle S_0\rangle_x\le3c_b b^2\sigma^2,\qquad
 \|f\|_{2,x}^2\le\langle e^2/(1+e)\rangle_x\le bc_bT+\varepsilon
                   \le c_b b^2\sigma^2,\quad
 \langle|e|\rangle_x\le1.6 b\sigma,\\
 (\|v\|_{2,x},\|\zeta\|_{2,x},\|u\|_{2,x})\le(4,8.8,7.3)b\sigma .
 \end{gathered}                                                     \tag{1}
\]
The absolute mean uses Cauchy–Schwarz with \(1+T<1/(1-b)\).
For the last line, \(3f+2v+\zeta=0\). Weighted Cauchy–Schwarz
on the positive parts as in [the finite proof](ODD_EXTEND.md)
bounds the squares by \(2S_0,10S_0,7S_0\) respectively.
Also \(D_u=(Qu_x)_x+2bu=6mR(f)+\alpha R(v)+\beta R(j)+\beta k
\ge-\beta\varepsilon\). Since \(\langle u\rangle_x\le(3-2m/\alpha)T\)
by the first flux and \(u=3f+v\),
\[
 \langle |D_u|\rangle_x\le(6-4m/\alpha)bT+2\beta\varepsilon
                           \le6 b^2\sigma^2 .                     \tag{2}
\]

The boxes in [the higher trial argument](ORDER_HIGHER.md#2-uniform-construction-of-the-boxes)
apply with
\[
 .45<h<1.06,\qquad |w|<10,\qquad -1<e<2.16,\qquad
 f+v<(51/10)b-2f .
\]
For the lower bound on \(h\) use the length test there with
\(K\ge K_5(1-10^{-7})>K_2>26/625\). For the upper bound,
[the averaging proof](ORDER_PHASE.md#1-the-upper-bound-by-averaging)
uses the inverse mean above with an additive loss at most \(\varepsilon\).
It gives
\[
 h\le1+\frac{1-b}{b}
 \left[\frac{(1-a_0)(32/(3\pi^2)-1)}{(1+\sqrt{a_0})^2}
              +\frac{\varepsilon}{1-a_0}\right]<1.06 .
\]
The polynomial test for \(G^2P\) is rerun at the lower rational
cutoff with the original \(b,m\). Hence \(e^u<1.28\).
For \(Y_0=1+e,\ z_0=e^u/Y_0^2,\ A=1.28\), we have
\[
 S_0=\frac{3e^2+(2z_0+1)(1-z_0)^2/z_0^2}{Y_0}
 \ge\frac{3e^2+(Y_0^2-A)_+^2/A^2}{Y_0}\ge 3e^2/A .
\]
For \(Y_0>A\), use \((Y_0^2-A)/(Y_0-1)\ge Y_0\)
and \(Y_0^2>3A(Y_0-A)\). Thus
\(\langle e^2\rangle_x\le1.28c_b b^2\sigma^2\).

## 2. Keeping the obstructing Legendre coefficient

Use the nodal inequality (4), trial matrix (5) and corrections
(6)–(8) in [the order-two proof](ORDER_TWO.md), with the polynomials
of [the higher trial proof](ORDER_HIGHER.md#1-the-reduction-for-arbitrary-even-degree).
The logarithms called \(u,v\) in the order-two proof are \(f,f+v\)
here. Use degrees \(5,0,1,2,3,4\), \(p_i=P_i^{(3,3)}(X)\)
and \(\mu=60\). A polynomial vanishing at the five nodes gives
a nonzero vector of coefficients \(a_i\) for which the integral of
the corrected matrix form is nonpositive.

The top entry before the logarithmic correction is (6) with
\(\mathcal N=m(16d^3p_5^2+3C)\) in place of \(N\).
The adjoint equations now have a singular row at degree 8.
Set
\[
 N_8=17\langle\mathcal N P_8\rangle=-2910208/369265,\qquad
 N=\mathcal N-N_8P_8 .
\]
Solve the two polynomial adjoint equations with **this** \(N\),
fixing the free homogeneous solution by \(\langle B P_8\rangle=0\).
Both equations are checked identically after substitution.
For positive weights \(\omega_i\) with \(\omega_5=1\), the
logarithmic correction at reference \(k=0\) is
\(\omega_i(\Psi-Ne)\), with coefficients of the three remainders
in \(\Psi\) given by
\[
 g_*=N-2m(A+B),\qquad l_*=-\alpha(A-B),\qquad j_*=-\beta B .
\]
Here \(A,B\) denote adjoint polynomials. The top entry retains
\(N_8 P_8 e\). The true correction has the additional term
\(\omega_i j_* (1-e^{-k})e^j\). With this term it integrates to zero.
The checker verifies \(0<j_*<500\).

* For \(.45\le h\le.72\) the test includes \(N_8 P_8 e\) and
  subtracts \(4\cdot10^{-5}\omega_i\) from each diagonal at reference \(k=0\).
  The resulting matrix is positive semidefinite. Restoring the true
  correction costs at most \(2\cdot500\cdot1.01\varepsilon<4\cdot10^{-5}\)
  in the mean per unit weight, contradicting the nodal inequality.
* For \(.72\le h\le1.06\) the test omits \(N_8P_8 e\) and subtracts
  \(115(3,2,1)\) from \((g_*,l_*,j_*)\) **before** the minimization
  in (7). All three reduced coefficients are positive. The resulting
  matrix is positive semidefinite. The reserved term on each diagonal
  per unit weight has mean
  \[
  \begin{aligned}
   D&=\langle115 S_0+j_*(1-e^{-k})e^j\rangle_x\\
    &=345bc_b T+\langle(j_*-115)(1-e^{-k})e^j\rangle_x\\
    &\ge b^2[345c_b\sigma^2-(345c_b+1010)r] .
  \end{aligned}
  \]

For \(\sigma\ge.003\) we have \(D>0\). Hence
\(0\ge D\sum_i\omega_i a_i^2+a_5^2 N_8\langle t\eta e\rangle/\sqrt{17}\).
Dividing by \(a_5^2>0\) gives the crucial inequality
\[
 \sigma^2\le L\langle t\eta e\rangle/b,\qquad
 L=\frac{|N_8|}{\sqrt{17}b[345c_b-(345c_b+1010)r/.003^2]}<.04984 .  \tag{3}
\]

## 3. Projection with the volume measure

Cauchy–Schwarz in (3) and (1) gives
\(\sigma\le L\sqrt{17 c_b/(1-b)}<.33\).
For any upper bound \(z\) on \(\sigma\), put
\[
 q=(1-b)\left[z+\sqrt{4c_b(1/12+.4bz)}\right].
\]
The [centered kernel](FINITE_EVEN.md#3-relative-length-shift)
and [phase comparison](EFFECTIVE_EVEN.md#3-phase-coordinates-and-the-trial-functions)
bound \(|Q/(b(1-x^2))-1|,|\delta|,|ht-1|\) by \(q\sigma\).
Thus \(t\le t_+=(1+qz)/\max(.72,1-qz)\).
Now \(\langle t\eta^2(1+e)\rangle\le t_++17\cdot1.6bz\),
so (3) gives
\(\sigma\le L\sqrt{c_b(t_++17\cdot1.6bz)}\).
Three updates yield \(\sigma<.087\).
For the omitted case \(\sigma<.003\), (1) and the same kernel give
\(\rho\le\|F\|_2\le\sigma\sqrt{c_b(1+qz)/(1-qz)}<.005\)
with \(z=.003\), completing that case.

Use \(z=.087\) and then \(z=.042\). Define
\[
 h_-=1-qz,\qquad M=(1+qz)/h_-,\qquad
 A_*=\sqrt{(1-b)^2\,1.28 c_b+q^2+2qz}/h_-,\qquad G_*=\sqrt{2M^3/3}\, A_* .
\]
We have \(M^{-1}\le t\le M\).
Expanding the square gives
\(\|((1-b)e/b-\delta)/h\|_{2,x}\le A_*\sigma\).
The [two-ended estimate](ELEVEN_CAPTURE.md#1-phase-geometry-and-spectral-shift)
therefore gives \(\|g\|_\infty\le G_*\sigma\).

Put \(Y=\langle t\eta F\rangle,\ V=\langle t\eta U\rangle\).
From (1), (3), \(0\le e-f\le e^2/(1+e)\)
and \(|t-1|\le2q\sigma/h_-\) we have
\[
 Y\ge y\sigma^2,\quad y=1/L-\sqrt{17}c_b b,\qquad
 |Z-Y|\le d_*\sigma^2,\quad d_*=2q\sqrt{Mc_b}/h_- .
\]
Testing \(h(dtU_X)_X=t(-2U+D_u/b^2)\) with \(\eta\)
and integrating by parts twice gives
\[
 (72-2/h)V=\langle t U g\eta_\theta\rangle
                     -\langle t\eta D_u\rangle/(hb^2).
\]
Consequently
\[
 |V|\le u_*\sigma^2,\qquad
 u_*=\frac{6\sqrt{17}/h_-+7.3 G_*\sqrt{72M}}{72-2/h_-}.
\]

In the measure \(t\,dX/2\), project orthogonally onto the span of
\(p/t,\eta\). They are orthogonal, each with squared norm between
\(1/M\) and \(M\). For any \(w_0=f,v,\zeta\) let \(q_0\) be its
projection. Cauchy–Schwarz and (1) give
\[
 |q_0|\le a=8.8 b z\sqrt{3M^3+17M}<1,\qquad
 C_*=1+\frac{a}{3(1-a)} .
\]
For \(|x|\le a\) the function
\((1+x)\log(1+x)-x\) is at most \(C_*x^2/2\), by the
series with absolute coefficients \(1/[i(i-1)]\) for \(i\ge2\).
Duality for \(R\), tested at \(x=q_0/C_*\), gives
\(\langle R(w_0)\rangle_x\ge\|q_0\|_{2,x}^2/(2C_*)\)
by orthogonality. In each direction the resulting quadratic for
the moments \(a_1,a_2\) of \(F,U\) is
\(15a_1^2-12a_1a_2+3a_2^2\).
Bound it below by \(3a_1^2\) in the first direction and
\(15(a_1-2a_2/5)^2\) in the second. This proves
\[
 3s^2+15(Y-.4V)^2\le E\sigma^2,\qquad E=3c_b M C_* .
\]
Since \(y>.4u_*\), it follows that
\[
 \sigma\le\frac{\sqrt{E/15}}{y-.4u_*},\qquad
 3\rho^2\le E\sigma^2-B_*\sigma^4,\quad
 B_*=15(y-.4u_*)^2-3(y+d_*)^2>0 .
\]
Indeed \(15(Y-.4u_*\sigma^2)^2-3(Y+d_*\sigma^2)^2\)
is increasing for \(Y\ge y\sigma^2\).
Completing the square gives \(\rho\le E/\sqrt{12B_*}\).
The first pass gives \(\sigma<.042\), the second
\(\sigma<.039,\ \rho<.0362\).

## 4. Extending the cutoff by a factor of ten thousand in log width

Now set \(r=10^{-5}\) in all definitions, in particular in
\(\sigma^2=T/b+r\). The previous preliminary estimates, boxes,
matrices and lower bound for \(D\) apply unchanged. For
\(\sigma<.01\) the kernel bound gives \(\rho<.016\) directly.
Otherwise \(D>0\). Keep its additive error explicitly, replacing
(3) by
\[
 L_0=\frac{|N_8|}{345c_b\sqrt{17}b},\qquad
 e_0=\frac{(345c_b+1010)r}{345c_b},\qquad
 \sigma^2\le L_0\langle t\eta e\rangle/b+e_0.
\]
In each of the first four Cauchy estimates of §3, use \(L_0\)
in place of \(L\) and replace the resulting upper bound \(w\)
by \((w+\sqrt{w^2+4e_0})/2\). This gives successively
\(.33,.117,.091,.088\) as upper bounds.

In the projection of §3 put \(y=1/L_0-\sqrt{17}c_b b\)
and \(c=e_0/L_0\). We now have \(Y\ge y\sigma^2-c\).
Write \(a=y-.4u_*,\ D_1=y+d_*,\ B_*=15a^2-3D_1^2\).
For each pass \(a,B_*>0\) and
\((15a-3D_1)(.01)^2>12c\). In particular \(a\sigma^2>c\)
and the same quadratic difference is increasing starting at
\(Y=y\sigma^2-c\). Hence
\[
 \begin{aligned}
 \sigma&\le\frac{\sqrt{E/15}+\sqrt{E/15+4ac}}{2a},\\
 3\rho^2&\le E\sigma^2-15(a\sigma^2-c)^2+3(D_1\sigma^2-c)^2\\
 &\le [E+(30a-6D_1)c]\sigma^2-B_*\sigma^4 .
 \end{aligned}
\]
The rational verifier uses \(z=.088,.042,.039\) successively and
on the last pass gives
\(\sigma<.039,\ \rho\le [E+(30a-6D_1)c]/\sqrt{12B_*}<.037\).
All substitutions of rounded constants here give upper bounds.
In particular the comparison polynomial can be evaluated after
lowering \(y\), increasing \(c,u_*,d_*,E\) and testing the strict
monotonicity conditions with those same constants.

## 5. Reproduction

Run with assertions enabled, SymPy and a C++17 compiler.

~~~sh
python3 -B five_jacobi.py --jobs 4
python3 -B five_bound.py
~~~

[The matrix driver](five_jacobi.py) specializes the existing
[exact generator](verify_order_higher.py) and [interval checker](verify_order_higher.cpp)
in a temporary directory. The two blocks of [integer coefficients](five_jacobi_coefficients.txt)
use the format of [the higher certificate](ORDER_HIGHER.md#3-interval-checks)
with five Chebyshev coefficients per polynomial, 275 integers per block
and divisor \(10^8\). The search for these multipliers plays no role
in verification. The first band uses both endpoints by affinity before
minimization. The second uses the full interval with the lifted test.
The binary64 assumptions, logarithm enclosures and subdivision rules
are as in [the order-two argument](ORDER_TWO.md).
The [matrix replay](five_jacobi_replay.txt) visits 91,882, 73,082
and 2,782,064 boxes, respectively. The [rational verifier](five_bound.py)
rounds upper bounds up and lower bounds down, including the square roots.
See [its output](five_bound_replay.txt).
