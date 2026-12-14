# Capturing all competitors at order 11

Work with the normalized negative-Λ profiles and ordered axes, including
the affine resonances of order 11. This note connects
[the spectral confinement](ELEVEN_BOUND.md) to
[the analytic chart at the maximum](ELEVEN_PEAK.md).
The new estimate is that **every** such profile over
\[
                   K\ge K_{11}\exp(-10^{-9}b^2)
\]
lies in the chart's uniqueness ball. This includes possible competitors
on components that continuation from Kerr might have missed.

We use [the finite-order notation](ODD_EXTEND.md#1-bounds-on-all-competitors)
with \(l=14,\ \lambda=l(l+1)=210,\ b=10/(3\lambda-8)=5/311\),
\(m=(1-b)/3,\ \alpha=2(1-m),\ \beta=2(1-2m)\).
Use \(A=1-x^2,\ d=1-X^2,\ X=-\cos\theta,\ t=dx/dX,\ g=t_\theta/t\)
and \(H=(\pi/\int Q^{-1/2}\,dx)^2=bh,\ \delta=1-h\).
Norms and means with subscript \(x\) use \(dx/2\), others use \(dX/2\).
Define
\[
 \begin{gathered}
 e=G/m-1,\quad f=\log(1+e),\quad u=\log(G^2P/(m^3\alpha)),\\
 k=\log(K/K_{11}),\quad v=u-3f,\quad j=3f-2u+k,\qquad
 \sigma^2=\langle e\rangle_x/b+10^{-9},\\
 R_u(y)=\exp y-1-y,\qquad S=3R_u(f)+2R_u(v)+R_u(j).
 \end{gathered}
\]
The fluxes and remainders are
\[
 \begin{aligned}
 (Qf_x)_x &=2mf+\alpha v+N_f,& N_f&=2mR_u(f)+\alpha R_u(v),\\
 (Qu_x)_x &=-2bu+D_u,& D_u&=6mR_u(f)+\alpha R_u(v)+\beta R_u(j)+\beta k .
 \end{aligned}
\]
We use the following consequences of the spectral proof, rounded up.
\[
 \begin{gathered}
 0<\sigma\le s_0=.01071,\quad |\langle e\rangle_x|\le b\sigma^2,\quad
 |k|,\ \langle S\rangle_x\le7.5 b^2\sigma^2,\\
 \langle|e|\rangle_x\le1.6 b\sigma,\qquad
 \langle e^2\rangle_x\le2.65 b^2\sigma^2,\qquad
 \langle e^2/(1+e)\rangle_x\le2.5 b^2\sigma^2,\\
 \|f\|_{2,x}\le\sqrt{2.5}b\sigma,\quad
 \|v\|_{2,x}\le4 b\sigma,\quad \|u\|_{2,x}\le7.3 b\sigma,\\
 \langle N_f\rangle_x,\ \langle Q(1+e) f_x^2\rangle_x\le5.041 b^2\sigma^2,
 \qquad \langle |D_u|\rangle_x\le6 b^2\sigma^2.
 \end{gathered}                                                   \tag{1}
\]
Write \(F=f/b,\ U=u/b,\ v_s=v/b,\ j_s=j/b,\ \kappa=k/b\)
and \(R_s(y)=R_u(by)/b^2\).

## 1. Phase geometry and spectral shift

By the [centered Dirichlet kernel](FINITE_EVEN.md#3-relative-length-shift),
\[
 \|Q/(bA)-1\|_\infty\le
 [s_0+\sqrt{10(1/12+1.6 b s_0/4)}]\sigma<.94\sigma .
\]
We used the absolute value of the mean in (1), so no sign assumption
on the tilt or the shift is required. Integration gives
\(|\delta|<.94\sigma\). Since \(ht\) is between \(1\pm.94\sigma\)
by [the phase comparison](EFFECTIVE_EVEN.md#3-phase-coordinates-and-the-trial-functions),
\[
     Q/(bA),h>.989,\qquad .979<t<1/.979,\qquad \|F\|_2<1.6\sigma .
\]
For the phase input \(a=((1-b)e/b-\delta)/h\), (1) gives
\[
 \|a\|_{2,x}\le A_0\sigma,\qquad
 A_0=\sqrt{2.65+.94^2+2\cdot.94s_0}/.989 .
\]
The [two-ended estimate](FINITE_EVEN.md#5-controlling-the-final-diagonal)
for \(t_\theta\) with source \(ta\) applies with
\(W=A_0/.979^{3/2}<2\). Therefore
\[
 \|g\|_\infty<1.7\sigma,\qquad \|g/\sqrt d\|_2<1.2\sigma .
\]

By [the real Riccati bound](EFFECTIVE_EVEN.md#the-mode),
\(\|V\|_2\le (35/6) A_0\sigma/\sqrt{.979}<11.4\sigma<7.75 R\),
where \(R=.023\). The [chart's eigenvalue construction](ELEVEN_PEAK.md)
therefore applies. For this bounded real potential the root of
index 11 is the actual eigenvalue by its node count, as in
[the index argument](PHASE_BELOW.md#2-capture-at-the-shifted-level).
The last reference mode has \(\|e_{11}^2\|_2<1.426\), and the
complementary sum is less than .65. Hence the shift obeys
\[
 |\tau|\le\tau_*\sigma,\qquad
 \tau_*=\frac{1.426\cdot11.4\cdot.95}{.95-11.4s_0\cdot.65},
 \quad \delta=\frac{\tau}{\lambda-8/3+\tau},\qquad
 \lambda|\delta|<20\sigma .
\]
In particular \(|\delta|<.059R\).

## 2. Uniform control of the exponential remainders

Put \(M=\max(\|f\|_\infty,\|v\|_\infty,\|j\|_\infty)\), which is
finite for every smooth regular profile. We first adapt the
[endpoint integral estimate](ODD_EXTEND.md#controlling-pointwise-values-before-linear-inversion).
For \((Q\phi_x)_x=L+N\) with zero endpoint flux, integration from
each axis and then from zero gives
\[
 \|\phi-\phi(0)\|_\infty\le
 \frac1{.989 b}\max_{\pm}\int_0^1
  (|L(\pm x)|+|N(\pm x)|)\operatorname{arctanh}x\,dx .
\]
For \(\phi=f,u\) the linear parts have \(L^2_x\) norm at most
\(6.44 b\sigma,\ 14.6 b^2\sigma\), respectively, by (1).
The integral for each linear part costs at most \(\sqrt2\) times
its norm since \(\int_0^1(\operatorname{arctanh}x)^2dx<1\)
by \(2\operatorname{arctanh}x\le.7-\log(1-x)\).

Each remainder is bounded by \(10\exp M\) in absolute value and its
mass on either half is at most \(12 b^2\sigma^2\). For the increasing
majorant \(\frac12\log(2/(1-x))\) the upper bound on the weighted
integral is obtained by putting this mass at the right end at maximal
density. This gives
\[
        6 b^2\sigma^2\left[1+\log\frac{20\exp M}{12b^2\sigma^2}\right].
\]
Consequently in
\(\|\phi\|_\infty\le\|\phi\|_{1,x}+2\|\phi-\phi(0)\|_\infty\)
the nonlinear contribution is below \((.05+.0022M)\sigma\).
Here \(a(1+\log(2/a^2))\) is increasing for \(0<a\le b s_0\)
and \(2/(b s_0)^2<\exp(19)\).
Adding the linear and mean bounds gives
\[
 \|f\|_\infty\le(19+.0022 M)\sigma,\qquad
 \|u\|_\infty\le(.9+.0022 M)\sigma,\qquad
 M\le(59+.011 M)\sigma .
\]
Thus \(M<.64\) and \(\|f\|_\infty<.21\), so \(1+e>.79\).

For \(|y|\le.64\) use Taylor's formula through degree three for the
lower bound, and the power series with successive ratios at most
\(.64/3\) for the upper bound, to get
\[
                   .39 y^2\le R_u(y)\le.64 y^2 .
\]
This also bounds \(R_s\) by the same multiples of the square for
the three scaled inputs. From (1),
\[
        \langle 3f^2+2v^2+j^2\rangle_x\le(7.5/.39)b^2\sigma^2 .
\]
In particular \(\|v_s\|_2<3.2\sigma,\ \|j_s\|_2<4.5\sigma\).
For the remaining input use the identity
\[
 3f^2+2v^2+(j-k)^2=30(f-2u/5)^2+1.2u^2 .
\]
By the triangle inequality in the three components,
\[
 \|U\|_{2,x}\le\frac{\sqrt{7.5/.39}+7.5 b\sigma}{\sqrt{1.2}}\sigma
 <4.1\sigma,\qquad \|U\|_2<4.2\sigma .
\]
Now integrating the second flux from both ends gives
\(\|Qu_x\|_\infty\le(2\cdot4.1+6\sigma)b^2\sigma\).
Since \(Qu_x=Hdt u_X\), and since the energy in (1) is
\(H\langle t(1+e)f_\theta^2\rangle\), we obtain
\[
 \|\sqrt d\,U_\theta\|_\infty<9\sigma,\qquad
 \|F_\theta\|_2<21\sigma .
\]

## 3. Supremum norms and uniqueness

Use the sources \(N,B,D,J\) in
[the projected chart](ODD_EXTEND.md#4-analytic-chart-on-a-larger-ball)
and write
\(M_0=\max(\sigma,\|F\|_\infty,\|U\|_\infty)\).
Then \(\|v_s\|_\infty\le4M_0,\ \|j_s\|_\infty<5.01M_0\).
The upper quadratic bound in §2 gives
\(\|N/h\|_2\le12\sigma M_0,\ \|B/h\|_2\le24\sigma M_0\).
Using \(\lambda|\delta|<20\sigma\) in the two shift terms gives
\[
 \|D\|_2\le24\sigma M_0+12\sigma^2,\qquad
 \|J\|_2\le12\sigma M_0+69\sigma^2 .
\]
The two transport terms here cost at most
\(1.2\cdot9\sigma^2\) and \(1.7\cdot21\sigma^2\), respectively.

Project \(U\) onto degrees \(0,1\) and \(F\) onto \(0,1,14\).
For the remaining terms use the complementary inverses and partial
fraction identity of the chart. They give
\[
 \begin{aligned}
 \|U\|_\infty&\le 8.4\sigma+.75\|D\|_2 ,\\
 \|F\|_\infty&\le1.6\sqrt{33}\,\sigma+.47\|D\|_2+.35\|J\|_2 .
 \end{aligned}
\]
For the second row use \(1.3/\sqrt{14}<.35\) and
\[
 \frac{\alpha}{bh(\lambda-2)}
 \left(.75+\frac{\sqrt{29}}{\lambda-2}+\frac{1.3}{\sqrt{14}}\right)
 <.47 .
\]
It follows that \(M_0\le10\sigma+18\sigma M_0+30\sigma^2\), hence
\[
                        M_0<13\sigma .
\]
Together these bounds lie strictly inside every input row of the
order-11 chart with \(R=.023\). Also the two coefficients \(s,Z\)
obey \(\sqrt{s^2+Z^2}\le\|F\|_2<1.6\sigma<R\).
The genuine profile satisfies the fixed point equations, including
the simple eigenvalue update by §1. Uniqueness in the ball therefore
captures this profile. The sharper parameter radius for the Hessian
test is supplied separately by [the spectral proof](ELEVEN_BOUND.md).

## Replay

Run the following from the repository directory with Python and
assertions enabled. Only the standard library is needed.

~~~sh
python3 -B eleven_capture.py
~~~

The [arithmetic checks](eleven_capture.py) verify the finite
comparisons here. See the [replay](eleven_capture_replay.txt).
They assume the bounds (1) and the complementary and eigenvalue
estimates from the linked proofs. This argument is outside Lean.
