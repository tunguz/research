# Capturing the order-seven profiles

Use the [global bounds](SEVEN_BOUND.md) and the notation of
[the order-eleven capture proof](ELEVEN_CAPTURE.md) with
\[
 n=7,\quad l=10,\quad \lambda=110,\quad b=5/161,\quad
 m=(1-b)/3,\quad \alpha=2(1-m),\quad \beta=2(1-2m).
\]
Set \(K_7=m^3\alpha^2\beta,\ k=\log(K/K_7),\
\sigma^2=\langle e\rangle_x/b+10^{-9}\).
For every regular profile of order seven with ordered axes, including
affine resonances, we prove
\[
 K\ge K_7\exp(-10^{-9}b^2)\quad\Longrightarrow\quad
 \text{the profile lies in the uniqueness ball of the order-seven chart.}
\]
In particular this step does not assume that the starting profile
belongs to the known component.

## 1. Input estimates and phase change

In (1) of the order-eleven proof use the following bounds, supplied by
[the confinement proof](SEVEN_BOUND.md).
\[
 \begin{gathered}
 0<\sigma\le s_0=.0182,\quad |\langle e\rangle_x|\le b\sigma^2,\quad
 |k|,\ \langle S\rangle_x\le7.14 b^2\sigma^2,\\
 \langle|e|\rangle_x\le1.6 b\sigma,\quad
 \langle e^2\rangle_x\le2.62 b^2\sigma^2,\quad
 \|f\|_{2,x}^2\le\langle e^2/(1+e)\rangle_x\le2.38 b^2\sigma^2,\\
 \|v\|_{2,x}\le4 b\sigma,\quad \|u\|_{2,x}\le7.3 b\sigma,\\
 \langle N_f\rangle_x,\ \langle Q(1+e) f_x^2\rangle_x\le4.84 b^2\sigma^2,
 \qquad \langle |D_u|\rangle_x\le6 b^2\sigma^2 .
 \end{gathered}                                                     \tag{1}
\]
Here \(e=G/m-1,\ f=\log(1+e),\ u=\log(G^2P/(m^3\alpha)),\
v=u-3f,\ j=3f-2u+k\).
Subscripts \(x\) use \(dx/2\), other norms use the phase measure
\(dX/2\). Write \(t=dx/dX,\ X=-\cos\theta,\ d=1-X^2,\ g=t_\theta/t\).
Use \(F=f/b,\ U=u/b,\ v_s=v/b,\ j_s=j/b,\ \kappa=k/b\).

By [the centered kernel](FINITE_EVEN.md#3-relative-length-shift) and
[the phase comparison](EFFECTIVE_EVEN.md#3-phase-coordinates-and-the-trial-functions),
\[
 \begin{aligned}
 \|Q/(b(1-x^2))-1\|_\infty
 &\le \left[s_0+\sqrt{4\cdot2.38(1/12+.4bs_0)}\right]\sigma<.92\sigma,\\
 |\delta|,\ \|ht-1\|_\infty&<.92\sigma,\qquad h=1-\delta,\\
 Q/(b(1-x^2)),h&>.983,\qquad .967<t<1/.967,\qquad
 \|F\|_2<1.58\sigma .
 \end{aligned}
\]
For \(a=((1-b)e/b-\delta)/h\) use
\[
 \|a\|_{2,x}\le A_0\sigma,\qquad A_0=\sqrt{2.62+.92^2+2\cdot.92s_0}/.983.
\]
As in [order eleven, §1](ELEVEN_CAPTURE.md#1-phase-geometry-and-spectral-shift),
the two-ended estimate with \(A_0/.967^{3/2}<2.01\) and the real
Riccati estimate imply
\[
 \|g\|_\infty<1.7\sigma,\quad
 \|g/\sqrt d\|_2<1.2\sigma,\quad
 \|V\|_2\le(35/6)A_0\sigma/\sqrt{.967}<11.5\sigma<7.88R ,
 \quad R=.034.
\]
The actual mode is identified by its node count with the simple
root of [the chart](SEVEN_PEAK.md), continuing from zero potential
along the real segment. The last mode factor is less than \(1.364\)
and the complementary sum less than \(.667\). Thus
\[
 |\tau|\le\frac{1.364\cdot11.5\cdot.95}{.95-11.5s_0\cdot.667}\sigma,
 \qquad
 \delta=\frac{\tau}{\lambda-8/3+\tau},\qquad \lambda|\delta|<20\sigma.
\]
In particular \(|\delta|<.123841162713R\).

## 2. Endpoint and entropy bounds

Put \(M=\max(\|f\|_\infty,\|v\|_\infty,\|j\|_\infty)\). The two
fluxes have linear sources \(2mf+\alpha v\) and \(-2bu\) of
\(L^2_x\) norms at most \(6.45 b\sigma,\ 14.6 b^2\sigma\).
The nonlinear sources \(N_f,D_u\) in (1) each have mass at most
\(12b^2\sigma^2\) in \(dx\) on either half and absolute value
at most \(10\exp M\). Indeed \(R_u(y)=\exp y-1-y\le\exp M\)
for \(|y|\le M\), and \(|k|<1\). By
[the endpoint integral argument](ELEVEN_CAPTURE.md#2-uniform-control-of-the-exponential-remainders)
the nonlinear contribution to either sup norm is bounded by
\[
 \frac{12 b\sigma^2}{.983}
 \left(1+\log\frac{2}{b^2\sigma^2}+M\right)<(.12+.007M)\sigma .
\]
This uses monotonicity of \(z(1+\log(2/z^2))\) through \(z=bs_0\)
and \(2/(bs_0)^2<\exp(16)\).
Adding the mean and the linear part, the latter at cost
\(2\sqrt2/(.983b)\) times its norm, gives
\[
 \|f\|_\infty\le(19+.007M)\sigma,\qquad
 \|u\|_\infty\le(1.7+.007M)\sigma,\qquad
 M\le(62+.035M)\sigma .
\]
Therefore \(M<1.13,\ \|f\|_\infty<.35,\ 1+e>.65\).

Taylor's lower bound through degree three and the geometric upper
bound on the terms starting at degree two give
\[
 .31 y^2\le R_u(y)\le.81 y^2\qquad (|y|\le1.13).
\]
Since \(S=3R_u(f)+2R_u(v)+R_u(j)\), (1) gives
\[
 \langle3 f^2+2v^2+j^2\rangle_x\le(7.14/.31)b^2\sigma^2 .
\]
For the \(u\) estimate, use
\(3 f^2+2v^2+(j-k)^2=30(f-2u/5)^2+1.2u^2\).
The triangle inequality bounds the square root of its mean by
\((\sqrt{7.14/.31}+7.14 b\sigma)b\sigma\). Consequently
\[
 \|v_s\|_2<3.5\sigma,\qquad \|j_s\|_2<4.9\sigma,\qquad
 \|U\|_{2,x},\ \|U\|_2<4.5\sigma .
\]
Two-ended integration of the second flux gives
\(\|Qu_x\|_\infty\le(9+6\sigma)b^2\sigma\). Using
\(Qu_x=bht\sqrt d\,u_\theta\) and
\(\langle Q(1+e) f_x^2\rangle_x=bh\langle t(1+e) f_\theta^2\rangle\)
yields
\[
 \|\sqrt d\,U_\theta\|_\infty<10\sigma,\qquad
 \|F_\theta\|_2<16\sigma .
\]

## 3. Supremum estimates and uniqueness

Use the scaled sources \(N,B,D,J\) of
[(8) in the finite proof](ODD_EXTEND.md#4-analytic-chart-on-a-larger-ball)
and put \(M_0=\max(\sigma,\|F\|_\infty,\|U\|_\infty)\).
We have \(|\kappa|<.01\sigma\),
\(\|v_s\|_\infty\le4M_0,\ \|j_s\|_\infty<5.01M_0\).
Applying the upper quadratic bound with one factor in each norm gives
\(\|N/h\|_2\le17\sigma M_0,\ \|B/h\|_2\le34\sigma M_0\).
The shift estimate and the two derivative bounds imply
\[
 \begin{aligned}
 \|D\|_2&\le34\sigma M_0+
     [40\cdot4.5/(110\cdot.983)+1.2\cdot10]\sigma^2
       <34\sigma M_0+14\sigma^2,\\
 \|J\|_2&\le17\sigma M_0+
     [20\cdot1.58/.983+1.7\cdot16]\sigma^2
       <17\sigma M_0+60\sigma^2 .
 \end{aligned}
\]
Project \(U\) onto degrees \(0,1\) and \(F\) onto \(0,1,10\).
For the complementary terms the Legendre inverses in the finite
proof give
\[
 \|U\|_\infty\le9\sigma+.674\|D\|_2,\qquad
 \|F\|_\infty\le5\cdot1.58\sigma+.47\|D\|_2+.412\|J\|_2 .
\]
Indeed the retained degrees have sup costs \(2,5\) by
Cauchy–Schwarz. The two inverse norms from \(L^2\) to sup are
at most [\(\sqrt{49/108}<.674\)](NINE_PEAK.md#1-a-holomorphic-chart-with-radius-030)
and \(1.3/\sqrt{10}<.412\). By partial fractions, removing degree 10
from the first inverse, the coefficient on \(D\) in the second
inequality is at most
\[
 \frac{\alpha}{bh(\lambda-2)}
 \left(.674+\frac{\sqrt{21}}{\lambda-2}+.412\right)<.47 .
\]
Taking the maximum yields \(M_0\le9\sigma+23\sigma M_0+32\sigma^2\).
Since \(23s_0<1\),
\[
 M_0\le\frac{9+32s_0}{1-23s_0}\sigma<17\sigma .
\]
In particular \(M_0<3.03\sqrt{10}R\). Every input now lies strictly
within the bounds of [the order-seven chart](SEVEN_PEAK.md).
The parameter pair also satisfies
\(\sqrt{s^2+Z^2}\le\|F\|_2<R\).
The profile solves the projected equations and uses the chart's
simple root by §1. Uniqueness therefore captures it. The smaller
parameter radius used for the Hessian follows independently from
[global confinement](SEVEN_BOUND.md).

## Replay

Run the following from the repository directory with Python and
assertions enabled. Only the standard library is needed.

~~~sh
python3 -B seven_capture.py
~~~

The [exact arithmetic checks](seven_capture.py) give
[this replay](seven_capture_replay.txt). They assume (1) and the
linked analytic and spectral estimates. This proof is outside Lean.
