# The long-interval limit as \(K\uparrow K_*\)

Use \(K_*=32/729\), the upper homogeneous state \(m\), and the log variables \(F,U\) of [FIXED_K_TAIL.md](FIXED_K_TAIL.md#1-the-middle-of-a-long-profile). In particular
\[
 \gamma=\sqrt{3m-1},\quad m=(1+\gamma^2)/3,\quad
 \alpha=2(1-m),\quad \beta=2(1-2m),\quad K=m^3\alpha^2\beta,
 \quad F_0=\log m,\quad U_0=\log(m^3\alpha).
\]
Consider sequences of order-\(n\) profiles, including their resonances, with \(\gamma\to0\) and \(n\gamma\to\infty\). The complementary case \(n\gamma\) bounded is covered by [BOUNDED_DEFICIT.md](BOUNDED_DEFICIT.md), since \(\log(K_*/K)\sim15\gamma^4/4\).

Normalize the inward slope of \(Q\) to one independently at either end. For a profile let \(F_i,U_i\) be the values at the specified axis and put
\[
 \mu=(U_i-U_0)/\gamma^2,\qquad \nu=(F_i-F_0)/\gamma^{3/2}.
\]
We prove that both pairs are bounded and all limits lie on
\[
 \boxed{\displaystyle
 C_0\nu^2=-\mu\sqrt{1+2\mu/15},\qquad -15/2\le\mu\le0 ,} \tag{1}
\]
where \(C_0>0\) is specified in Section 2. We also obtain the limiting equations on compact time intervals, including first derivatives in these axis parameters, and classify all the limits far from both ends. These are the inputs to [the near-extremal classification](NEAR_EXTREMAL.md), with [exact checks](verify_near_extremal.py) for the algebraic reductions.

## 1. Uniform estimates before choosing the scale

Recall \(L=e^{U-3F},\ J=K e^{3F-2U}\) and
\[
 D=6G+L+J-4,\qquad H=-2+2G+L,\qquad G=e^F .
\]
Primes with subscript \(x\) mean volume derivatives. We use
\[
 Q_{xx}=6G-2,\quad (Q F_x)_x=H,\quad (Q U_x)_x=D,\quad
 U_{xx}=-(U_x^2-3U_x F_x+3F_x^2)\le0.
\]
The [compactness estimates](COMPACTNESS.md#1-uniform-axis-bounds) bound \(F,U\) in a fixed compact box everywhere, independently of the order. At \(F_0,U_0\) we have \(D=D_F=0,\ D_U=2\gamma^2\). Its Hessian is uniformly positive definite on a common enlarged box, by the sum of exponentials with spanning gradients. Thus
\[
 D\ge2\gamma^2(U-U_0)+c\big[(F-F_0)^2+(U-U_0)^2\big]
\]
for some positive constant \(c\). At a maximum of \(U\) the flux gives \(D\le0\), including by the inward derivative test at a regular axis. Consequently \(U\le U_0\) everywhere.

Set \(c_m=6m/(6-8m)>0\), bounded near \(\gamma=0\). The \(F\)-linear term of \(6G-2+c_m H\) at the upper state vanishes, and its \(U\)-linear coefficient is \(c_m\alpha>0\). Hence, by Taylor's formula and the preceding inequality, for a sufficiently large fixed \(C\) and all sufficiently small \(\gamma\),
\[
 \mathcal R=Q_x+c_m Q F_x-C Q U_x,\qquad
 \mathcal R_x=6G-2+c_m H-C D\le 2\gamma^2. \tag{2}
\]
Indeed take \(C\) large enough to dominate the quadratic remainder, then \(\gamma\) small so that \(c_m\alpha-2C\gamma^2>0\). In particular \((e^{c_m F-CU}Q)_x=e^{c_m F-CU}\mathcal R\), with the factor bounded above and below.

The inward axis data converge to the limiting homogeneous values as \(\gamma\to0\). To prove this take \(s\) with \(dx/ds=\sqrt Q\) and \(s=0\) at the axis. The total \(s\)-length tends to infinity by separation of mode zeros. The regular germs and compact state bounds of [COMPACTNESS.md](COMPACTNESS.md#2-the-middle-interval-has-bounded-length) give a subsequential regular half-line at \(K_*\). There \(D\ge0\). Also \(\mathcal R\le1\) by (2), so \(Q\lesssim x\). Consequently \(\int dx/Q\) diverges towards the far end. If \(x\) is unbounded this follows by comparison with \(1/x\), and if \(x\) stays bounded use \(\int ds/\sqrt Q\). Since \(Q U_x\) is nondecreasing from zero, bounded \(U\) forces \(Q U_x=0\) everywhere. Thus \(D=0\), forcing the limiting homogeneous values by strict convexity, and \(Q=x\). This also proves convergence on every fixed finite \(s\)-interval.

## 2. The inward problem at a general small scale

Allow \(d\to0\) with \(0<\gamma\le d\), put \(\kappa=\gamma/d\), and write the axis values as \(U_i=U_0+d^2\mu,\ F_i=F_0+d^{3/2}\nu\). In this section \(\mu,\nu\) refer to this more general scale and vary in bounded sets. Use
\[
 t=d s,\quad q=d\sqrt Q,\quad R=2q'/q,\quad
 f=(F-F_0)/d^2,\quad u=(U-U_0)/d^2,\quad
 V=F_s/d^2,\quad P=u' .
\]
Primes are now \(t\)-derivatives. The capital \(P\) in this note denotes the scaled derivative of the log variable. With \(\Omega=\sqrt{10/3},\ c_0=2/5,\ \Phi_d(z)=(e^{d^2z}-1)/d^2\), the exact equations are
\[
 \begin{aligned}
 q''&=(\kappa^2+3m\Phi_d(f))q,\qquad q(0)=0,\quad q'(0)=1/2,\\
 d f'&=V,\qquad V'=-\frac{\Omega^2}{d}(f-c_0 u)-\frac R2 V+dN,\\
 u'&=P,\qquad P'=R P/2-Z,\qquad
 R P= Z+\mathcal D,\\
 Z&=3V^2-3dPV+d^2 P^2,\qquad \mathcal D=D/d^4 .
 \end{aligned} \tag{3}
\]
Here \(d^4 N=H+d^2\Omega^2(f-c_0u)\). Since \(6-8m=\Omega^2+O(d^2)\) and \(\alpha=c_0\Omega^2+O(d^2)\), for bounded \(d^2(|f|+|u|)\) we have
\[
 |N|\lesssim (|f|+|u|)(1+|f|+|u|),\qquad
 \mathcal D=2\kappa^2u+10(f-c_0u)^2+\tfrac25u^2
    +O\big(d^2(|f|+|u|)^2(1+|f|+|u|)\big). \tag{4}
\]

### The limit and its regularity in the axis parameters

Pass to \(\kappa\to\kappa_0\in[0,1]\). Let \(u_*,q_*\) solve
\[
 \begin{aligned}
 u_*''&=\kappa_0^2 u_*+u_*^2/5,\qquad
 u_*(0)=\mu,\quad u_*'(0)=C_0\nu^2,\\
 q_*''&=(\kappa_0^2+2u_*/5)q_*,\qquad q_*(0)=0,\quad q_*'(0)=1/2 .
 \end{aligned} \tag{5}
\]
On every compact subinterval of positive times where this solution exists and \(q_*\) has stayed positive, \(q,q',u,P\) converge to \(q_*,q_*',u_*,u_*'\). The fast variables satisfy
\[
 \begin{aligned}
 \sqrt q\,(f-c_0u)&=A_0\nu\cos(\Omega t/d+\phi_0)+o(1),\\
 \sqrt q\, V&=-\Omega A_0\nu\sin(\Omega t/d+\phi_0)+o(1).
 \end{aligned} \tag{6}
\]
All these convergences are locally uniform with first derivatives in \(\mu,\nu\). At fixed positive times in this range the solution maps extend to small complex neighborhoods of the real parameters independent of \(d\), with uniform bounds. Time derivatives of the rapidly varying expressions in (6) are not asserted to converge.

The constants come from the regular scalar solution \(Y\) of
\[
 Y_{ss}+s^{-1}Y_s+\Omega^2 Y=0,\qquad Y(0)=1,\quad Y_s(0)=0 .
\]
The function \(Y_1=\sqrt{s/2}\,Y\) solves \(Y_{1,ss}+(\Omega^2+1/(4s^2))Y_1=0\). Hence
\[
 Y_1=A_0\cos(\Omega s+\phi_0)+O(1/s),\qquad
 Y_{1,s}=-\Omega A_0\sin(\Omega s+\phi_0)+O(1/s)
\]
for some \(A_0>0\). Indeed after rotating by the constant oscillator, the coefficient matrix is \(O(s^{-2})\); its transfer converges to an invertible matrix by integration and the same estimate for its inverse. Set \(C_0=3\Omega^2 A_0^2\).

We prove the convergence in detail. First, for \(0\le s\le B\) with \(B\) fixed, the regular germ and finite-time dependence at \(K_*\) give
\[
 q/d\to s/2,\quad q'\to1/2,\quad
 \sqrt d\,f\to\nu Y,\quad \sqrt d\, V\to\nu Y_s,\quad
 u\to\mu,\qquad P=O_B(1).
\]
Indeed the variation in \(F_i\) at the limiting constant solution solves the displayed equation for \(Y\), since the first variation of \(U\) in that direction is zero. More explicitly \(U_{xx}\) is quadratic in first derivatives, and \(U_x(0)=D_i=O(d^3)\), so \(U-U_i=O_B(d^3)\) and \(U_s=O_B(d^3)\) on this piece. Here the derivatives of \(F\) are \(O_B(d^{3/2})\) by analytic dependence. The same estimates hold on complex parameter boxes.

For later times let \(Y_d=\sqrt q(f-c_0u)\), \(k=q'/(2q)\), and \(\mathcal V_d=dY_d'\). By (3),
\[
 \begin{aligned}
 \mathcal V_d&=\sqrt q\,V+d k Y_d-c_0 d\sqrt q\,P,\\
 Y_d''+\frac{\Omega^2}{d^2}Y_d
   &=(k'+k^2)Y_d+\sqrt q\,[N-c_0(P'+2kP)] .
 \end{aligned} \tag{7}
\]
At \(t=dB\), \(Y_d,\mathcal V_d\) tend to \(\nu(Y_1(B),Y_{1,s}(B))\). On \(dB\le t\le t_0\) for small fixed \(t_0\), uniformly for sufficiently large \(B\) and then sufficiently small \(d\), we have
\[
 |Y_d|+|\mathcal V_d|+|u|+|P|\lesssim1,\qquad
 q=t(1/2+o(1)+O(t^{3/2})),\quad q'=1/2+o(1)+O(t^{3/2}). \tag{8}
\]
The \(o(1)\) here is taken at fixed \(B\). We include a bootstrap verification. Impose bounds on \(Y_d,\mathcal V_d,u\) larger than twice the initial limiting bounds, require \(q/t,q'\) to be within \(1/4\) of \(1/2\), and impose a sufficiently large fixed bound on \(P\). The latter follows initially uniformly for large fixed \(B\) in the limit \(d\to0\) from the energy \(2q'P=q(Z+\mathcal D)\), (4) and the asymptotic estimates on \(Y_1,Y_{1,s}\). On the bootstrap interval the first row in (7) then gives \(|f|+|V|\lesssim t^{-1/2}\), with constant independent of the chosen bound on \(P\) once \(d\) is small. The energy and (4) give an improved fixed bound on \(P\) by the same argument, since \(q\asymp t\), \(d^2 t^{-1/2}\) is small, and the terms involving \(dP\) are uniformly small for fixed bootstrap constants. Thus \(u\) changes by at most \(O(t_0)\), and \(q''=O(\sqrt t)\), giving the two estimates in (8). By (3), \(P'=O(1/t)\), so the right side of the oscillator equation (7) is \(O(t^{-2}+t^{-1/2})\), using \(k'=q''/(2q)-2k^2\). Its effect on the pair \((Y_d,\mathcal V_d)\) in the freely rotating frame is at most
\[
 C d\int_{dB}^{t_0}(t^{-2}+t^{-1/2})\,dt \le C/B+C d .
\]
Take the pair norm using \(\mathcal V_d/\Omega\) so the free rotation is isometric. These bounds close the bootstrap first choosing the fixed constants, then \(t_0\) small, \(B\) large and \(d\) small. They apply to complex data with modulus bounds on \(q/t-1/2,q'-1/2\), using the specified branch of \(\sqrt q\).

It follows by taking \(B\) arbitrarily large that (6) holds on compact positive subintervals up to \(t_0\). The energy and (4) give, in the limit,
\[
 2q_*'P_*=
 q_*(2\kappa_0^2u_*+\tfrac25u_*^2)+3\Omega^2 A_0^2\nu^2. \tag{9}
\]
Indeed the sine and cosine squares add to one in this expression. Subsequence compactness of \(q,q',u,P\) on such subintervals follows from (3), (8). The bounds on \(q',u,P\) give their stated starting data for \(q,u\), and (9) gives \(P_*(0+)=C_0\nu^2\). Passing to the integrated equations on compact positive intervals, the oscillatory linear terms have zero mean and each square has mean one half. Thus \(q_*''=(\kappa_0^2+2u_*/5)q_*\) and \(P_*'=q_*'P_*/q_*-3\Omega^2 A_0^2\nu^2/(2q_*)\). Eliminating the constant by (9) gives precisely (5). Averaging here follows by uniform approximation of the continuous coefficient functions by step functions. Uniqueness gives convergence of the whole sequence.

The argument extends over any fixed interval where (5) stays finite with \(q_*>0\) after \(t_0\). In fact on a bounded region with \(|q|\) bounded away from zero the right side of (7) is bounded, and the slow derivatives in (3) are bounded. The same estimates give convergence until a possible first exit from a fixed neighborhood of the limiting solution. Such exit is excluded by the convergence of the rotating pair and uniqueness for (5), also along subsequences of exit times. This also proves existence there from the initial germs for large indices. For small complex neighborhoods of any fixed real initial data the argument is identical, with the limiting ODE continued in that neighborhood and the square root continued from the positive branch. Uniformity follows by the same subsequence proof allowing convergent initial data. Cauchy estimates now give convergence of the indicated derivatives.

### The transported mode at a fixed positive time

For \(d=\gamma\), the coordinates in [the fixed-\(K\) analysis](FIXED_K_TAIL.md#one-long-side-or-two) have a useful normalization. Write
\[
 \Gamma=(g,w)=\gamma^{-2}
       (QG_{xx}/G,\ Q^{3/2}G_{xxx}/G),\qquad
 |\Gamma|_\Omega^2=g^2+(w/\Omega)^2 .
\]
Use the angle \(\arg(g-iw/\Omega)\), increasing at crossings of \(w=0\). At fixed positive times as above,
\[
 \Gamma=-\Omega^2(f-c_0u,V)+O(\gamma) . \tag{10}
\]
Indeed \(g=-\Omega^2(f-c_0u)-\gamma R V+\gamma^2(N+V^2)\) by (3), and \(w=\gamma g'-(\gamma R-\gamma^2 V)g\). For the latter use \(R'=2(\kappa^2+3m\Phi_d(f))-R^2/2\) and differentiate using (3). These expressions are analytic in the state up to \(\gamma=0\) on bounded sets.

Define the axis scalar
\[
 \lambda_i=\frac{G_{xx}(0)}{m\gamma^{3/2}} .
\]
By the inner calculation \(\lambda_i\to(\Omega^4/2)\nu\) locally uniformly with derivatives. In fact the regular \(Y\) in the limiting volume coordinate \(x=s^2/4\) has expansion \(1-\Omega^2 x+\Omega^4 x^2/4+\cdots\). When \(\lambda_i=0\) the shot is affine by [the axis jet formula and uniqueness](COMPACTNESS.md#4-fixed-k-slices). The divided vector \(\widehat\Gamma=\Gamma/\lambda_i\) extends analytically and never vanishes at positive times where the trajectory is regular, since it solves the homogeneous linear equation for the regular mode. On fixed compact positive time intervals,
\[
 \begin{aligned}
 |\widehat\Gamma|_\Omega &=
   \frac{2 A_0}{\Omega^2\sqrt{q_*}}+o(1),\\
 \arg_{\rm lift}(\widehat g-i\widehat w/\Omega)
   &=\Omega t/\gamma+\phi_1+o(1). \tag{11}
 \end{aligned}
\]
Here the angle has lift zero at the axis, and \(\phi_1\) is a single real constant. The errors tend to zero also with derivatives in \(\mu,\nu\). Indeed (6), (10) give the formula modulo \(2\pi\), with \(\phi_1=\phi_0+\pi\) modulo \(2\pi\). For \(\nu\) near zero division is justified by the simple affine root of \(\lambda_i\) and holomorphic estimates, subtracting the value at that root before taking the difference quotient.

For clarity about the lift, on \(0<s\le B\) at fixed \(B\) the divided mode, after multiplying by \(\sqrt\gamma\), converges to the one computed from the regular linear variation \(Y\). The convergence includes the lift from zero by the regular germ at the axis and the nonvanishing of the linear pair off it. On \(\gamma B\le t\le t_0\), (7)–(8) give the same rotating approximation to \(\sqrt q\,\Gamma\) as in (6), up to an error \(O(1/B)+o(1)\). To see the error in using (10) there, \(R=O(t^{-1}), R'=O(t^{-2}),\ |V'|\lesssim(\gamma^{-1}+t^{-1})t^{-1/2}\). In the displayed expressions for \(g,w\), the scaled remainders after multiplying by \(\sqrt q\) are \(O(\gamma/t+\gamma^2/\sqrt t)\) by (3)–(4) and the derivative bound \(|N_f|+|N_u|\lesssim1+|f|+|u|\). The division by \(\lambda_i\) preserves the estimate for the rotating approximation by the same difference quotient on fixed complex neighborhoods. One can do this first on bounded boxes for the short interval \(t\le t_0\). Hence there is a uniquely small angle error there for large \(B\), with the integer fixed by the inner regular solution. This proves (11) for the indicated common lift, since the subsequent compact positive intervals also have a uniform nonzero divided amplitude.

## 3. Bounding the actual axis data

Return to complete profiles with \(\gamma n\to\infty\). Their total time in any scale \(d\ge\gamma\) tends to infinity by the [separation estimate](BRANCH_TOPOLOGY.md#a-quantitative-oscillation-bound). We show that at both ends
\[
 |U_i-U_0|\lesssim\gamma^2,\qquad |F_i-F_0|\lesssim\gamma^{3/2}. \tag{12}
\]
Otherwise at a violating end use
\[
 d=\max\{\gamma,\sqrt{|U_i-U_0|}, |F_i-F_0|^{2/3}\}.
\]
By Section 1 it tends to zero. Along a subsequence \(\kappa=\gamma/d\to0\), and the scaled \(\mu,\nu\) converge with \(\mu\le0,\ \max(|\mu|,|\nu|)=1\). In (5) we have \(u_*''=u_*^2/5\), and \(u_*'\) is positive for positive times until \(u_*\) crosses zero, either immediately or in finite time. Before and through this crossing \(q_*\) is positive away from the starting point. In fact \(u_*'\) solves the same Jacobi equation as \(q_*\), and
\[
 q_*' u_*'-q_* u_*''=u_*'(0)/2 .
\]
If \(u_*'(0)>0\), the ratio \(q_*/u_*'\) increases from zero. If \(u_*'(0)=0\), the two solutions are positively proportional by their initial derivatives. Thus Section 2 applies a short time into \(u_*>0\), contradicting \(U\le U_0\). This proves (12).

Now take \(d=\gamma\). By concavity in \(x\) and Section 1, \(-C\le u\le0\) throughout the interval. The limiting \(u_*\) remains bounded and nonpositive as long as \(q_*>0\). In fact \(q_*\) cannot have a finite first zero after its start. At such a zero \(q_*'\) is strictly negative by uniqueness, and \(u_*\) remains regular there by boundedness and (5). At a time just before it, \(q>0\) can be made arbitrarily small while
\[
 \mathcal R=2q'+c_m\gamma q V-C\gamma^2 q P
\]
is bounded above by a fixed negative number by convergence at that time. In \(X=\gamma^2 x\) one has \(\mathcal R_X\le2\) and
\[
 (e^{c_mF-CU} q^2)_X=e^{c_m F-CU}\mathcal R
\]
by (2). Therefore the weighted square must reach zero before \(\mathcal R\) can rise to half its negative starting value, provided the starting square is sufficiently small. More explicitly, while \(\mathcal R\) stays below that negative bound the square has strictly negative derivative bounded away from zero. Thus the remaining \(X\)-length is \(O(q^2)\), and the remaining \(t\)-length \(\int dX/q\) is \(O(q)\) by integration using the weighted square as variable. This contradicts unbounded total \(t\)-length.

It follows that the limiting problem (5) has \(q_*>0\) on the entire positive half-line and \(-C\le u_*\le0\). Since \(u_*'\) solves the Jacobi equation of the positive \(q_*\), it is either zero identically or has at most one zero by the constant Wronskian. Hence \(u_*\) has a finite limit which must be an equilibrium, with \(u_*'\to0\) by (5) and boundedness. The limit cannot be \(-5\), because \(q_*''/q_*\) would be bounded above by a strictly negative constant on a half-line, impossible for a positive function by concavity. Thus the limit is zero. The oscillator energy gives
\[
 (u_*')^2=u_*^2(1+2u_*/15).
\]
The nonnegative initial derivative in (5) proves (1). More precisely \(u_*\equiv0\) at \((0,0)\), and otherwise
\[
 u_*=-\tfrac{15}{2}\operatorname{sech}^2((t+t_0)/2),\qquad t_0\ge0 . \tag{13}
\]
The oval (1) is smooth, including at \((-15/2,0)\) where one uses the squared equation and the implicit function theorem in \(\mu\).

At \((-15/2,0)\), called the double-zero limit, one has \(t_0=0\) and
\[
 q_*=\tanh(t/2)\operatorname{sech}^2(t/2),\qquad 2 q_*'/q_*\to-2.
\]
At every other point of the oval \(q_*\) grows as a positive multiple of \(e^t\) and \(2 q_*'/q_*\to2\). This is immediate for \(u_*=0\), and otherwise follows by reduction of order with the positive solution \(u_*'\) of the Jacobi equation. For \(t_0>0\), \(u_*'\sim c e^{-t}\) with \(c>0\), and \(q_*/u_*'\) grows by integrating the Wronskian formula above.

## 4. The deep interior

We prove that all translated limits at times with distance from both ends tending to infinity have
\[
 u=P=f=V=0,\qquad
 R=\pm2\quad\text{or}\quad R=2\tanh(t-t_c). \tag{14}
\]
The assertion for the rapidly varying pair \(f,V\) is uniform convergence to zero in this regime.

Indeed \(u\) is bounded, and \(\int |P|\,dt\lesssim1\) since the sign can change only from positive to negative by concavity in volume. The energy and strict convexity from Section 1 give
\[
 f^2+V^2+\gamma^2P^2\lesssim1+|RP|.
\]
Since \(F\) is in a compact box and \(R'=2+6m\Phi_\gamma(f)-R^2/2\), we obtain
\[
 R'\le -R^2/4+C(1+|P|^{2/3}).
\]
This bounds \(R\) above at every point at least one time unit from the left endpoint. On the preceding unit interval subtract the integral of the nonnegative forcing from its left end. The result is nonincreasing and while positive has derivative at most minus one quarter of its square, giving the bound at the right end. The subtracted integral is bounded by the \(L^1\) estimate on \(P\). Reverse direction for the lower bound. Then \(|P'|\lesssim1+|P|\) away from the ends, so its integral bound and Gronwall give a pointwise bound there. All scaled states are now bounded.

Normalize \(q=1\) at the translating origin, which affects no other state variable. On any compact translated interval \(q\) is bounded above and away from zero. Equations (3)–(7) apply there. The rotating oscillator pair has derivative \(O(\gamma)\) in the freely rotating frame by (7). After subselection its amplitude therefore has a constant limit, and the averaging argument gives the whole-line system
\[
 u_*''=u_*+u_*^2/5,\qquad q_*''=(1+2u_*/5)q_*,\quad q_*>0,
\]
with bounded nonpositive \(u_*\). The same Wronskian reasoning as in Section 3 gives limits \(u_*\to0\) at both ends. A nonconstant solution must be the pulse (13) with some translated center. This is impossible. Its derivative \(w=u_*'\) has a simple zero at the center, is positive to the right and decays there. The constant Wronskian \(q_*'w-q_*w'\) is strictly negative at the center. Thus \(q_*/w\) would become negative by integration of the derivative, since \(\int w^{-2}\) diverges at infinity. Therefore \(u_*\equiv0\). The energy in (3)–(4) forces \(f,V\to0\) uniformly on compact translated intervals since \(P\to0\). The equation for \(q_*\) now gives exactly (14).

In particular a zero of \(R\) sufficiently far from both ends is strictly upward, and there can be at most one in the deep part. If there is a sequence of such crossings with both distances diverging, both inward limiting axis pairs must be the double-zero limit of Section 3. Indeed an axis pair with \(R_*\to2\) at large inward times would require a downward crossing before the deep upward one, contradicting (14). Otherwise, after taking a subsequence and possibly reflecting, all but bounded end pieces lie arbitrarily close to the constant state \(R=2\) in the forward orientation. To see this, any sequence of deep states bounded away from the two constant possibilities would give the hyperbolic tangent translate and a crossing with both distances diverging. The sign on the long part is then fixed. In this second case the left limiting pair is on (1) away from the double-zero point, and the right limiting pair is the double-zero point.
