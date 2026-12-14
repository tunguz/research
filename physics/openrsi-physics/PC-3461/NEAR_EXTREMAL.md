# All orders sufficiently near the upper AdS bound

Use \(K_*=32/729\), and order-\(n\) profiles with the axes ordered and the affine resonances adjoined, as in [the mode bounds](BRANCH_TOPOLOGY.md). The fixed-\(K\) affine family itself is a separate interval, attached at the indicated resonances.

The [effective upper strip](BOUNDED_CAP.md) now gives a numerical
choice for the fiber statement. If \(K=8m^3(1-m)^2(1-2m)\)
with \(m>1/3\), it suffices that
\(0<3m-1\le\exp(-2\cdot10^{30})\). The proof below also selects
a level between consecutive orders for its disk argument.

**Theorem.** There exists \(K_0<K_*\), independent of the order, such that for \(K_0\le K<K_*\) **every** order-\(n\) fiber is
\[
 \boxed{\quad
 \begin{cases}
 \text{one circle},& K<M_n,\\
 \text{one point},& K=M_n,\\
 \varnothing,& K>M_n.
 \end{cases} \quad}
\]
Here \(M_n\) is the maximum with the affine resonances adjoined. At even orders represented in this range \(M_n=K_n\) and the point is homogeneous. At odd orders it is a non-affine even profile and \(M_n>K_n\), with the sharp asymptotic in [HIGH_ORDERS.md](HIGH_ORDERS.md). The [complete list of deletions and reflection quotients](HIGH_ORDERS.md#deleting-resonances-and-taking-reflection) holds throughout the range. In particular there are no further circles, isolated points or singular graph components there.

One can choose \(K_0\) so that for each represented order the entire space over \(K\ge K_0\), including resonances, is a closed disk, with one nondegenerate maximum of \(K\) and no other critical points. Reflection acts up to conjugacy by a half-turn at even orders and reflection across a diameter at odd orders. Every non-affine profile in this range is on a component whose closure meets the affine family when \(K\) varies. In particular the additional circle counts of [the fixed-level stabilization result](TAIL_STABILIZATION.md) both vanish on this range. The constants in the proof are not effective cutoffs, and the proof does not decide whether extra components occur farther down the interval \(0<K<K_*\).

The [symbolic companion](verify_near_extremal.py) checks the scaling, pulse, oscillator and coordinate identities used here and in the limit argument. The convergence and topology arguments are analytic.

## 1. The remaining regime

Write \(m\in(1/3,1/2)\) for the upper homogeneous root at \(K\), and
\[
 \gamma=\sqrt{3m-1},\qquad \omega=\tfrac12\sqrt{25-35m},\qquad
 \Omega=\sqrt{10/3}.
\]
In particular \(\omega=\Omega+O(\gamma^2)\). Profiles near \(K_*\) have \(n\to\infty\) by [the order bounds](BRANCH_TOPOLOGY.md). For bounded \(n\gamma\), [BOUNDED_DEFICIT.md](BOUNDED_DEFICIT.md) already gives the asserted fiber and regularity results, since \(\log(K_*/K)\sim15\gamma^4/4\). It remains to analyze
\[
 \gamma\to0,\qquad n\gamma\to\infty. \tag{1}
\]
Here \(K<K_n\) for large indices by the rational resonance formula. Thus there are precisely two affine resonances of the chosen order by [the resonance comparison](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant). We show that every profile lies on the same regular circle as these points. We use the compactness, initial-value estimates and notation of [NEAR_EXTREMAL_LIMIT.md](NEAR_EXTREMAL_LIMIT.md), always taking \(d=\gamma\).

In time \(t=\gamma s\) let \(R=2q'/q,\ q=\gamma\sqrt Q\). The scaled log perturbations are \(f=(F-F_0)/\gamma^2,\ u=(U-U_0)/\gamma^2,\ V=\gamma f',\ P=u'\). For the mode use
\[
 \Gamma=(g,w)=\gamma^{-2}(QG_{xx}/G,\ Q^{3/2}G_{xxx}/G),\qquad
 e_\theta=(\cos\theta,-\Omega\sin\theta).
\]
Angles are lifted clockwise with \(|\Gamma|_\Omega^2=g^2+(w/\Omega)^2\). Under reversal \(R,P,w\) change sign, while \(g\) is unchanged.

There are two possibilities after subselection by [the deep-interior limit](NEAR_EXTREMAL_LIMIT.md#4-the-deep-interior).

* At least one limiting axis pair \((\mu,\nu)\) is on the oval
  \[
   C_0\nu^2=-\mu\sqrt{1+2\mu/15},\qquad -15/2\le\mu\le0 \tag{2}
  \]
  away from \(D=(-15/2,0)\). Reflecting if necessary, it is the left one. The other pair tends to \(D\), and there is a long passage near \(R=2,\ f=u=P=V=0\).
* Both pairs tend to \(D\). The trajectory has a deep crossing of \(R=0\) with both distances to the axes tending to infinity. The outward limit from the crossing is \(R=2\tanh t,\ f=u=P=V=0\) in both directions.

We first give estimates for joining the long region to an end near \(D\).

## 2. The terminal surface at fixed time from an axis

We work in the direction towards that axis. Cut at a fixed large **scaled inward time** \(B\) from the axis. This choice keeps the rapid phase at the cut independent of the input data to leading order. The regular solutions near \(D\) give a surface in \((R,P,\Gamma)\). We claim it is a graph
\[
 P=P_e(R,z_e),\qquad \Gamma=z_e e_{\theta_e(R,z_e)},\qquad
 \theta_e=-\Omega B/\gamma-\phi_1+o_{C^1}(1). \tag{3}
\]
The variable \(z_e\) is a signed radius. The small error in (3) is at fixed \(B\) and \(\phi_1\) is the constant of [the divided mode asymptotic](NEAR_EXTREMAL_LIMIT.md#the-transported-mode-at-a-fixed-positive-time). The center of this graph corresponds to the exact affine end
\[
 Q=x(1-\gamma^2 x)^2,\qquad G=(1-2\gamma^2)/3+\gamma^4 x \tag{4}
\]
in inward unit-slope coordinates. Write \(R_e^0(\gamma),P_e^0(\gamma)\) for its \(R,P\) at the cut in the outward orientation. Thus \(P_e(R_e^0,0)=P_e^0<0\). By taking \(B\) large, then a small fixed graph neighborhood and \(\gamma\) small, one can make
\[
 |R_e^0-2|+|P_e^0|+\|D P_e\|
\]
arbitrarily small there. All graph neighborhoods in this section may depend on \(B\), but have sizes bounded below independently of small \(\gamma\).

Here is the verification. The exact end (4) is [the affine double-zero orbit](FIXED_K_TAIL.md#one-long-side-or-two). Its scaled axis pair tends to \(D\) by direct substitution. Its \(q\) is \(q_D(t)=\tanh(t/2)\operatorname{sech}^2(t/2)\) in the inward coordinate. Its limiting \(u\) is \(u_D(t)=-(15/2)\operatorname{sech}^2(t/2)\), so the two displayed changes of the center are \(O(e^{-B})+o(1)\). For the nearby endpoints the limiting \(R,P\) in the outward orientation are \(-2q_*'/q_*,-u_*'\) at \(B\), with the functions of [the initial-value limit](NEAR_EXTREMAL_LIMIT.md#the-limit-and-its-regularity-in-the-axis-parameters). Their \(\nu\)-derivatives vanish at \(D\) by the \(\nu^2\) initial condition. Use \(Y=\partial_\mu u_*|_D\), so \(Y''=(1+2u_D/5)Y,\ Y(0)=1,\ Y'(0)=0\). Then
\[
 \partial_\mu(q_*'/q_*)|_D=
 \frac{2}{5 q_D(B)^2}\int_0^B Y q_D^2\,dt.
\]
The integral tends to \(-1/6\). Indeed \(u_D'=(15/2)q_D\), so \(q_D'''-(1+2u_D/5)q_D'=3q_D^2\), and the integral equals
\([Yq_D''-Y'q_D']_0^B/3\).
The Wronskian \(Y q_D'-Y' q_D=1/2\) and \(q_D\sim4e^{-t}\) give \(Y,Y'\sim-e^t/16\) by reduction of order. These formulas yield the limit and show \(|\partial_\mu R|\asymp e^{2B}\) while \(|\partial_\mu P|=O(e^B)\).

For \(\lambda_i=G_{xx}(0)/(m\gamma^{3/2})\) in unit-slope coordinates, take \(z_e=\lambda_i|\widehat\Gamma(B)|_\Omega\), where \(\widehat\Gamma=\Gamma/\lambda_i\) is the divided mode. By [the end estimates](NEAR_EXTREMAL_LIMIT.md#the-transported-mode-at-a-fixed-positive-time) \(z_e\) has a nonzero limiting \(\nu\)-derivative and zero limiting \(\mu\)-derivative at \(D\). The map to \(R,z_e\) is therefore uniformly invertible locally, with the derivative bound claimed for \(P_e\). The lift of the angle for the divided vector is negated by reversal, giving (3). The holomorphic estimates of the end analysis, or Cauchy estimates on smaller neighborhoods, give uniform smooth bounds for these maps with the constant angular term removed. The maps are considered locally in the real variables, with the real analytic norm of the nonzero divided vector.

## 3. Uniform estimates through a long interval

On a fixed neighborhood of \(-2\le R\le2,\ f=u=P=V=0\), the four variables \(R,P,\Gamma\) are regular analytic coordinates on the energy shell, uniformly as \(\gamma\to0\). By [(3)–(4) and (10) of the limiting calculation](NEAR_EXTREMAL_LIMIT.md), the equations determining \(f,u,V\) at \(\gamma=0\) are
\[
 g=-\Omega^2(f-2u/5),\qquad w=-\Omega^2 V,\qquad
 RP=3V^2+10(f-2u/5)^2+2u+2u^2/5 . \tag{5}
\]
Their derivative in these unknowns is invertible at the indicated segment. The exact evolution takes the form
\[
 \begin{aligned}
 R'&=2-R^2/2+6m\Phi_\gamma(f),\\
 P'&=RP/2-Z,\qquad Z=3V^2-3\gamma P V+\gamma^2 P^2,\\
 \Gamma'&=M\Gamma,\qquad
 M=\begin{pmatrix}
 R-\gamma V &1/\gamma\\ -10G/\gamma&-3R/2
 \end{pmatrix}.
 \end{aligned} \tag{6}
\]
Here \(\Phi_\gamma(f)=(e^{\gamma^2f}-1)/\gamma^2\). The matrix equation is the scaled [transport of the mode](FIXED_K_TAIL.md#one-long-side-or-two). At \(R=2,\ P=\Gamma=0\), write the matrix as \(M_+\). Its eigenvalues are \(-1/2\pm i\omega/\gamma\). We use an orientation-preserving \(S_\gamma\), with \(S_\gamma\to\operatorname{diag}(1,\Omega)\), such that
\[
 e^{M_+ t}=e^{-t/2} S_\gamma\,\operatorname{Rot}_{\omega t/\gamma} S_\gamma^{-1}
\]
where \(\operatorname{Rot}\) is ordinary clockwise rotation. For example take first column \((1,0)\) and second column \(-(\gamma/\omega)(M_++I/2)(1,0)\). Crucially \(M-M_+\) is uniformly analytic and
\[
 \|M-M_+\|\lesssim |R-2|+\gamma(|P|+|\Gamma|).
\]
The large constant skew part is removed by conjugating with the displayed propagator.

### The two boundary problems

Use either of two initial choices.

1. Start near \(E_+=(2,0,0)\), with specified \(R(0)=R_i\) close to 2 and \(\Gamma(0)=z e_\theta\) small. We allow signed \(z\), including zero with its divided vector.
2. Start at \(R(0)=0,\ \Gamma(0)=z e_\theta\) with \(z>0\) small.

Set \(R_c=2\) in the first case and \(R_c=2\tanh t\) in the second. At the other end of a long interval let \(P(T)=p_e\) be a small prescribed number for now. The unique small solution satisfies
\[
 \begin{aligned}
 |\Gamma(t)|&\lesssim |z|e^{-t/2},\\
 |P(t)|&\lesssim |p_e|e^{-(T-t)}+|z|^2 e^{-t},\\
 |R(t)-R_c(t)|&\lesssim |p_e|e^{-(T-t)}
                 +|z|e^{-t/2}+|R_i-R_c(0)| e^{-2t}.
 \end{aligned} \tag{7}
\]
In case 2 the last initial difference is zero. The constants and smallness requirements are independent of \(\gamma\). This follows from exactly the weighted and unweighted kernel estimates in [the central boundary problem](FIXED_K_TAIL.md#the-central-boundary-problem), with exponential rate parameter one. To specify the uniformity, the scalar propagators use \(e^{-2t},e^t\) or \(\cosh^{-2} t,\cosh t\). The mode propagator at \(R_c\) has bound \(C e^{-(t-s)/2}\) forward since \(M(R_c,0,0)-M_+=O(e^{-2t})\) with a uniform constant. All nonlinear remainders have the same bounds there as in the cited contraction, uniformly by (5)–(6). A small initial difference in \(R\) can equivalently be included in the reference scalar orbit solving \(R'=2-R^2/2\), changing it by \(O(|R_i-2|e^{-2t})\). The same proofs hold on small complex neighborhoods, including length changes
\[
 T=T_0+\gamma v_0,\qquad |v_0|\le c
\]
about a real length, with the real interval rescaled linearly as in the cited proof. The imaginary part of \(\omega t/\gamma\) then stays bounded. Cauchy estimates apply in all the prescribed data and in \(v_0\). Derivative estimates for the length throughout this section use precisely this scaled change.

We explain the transfer limits carefully since \(\omega/\gamma\) tends to infinity. At the incoming end let the reference trajectory have the same initial \(R_i,\Gamma(0)\) and remain small relative to \(R_c,0,0\) on the positive half-line. It exists uniquely by the contraction with the backward \(P\) integral taken from infinity. Write \(P_s^\gamma(R_i,\Gamma(0))\) for its initial \(P\) near \(E_+\) in case 1. At the outgoing end use the trajectory on negative time with \(\Gamma=0\), limiting to \(E_+\) at negative infinity and having \(P(0)=p_e\). It is given by the same contraction on the negative half-line, integrating the stable \(R-2\) equation from negative infinity. At \(p_e=P_e^0\) it is exactly the affine end (4) directed outwards and shifted to the cut. Its \(R(0)\), denoted \(R_{\rm out}^\gamma(p_e)\), has uniformly bounded derivative by contraction.

On fixed time intervals at the two ends, the finite solution approaches these reference trajectories as \(T\to\infty\), uniformly for small \(\gamma\) and all small prescribed data. One direct proof is to compare the fixed point iterates, starting from the reference scalar orbit \(R_c\) with \(P=\Gamma=0\). At each fixed iteration the kernel tails beyond a large time distance have exponentially small integral uniformly in \(\gamma\). On any bounded range of time differences the two end kernels agree, or converge uniformly to each other. At the outgoing end the replacement \(R_c\to2\) in the mode propagator costs \(o(1)\) for bounded time differences by variation of constants and the uniform bounds after rotation. The forward initial contributions vanish there. At the incoming end the backward terminal contribution vanishes. Thus comparison of each fixed iteration gives the two convergences, and the uniform contraction bound passes them to the solutions. In particular
\[
 P(0)=P_s^\gamma(R_i,\Gamma(0))+o(1)\quad\text{in case 1},\qquad
 R(T)=R_{\rm out}^\gamma(p_e)+o(1)\quad\text{in both cases}. \tag{8}
\]
All such errors tend to zero with first derivatives by the uniform holomorphic bounds and the real difference quotient argument of [FIXED_K_TAIL.md](FIXED_K_TAIL.md#derivative-control).

### Phase transfer and the actual terminal condition

Let \(D_i,D_e\) be the incoming and outgoing rotation transfer matrices given by the propagator limits of [the rotating transfer proof](FIXED_K_TAIL.md#the-two-finite-ends-and-the-rotating-transfer). Use the just-defined half-line trajectories, \(S_\gamma\), decay \(e^{-t/2}\) and rotation frequency \(\omega/\gamma\). In particular \(D_i\) depends on the initial \(R_i,z,\theta\) and \(D_e\) on \(p_e\), and both can depend on \(\gamma\). Their norms, inverse norms and derivatives in the prescribed data are bounded uniformly. Both determinants are positive. Indeed the integrals of the respective perturbations of \(M_+\) past a distance \(H\) from the corresponding end are \(O(e^{-H/2})\) by (7) on the half-lines. Conjugating away the rotation and scalar decay gives the bounds and the limits, including on the complex data neighborhoods for derivatives. The middle of the finite interval has the same tail bound. Splitting at distance \(H\) from each end and using the comparison of the two finite pieces just proved yields
\[
 e^{T/2}\Gamma(T)/z
   =D_e\,\operatorname{Rot}_{\omega T/\gamma}D_i e_\theta+o(1) . \tag{9}
\]
The expression extends at \(z=0\) by the homogeneous matrix equation. The error is uniform with first derivatives, including in the scaled length change. For this last assertion, the whole scaled transfer and its inverse are uniformly bounded on the complex neighborhoods by the integrable perturbation estimate. Thus uniform convergence on real sets gives derivative convergence even with the rapidly varying rotation at the real base length.

Fix the terminal angle integer \(k\) relative to the initial \(e_\theta\). First impose the signed radius and \(P\) conditions of (3),
\[
 z_e=(-1)^k z\,|\Gamma(T)/z|_\Omega,\qquad
 p_e=P_e(R(T),z_e). \tag{10}
\]
There is a unique nearby solution for \(p_e\), and \(p_e=P_e^0+o(1)\) with first derivatives. Indeed \(z_e=O(e^{-T/2})\) with first derivatives by (9). In the second equation the derivative in \(p_e\) of the right side has modulus less than \(1/2\), by the uniform derivative bound of (8) and the small derivative of \(P_e\) from (3), choosing \(B\) large. At \(p_e=P_e^0\) the residual tends to zero by (8). This is a contraction of a small fixed closed interval about \(P_e^0\), contained in the domain of the graph. The derivative assertion follows by implicit differentiation of (8)–(10). These calculations apply to real parameters, with \(z_e\) smooth through \(z=0\) since the scaled divided vector is bounded away from zero.

The remaining phase condition, for the chosen lift of \(\theta\), has the form
\[
 \frac{\omega T}{\gamma}+\theta+\frac{\Omega B}{\gamma}
           +\psi_\gamma(R_i,z,\theta)+o(1)=k\pi . \tag{11}
\]
In this formula the correction \(\psi_\gamma\) is bounded with bounded first derivatives, is \(2\pi\)-periodic in \(\theta\), and is independent of \(T\). The error again tends to zero with first derivatives, including in \(v_0\). To verify it, apply the lifted angle change from \(D_e^{-1}\) to both sides of the angle equality at the cut, as in [the fixed-\(K\) proof](FIXED_K_TAIL.md#4-phase-and-scale-at-the-outer-axis), using \(p_e=P_e^0\) in this matrix. In the angle of the transformed vector use ordinary clockwise polar coordinates. By (9), its left side is the rotation angle plus the angle of \(D_i e_\theta\), while the right side is the transformed angle of (3) plus \(k\pi\). Subtracting the large prescribed angular terms leaves bounded corrections. More explicitly, on passing to the \(S_\gamma\) coordinates and subtracting the free rotation, the total change of angle is bounded by a constant times \(\int_0^T |M-M_+|\,dt=O(1)\). Thus the integer error of any lifts with the indicated conventions stays bounded. The incoming lift is fixed by the half-line rotation limit from the given initial value. The terminal lift uses the cut value at \(R_e^0,0\). The small transfer error in (9) gives a uniquely small angular error modulo \(2\pi\), and the integer adjustment is constant for connected ranges of large lengths and small initial data, by continuity. This proves (11) with the claimed control. In particular the derivative of its left side in \(v_0\) is \(\omega+o(1)>0\).

The integer records the endpoint angle of the propagated vector divided by \(z\). Equality in (11) means exact equality of the lifted angles in (3), (9) after the stated corrections. On an affine shot \(z=0\) this matches the regular terminal mode line, by differentiation of the regular axis surface exactly as in [the affine mode test](TAIL_STABILIZATION.md#a-phase-test-valid-on-the-affine-locus).

## 4. One long side

Fix a point of (2) other than \(D\) at the left axis, and cut the inward left shot at a large fixed time \(B_i\). By [the initial-value limit](NEAR_EXTREMAL_LIMIT.md#the-limit-and-its-regularity-in-the-axis-parameters) and \(q_*(t)\asymp e^t\) for large \(t\), the state is arbitrarily close to \(E_+\) if \(B_i\) is large and then \(\gamma\) small. This holds on a fixed neighborhood of the chosen point, with positive \(q\) up to the cut. Denote the cut values by \(R_i,P_i,\Gamma_i\), and use
\[
 z=\lambda_i|\widehat\Gamma(B_i)|_\Omega,\qquad
 \theta=\Omega B_i/\gamma+\phi_1+o_{C^1}(1)
\]
from the inward divided vector, so that \(\Gamma_i=z e_\theta\). In particular the derivatives of all these data in \(\mu,\nu\) are bounded, including at \(z=0\).

Use case 1 of Section 3 to join this shot to a right end near \(D\). Take \(k=n+1\) in (11). Indeed the angle of the divided mode starts at zero, approaches the terminal \(k\pi\) from below, and crosses every intermediate multiple of \(\pi\) positively by (6). The initial and terminal directions follow from the axis relation \(3Q_x W+10G_{xx}=0\), where \(W=G_{xxx}/G\), also valid for the divided solution of the linear mode equation at affine inputs. There are precisely \(k-1\) interior zeros of \(W\) or its divided mode. For each \((\mu,\nu)\) in the neighborhood the phase thus determines exactly one large \(T\),
\[
 T=\frac{\gamma(n+1)\pi}{\omega}-\frac{\Omega(B_i+B)}{\omega}
       +O(\gamma),\qquad D_{\mu,\nu}T=O(\gamma). \tag{12}
\]
The leading time tends to infinity by (1). The bounded correction in (11) brackets the root on an interval of width \(O(\gamma)\), and the positive derivative in the scaled length gives existence, uniqueness among all long times and the derivative estimate. There remains one scalar equation
\[
 P_i-P(0)=0 . \tag{13}
\]
This is exact because these four coordinates determine the whole state on the energy shell. The positive scale of \(q\) can be matched at each cut by affine rescaling of the volume coordinate. Thus the solutions of (13) give profiles, with the affine case interpreted using the divided mode. Conversely any sequence of profiles in (1) with this limit at the left end belongs to these matching equations for large indices. Indeed the right end tends to \(D\) by Section 1. On bounded inward intervals from the cuts the limiting states are as close to \(E_+\) as desired for large choices of the two cut times, and on the remaining long part this follows by deep translation. Hence the trajectory satisfies the smallness conditions of the uniqueness argument in Section 3.

### The limiting scalar equation

We claim that \(P_s^\gamma(R,\Gamma)\) converges with first derivatives near \(E_+\). Its limit is the unique small \(P\) satisfying
\[
 P+\mathcal H(u)=0,\qquad \mathcal H(u)=u\sqrt{1+2u/15}, \tag{14}
\]
where \(u=u(R,P,\Gamma)\) is determined by (5). At \(E_+\) the derivative of the left side in \(P\) is \(1+2/2=2\), so the implicit function statement holds. To prove convergence, take any convergent sequence of initial \(R,\Gamma\) in the neighborhood and pass to a convergent subsequence of the initial \(P\)'s. The half-line estimates (7), with the terminal term removed, give exponential decay to the upper state uniformly. On each bounded time interval, normalize \(q(0)=1\), so \(q\) is bounded away from zero. The same rotating oscillator and averaging proof as in [the deep-interior calculation](NEAR_EXTREMAL_LIMIT.md#4-the-deep-interior) gives \(u_*''=u_*+u_*^2/5\), with the limiting initial \(u,P\). Uniform decay implies \(u_*,u_*'\to0\) at infinity. Its conserved energy gives precisely the decaying branch \(u_*'=-\mathcal H(u_*)\) near zero, proving (14). This proves uniform convergence on smaller closed neighborhoods. The holomorphic bounds of Section 3 give convergence of derivatives there as well.

After (12) the error in the first formula (8) still tends to zero with first derivatives in the left parameters, by the bound on \(D_{\mu,\nu}T/\gamma\). Along any subsequence on which \(\Omega B_i/\gamma\) converges modulo \(2\pi\), all left cut data except the unreduced angle have \(C^1\) limits. In (5), for these data the reconstructed \(u\) is \(u_*(B_i)\), by the energy and the initial-value limits. Hence the limit of (13) is, up to a smooth nonvanishing factor,
\[
 u_*'(B_i)+\mathcal H(u_*(B_i))=0 .
\]
Indeed subtract (14) at its root and integrate its \(P\)-derivative from that root to the limiting \(P_i\). This derivative is bounded away from zero on the small neighborhood. Along the limiting incoming solution, \(u_*>-15/2\) on \([0,B_i]\) by choice of the center and shrinking its neighborhood. There
\[
 (u_*'+\mathcal H(u_*))'=
 \mathcal H'(u_*) (u_*'+\mathcal H(u_*)),\qquad
 \mathcal H'(u)=\frac{1+u/5}{\sqrt{1+2u/15}} .
\]
Thus the limiting equation is \(C_0\nu^2+\mathcal H(\mu)=0\) up to another smooth positive factor. It has nonzero gradient all along (2) away from \(D\), including at \((0,0)\). These tests are uniform in the limiting angle, since it ranges over a compact circle and the derivative in (14) stays uniformly positive.

Consequently each such point of (2) has a fixed neighborhood in which (13) gives **one regular arc** of exact profiles for all sufficiently late indices. More precisely, choose local coordinates tangential and transverse to (2) there. On a sufficiently small rectangle the residual is strictly monotone in the transverse coordinate and has opposite signs on its two opposite transverse faces. This follows from the limiting equation and \(C^1\) convergence, or by taking a subsequence of the cut phase if any of these strict estimates fail. The exact arc projects onto the tangential interval and converges to the corresponding segment of (2). At \((0,0)\), \(\lambda_i\to(\Omega^4/2)\nu\) in \(C^1\), so there is precisely one transverse affine intersection. The point lies on the additional sheet and is the order-\(n\) resonance by the divided-mode test. Conversely any such resonance satisfies that test. The remaining points of the arc are non-affine. The same implicit arguments allow \(K\) as a free local parameter at each fixed positive \(\gamma\), since all the finite-time equations, axis maps and lifted angles are smooth there.

Every sequence converging to a specified point of (2) away from \(D\) in this case lies, for large indices, in the component of the resonance near \((0,0)\). Indeed choose a compact path in the oval avoiding \(D\) from that point to \((0,0)\). Cover it by finitely many of the chart neighborhoods just constructed, with a chain of overlaps along the path. At a common limiting point choose exact profiles from one arc converging to that point. Their other limiting end is \(D\), so the completeness just proved puts these profiles in the neighboring arc as well, irrespective of the cut times chosen there. The same argument works after reflection. The two affine resonances belong to one component by [fixed-level continuation](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant).

## 5. Two long sides

Suppose both limiting ends are \(D\). Use the deep upward crossing of \(R=0\), call its time zero, normalize \(q=1\) there, and use outward time on both sides. Such profiles cannot be affine, since a strict interior minimum of \(Q\) with two simple endpoint zeros and positive interior would require at least three zeros of \(Q_x\), impossible for an affine \(G\) and cubic \(Q\). Use
\[
 \Gamma_R(0)=z e_\theta,\qquad \Gamma_L(0)=z e_{-\theta},\qquad z>0.
\]
Here \(z\to0\) by the deep limit, including (10) of [the limit calculation](NEAR_EXTREMAL_LIMIT.md). Both lengths \(T_R,T_L\) from the crossing to the fixed cuts tend to infinity. These data are in case 2 of Section 3 on each wing. In fact on fixed central intervals this follows from the translated limit at the crossing. At times tending to infinity from the crossing and both axes, \(R\) tends to 2 in the outward direction, since any further hyperbolic tangent translate or negative limiting state would require another deep crossing. At fixed distances from the terminal cuts it follows from the limiting \(D\) trajectory and large \(B\). Thus the entire wings lie in the uniqueness neighborhoods for (7).

We have the two end equations (11) and the remaining exact condition
\[
 P_R(0)+P_L(0)=0 . \tag{15}
\]
Reversal and the coordinates (5) show that this matches the full state at the crossing. As in [the zero count on two wings](FIXED_K_TAIL.md#5-the-two-sided-matching-equations), \(k_R+k_L=n+1\) since the starting angles are opposite and the final angles approach the multiples of \(\pi\) from below, with any central zero counted once. We prove that **the angle \(\theta\) is a regular local coordinate** on every such fiber for all sufficiently late indices.

### The scalar size estimate

For a single wing with starting angle \(\eta\), including the solution (10) for \(p_e\), we have
\[
 P(0)=-A e^{-T}+z^2 I_\gamma(\eta)+o(e^{-T}+z^2),\qquad
 A>0,\qquad 0<c\le I_\gamma(\eta)\le C . \tag{16}
\]
We give the required uniform estimates. Put \(q(0)=1\), so that
\[
 q(t)=\cosh t\exp\left(\tfrac12\int_0^t (R-R_c)\right),\qquad
 P(0)=p_e/q(T)+\int_0^T Z/q .
\]
Let \(\Phi_c^\gamma\) be the fundamental matrix for \(M(R_c,0,0)\) starting at the identity. Let \(V_c^\gamma(t,\eta)\) be the derivative of \(V\) at \((R_c,0,0)\) with variation \((0,0,\Phi_c^\gamma(t)e_\eta)\). Define
\[
 I_\gamma(\eta)=3\int_0^\infty (V_c^\gamma(t,\eta))^2/\cosh t\,dt .
\]
The bound on the propagator gives the upper bound and uniform bounds on angle derivatives. For the lower bound it suffices to integrate over \([0,1]\). There
\[
 V_c^\gamma=-(\Phi_c^\gamma e_\eta)_2/\Omega^2+O(\gamma)
\]
by (5). In \(S_\gamma\) coordinates the vector \(\Phi_c^\gamma e_\eta\), after removing the free rotation at frequency \(\omega/\gamma\), has uniformly bounded norm and derivative, and its norm is bounded away from zero. This follows from the uniform bound on \(M-M_+\) there and the corresponding inverse estimate. The integral of its squared rotating second component with the positive weight \(1/\cosh t\) therefore has a positive lower bound. Indeed expanding the square gives half the squared norm plus sine and cosine terms with uniformly Lipschitz coefficients at twice the frequency. Their integrals are \(O(\gamma)\) by integration by parts, and \(S_\gamma\to\operatorname{diag}(1,\Omega)\). This proves the claim on \(I_\gamma\).

On a fixed central interval \([0,H]\), (7) gives \(P=O_H(e^{-T}+z^2)\) and
\(V=z V_c^\gamma+o_H(z)+O_H(e^{-T}+z^2)\).
For the latter use the uniform perturbation bound for the equation of \(\Gamma/z\) on that interval and the fact that \(V\) vanishes on \(P=\Gamma=0\) for all \(R\). Thus the contribution there is \(z^2\) times the truncated \(I_\gamma\), up to \(o_H(e^{-T}+z^2)\). On \([H,T-H]\) we have
\[
 |Z/q|\lesssim e^{-2T+t}+z^2 e^{-2t}
\]
by (7), giving an omitted term \(O(e^{-H}(e^{-T}+z^2))\). At bounded times \(\sigma=t-T\le0\) the terminal state tends to the limiting outgoing end orbit
\[
 R_{\rm out}(\sigma)=-2q_D'(B-\sigma)/q_D(B-\sigma),\quad
 P_{\rm out}(\sigma)=-u_D'(B-\sigma),\quad \Gamma=0 .
\]
Indeed this follows from the end comparison of Section 3 and \(p_e=P_e^0+o(1)\). There \(Z\to0\) by (5)–(6). Also
\[
 e^{-T}q(T)\longrightarrow \tfrac12
 \exp\left(\tfrac12\int_{-\infty}^0(R_{\rm out}(\sigma)-2)\,d\sigma\right)>0
\]
by (7) since \(z\to0\). The integral on \([T-H,T]\) is thus \(o_H(e^{-T})\) and the term \(p_e/q(T)\) gives the negative coefficient \(-A\) in (16), since \(P_{\rm out}(0)<0\). Taking \(H\to\infty\) proves the estimate.

Use the local parameters \(z=\epsilon Z_0,\ T=T_0+\gamma v_0\), with \(\epsilon\to0,\ T_0\to\infty\) and bounded \(Z_0,v_0,\eta\). Then the error in (16) divided by \(e^{-T_0}+\epsilon^2\) tends to zero also in first derivatives in these three parameters. Indeed on uniform small complex neighborhoods the weighted estimate (7) bounds \(P(0)/(e^{-T_0}+\epsilon^2)\) before imposing (10). This remains true after imposing it. The norm in (10) can be taken on the scaled vector of (9) with the scalar \(e^{-T/2}\) factored out. The scaled vector has bounded derivatives and its squared norm is bounded away from zero for real data, so a local holomorphic square root is available on uniform neighborhoods. The end graph and (10) then have uniformly bounded holomorphic extensions by the strict contraction there, shrinking the neighborhoods if needed. The other terms in the normalized (16) are bounded there as well. Cauchy bounds on second derivatives and real differences give the asserted derivative control.

### Local coordinates

At any sequence of actual solutions, (15)–(16) show
\[
 z^2\asymp e^{-T_R}+e^{-T_L}.
\]
For each such solution use its two times as reference times \(T_i^0\), \(i=L,R\), and use \(\epsilon=e^{-\min(T_L^0,T_R^0)/2}\). Write \(z=\epsilon Z_0\) and \(T_i=T_i^0+\gamma v_i\). Then \(Z_0\) is bounded above and away from zero. Keeping the local choices of the two integers, solve (11) on each wing for \(v_i\) by its derivative \(\omega+o(1)\). The derivatives of \(v_i\) in \(Z_0\) are \(O(\epsilon)\) by the bounded derivatives in \(z\). After this substitution the derivative of the left side of (15) divided by \(\epsilon^2\), taken in \(Z_0\), is
\[
 2Z_0[I_\gamma(\theta)+I_\gamma(-\theta)]+o(1)>0 .
\]
Indeed each exponential divided by \(\epsilon^2\) is bounded and its new derivative is \(O(\gamma\epsilon)\), and the remainder estimate holds separately on each wing. Thus (15) solves for \(Z_0\). This proves the regular coordinate assertion, with \(K\) again an additional free local parameter at fixed positive \(\gamma\). The inverse coordinate is smooth since the central crossing is transverse. The argument uses no bound on the ratio of the two lengths.

## 6. Excluding additional components and varying the level

We finish first along any sequence (1). By Sections 4 and 5, every point of the compact order-\(n\) fiber is regular for large indices, and has a smooth chart also allowing variation of \(K\). Otherwise extract the limiting axis pairs at a sequence of exceptions and apply the corresponding local proof. These are charts in the smooth profile topology. The constructions integrate regular germs and ordinary differential equations on finite pieces, followed by positive volume rescaling. Their inverses evaluate the axis data or the state at the selected transverse crossing. For each fixed regular profile these operations depend smoothly on its finite-dimensional shooting data, also in the regular end germs. Thus the charts have smooth overlap maps.

Suppose an additional connected component existed along a subsequence. By Section 4 both its limiting ends must be \(D\), uniformly over all choices of points on this component. Its deep crossing exists, is unique in the deep region and varies continuously. More explicitly, choose a large constant \(H\) so that any crossing with distances at least \(H\) from both ends is upward for all sufficiently late indices. If this failed for every \(H\), a sequence of counterexamples would contradict the translated limits. The selected crossings have both distances tending uniformly to infinity by the two-\(D\) alternative and uniqueness. They are therefore selected continuously by the fixed cutoff \(H\) and transversality.

This additional component is compact by [fixed-order compactness](COMPACTNESS.md) and disjoint from both affine resonances. On it the center angle of Section 5 has a continuous **real** lift. In fact choose a fixed terminal angle for the right wing at the right axis, either zero or \(\pi\) according to the sign of the nonzero axis \(G_{xx}\), constant on the component. Transport the angle backwards to the center by the mode equation. The direction extends continuously at the axis by the regular germ, and is nonvanishing in the interior. This lift is continuous under variation of profiles by continuous dependence, and is a regular local coordinate at every point by Section 5. That is impossible at its maximum on the compact component. Hence no additional component exists. A compact connected one-dimensional manifold without boundary is a circle, proving the assertion in (1).

If the fiber theorem or the regularity away from the maximum failed arbitrarily near \(K_*\), take a sequence of offending levels tending to \(K_*\). The corresponding orders must tend to infinity. After subselection \(n\gamma\) is bounded, covered by [the bounded-deficit theorem](BOUNDED_DEFICIT.md), or tends to infinity, just proved. Thus both assertions hold for all \(K\) sufficiently near \(K_*\). Take \(K_0\) in this region, avoiding the countably many levels \(M_n,K_n\) and so close to \(K_*\) that every represented order is in the large-order range of [the uniform window](PHASE_COORDINATES.md). More precisely take \(M_j<K_0<K_{j+1}\) at a sufficiently large \(j\), possible by [the high-order gaps](HIGH_ORDERS.md) since \(\log(K_{j+1}/K_j)\asymp j^{-5}\) and \(\log(M_j/K_j)=O(j^{-9})\). Then \(K_0<K_n\) for each represented order. For each order the top is a disk or a smaller subdisk of that chart by strict concavity. Any remaining closed band down to \(K_0\) is compact by [compactness with a positive cutoff](COMPACTNESS.md) and has \(K\) a regular coordinate. The invariant gradient flow construction in [the bounded strip proof](BOUNDED_DEFICIT.md#5-the-complete-family-on-a-bounded-strip) attaches an equivariant product collar. This proves the disk and reflection statements. At each level the number and placement of affine intersections follow from the resonance comparison, with the two complementary sides distinguished by the sign of \(W\) when there are two intersections. Every represented disk meets the affine family. From each non-affine point a path in this disk to the first such intersection shows that its component in the non-affine space has that point of the affine family in its closure. The deletion and reflection list follows as in [the top chart](HIGH_ORDERS.md#deleting-resonances-and-taking-reflection).
