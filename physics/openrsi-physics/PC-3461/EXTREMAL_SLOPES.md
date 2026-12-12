# Prescribing the slope ratio near the upper AdS bound

Use [the near-extremal theorem](NEAR_EXTREMAL.md) and [its limiting equations](NEAR_EXTREMAL_LIMIT.md), with their notation. On an order-\(n\) circle, keeping the axes ordered and including any affine resonances, let
\[
 \mathfrak r=\log(k_R/k_L),\qquad a_n=\pi(n+1)\gamma/\omega .
\]
Here \(k_R,k_L\) are the positive inward slopes. Sections 1–4 treat the long regime. [Section 5](#5-all-orders-sufficiently-near-the-upper-bound) gives the full two-extrema and counting result throughout a uniform near-extremal strip. [Section 6](#6-varying-k-at-a-prescribed-ratio) gives strict monotonicity of the maximum ratio and the fixed-ratio arc theorem on arbitrary positive cutoffs at large order.

First consider the regime
\[
        \gamma\longrightarrow0,\qquad n\gamma\longrightarrow\infty. \tag{1}
\]
Equivalently \(K\uparrow K_*\) and the ratio of the order to the first feasible order tends to infinity.

**Theorem.** In (1), for all sufficiently late indices \(\mathfrak r\) has exactly two critical points, its nondegenerate maximum and minimum. Their values are \(\pm r_{\max}\), with
\[
           \boxed{\displaystyle r_{\max}=a_n-\log16+o(1).} \tag{2}
\]
There are exactly two ordered profiles at each \(|\mathfrak r|<r_{\max}\), one at each extremal ratio and none outside. If \(r_{\rm aff}>0\) is the positive affine resonance ratio then \(r_{\rm aff}=r_{\max}+o(1)\). At \(|\mathfrak r|<r_{\rm aff}\) the two profiles are non-affine, one on each sign side of \(W(-1)\). At any ratio the non-affine count is obtained by deleting the one affine point precisely when \(|\mathfrak r|=r_{\rm aff}\). In particular, the theorem does not require that \(r_{\rm aff}\) and \(r_{\max}\) differ.

The [symbolic companion](verify_near_extremal.py) checks the limiting derivative and rotation averages. The thresholds in (1) can be taken jointly. Namely there are \(\gamma_0>0,\ M<\infty\) for the critical point and counting assertions whenever \(0<\gamma<\gamma_0,\ n\gamma>M\). This follows by contradiction using a sequence as in (1). We give the proof with sequences to include arbitrary relative rates.

## 1. One long side

Use the [one-sided chart](NEAR_EXTREMAL.md#4-one-long-side), taking the limiting left axis on the oval away from \(D\), and define
\[
 b=\sqrt{1+2\mu/15},\quad
 0<b\le1,\qquad C_0\nu^2=(15/2)b(1-b^2).
\]
Then on this whole open oval the limiting slope offset is
\[
        \mathfrak r-a_n\longrightarrow
              \log\frac{b(1+b)^2}{64}. \tag{3}
\]
The convergence holds locally in \(C^2\) in the tangential coordinates of the exact arcs, including at the affine limit \(b=1\).

To verify (3), let \(T\) be the time between the fixed cuts \(B_i,B\) in scaled time, so \(T+B_i+B=a_n+o(1)\) by (12) of the near-extremal proof. Write \(q_i,q_e\) for the two values at the cuts, each in its own inward unit-slope normalization. Then
\[
  \mathfrak r=\log(q_i/q_e)+T+\tfrac12\int_0^T(R-2)\,dt .
\]
In fact matching uses the factor by which \(q\) must be rescaled, and this rescales the slope by the same factor. Now the integral has a limit given by the sum of the integrals on the two half-lines. Its middle is uniformly negligible by [the long interval estimates](NEAR_EXTREMAL.md#3-uniform-estimates-through-a-long-interval). On each fixed segment measured from either end use [the limiting equations](NEAR_EXTREMAL_LIMIT.md#the-limit-and-its-regularity-in-the-axis-parameters) at the corresponding axis. On the incoming side this gives
\[
 \log q_i+\tfrac12\int_0^\infty(R_{\rm in}-2)
    \ \longrightarrow\ B_i+\log q_\infty,\qquad
 q_\infty=\lim_{t\to\infty} e^{-t}q_*(t)
\]
where \(R_{\rm in}\) is taken from the cut onwards on the limiting trajectory. On the outgoing side, \(q_D(t)\sim4e^{-t}\) gives the contribution \(B-\log4\), including \(-\log q_e\). Thus the limit is \(\log(q_\infty/4)\).

For \(b<1\) use \(b=\tanh(t_0/2)\) in the pulse \(u_*\) of [the oval calculation](NEAR_EXTREMAL_LIMIT.md#3-bounding-the-actual-axis-data). Writing \(v=u_*'\), we have \(v>0\), \(v\sim30e^{-t_0}e^{-t}\), and
\[
       q_*(t)=\tfrac12 v(0)v(t)\int_0^t v(s)^{-2}\,ds .
\]
Therefore \(q_\infty=v(0)/(120e^{-t_0})=b(1+b)^2/16\). At \(b=1\), \(q_*=\frac12\sinh t\) gives the same value. This proves (3).

For derivative control, the [end estimates](NEAR_EXTREMAL_LIMIT.md#the-transported-mode-at-a-fixed-positive-time) and [long interval estimates](NEAR_EXTREMAL.md#3-uniform-estimates-through-a-long-interval) give uniform bounds on fixed small complex neighborhoods in the local parameters, using the bounded change \(T=T^0+\gamma v_0\). In the angle equations subtract the large constant angle first. One uses the nonzero scaled divided vector and local analytic angle functions, so those equations also have bounded local extensions there. The scalar equations used to solve for \(p_e,v_0\) and the transverse axis coordinate all have derivatives bounded away from zero in the solved variables by Sections 3–4 of [the near-extremal proof](NEAR_EXTREMAL.md). Thus, by the same implicit function argument on smaller neighborhoods, the profiles and the offset formula have bounded analytic extensions in a uniform complex neighborhood of the tangential coordinate. For the integral term use the integrable weights of (7) there. Consequently real convergence implies convergence through two derivatives by Cauchy estimates and differences.

The limit (3) is strictly monotone on each open half of the punctured oval, since \(b\) is a local coordinate away from \(b=1\). At that remaining point
\[
      b=1-C_0\nu^2/15+O(\nu^4)
\]
and the limiting second derivative of (3) in \(\nu\) is \(-4C_0/15<0\). There is exactly one nearby maximum on the exact arc for all sufficiently late indices, tending to this point. By reflection the opposite one-sided region has its unique nearby minimum. It remains essential to rule out critical points tending to the puncture from **both** ends.

## 2. Averaging with uniform errors in the two-wing problem

At the deep crossing take one outward wing of [the two-sided proof](NEAR_EXTREMAL.md#5-two-long-sides), with initial angle \(\eta\), radius \(z\), and time \(T\) to the cut. In this section first keep \(P(T)=p_e\) a small prescribed value. Use \(R_c=2\tanh t\) and the rotation conjugacy \(S_\gamma\) in [equation (6) of the near-extremal proof](NEAR_EXTREMAL.md#3-uniform-estimates-through-a-long-interval). Set
\[
     \Gamma=S_\gamma\operatorname{Rot}_{\tau}Y,\qquad
     \tau=\omega t/\gamma,\qquad \xi=\operatorname{Rot}_{\tau}Y,
     \qquad \beta=3/\Omega^2 .
\]
The new vector \(Y\) is slowly varying. In complex estimates \(|Y|^2\) in analytic equations means \(Y_1^2+Y_2^2\), and norms in bounds use moduli.

Let \(\mathcal U(s)\) be the small solution of \(2u+2u^2/5=s\). Put \(D=\mathcal U(RP-\beta|Y|^2)\). The averaged problem we use is
\[
 \begin{aligned}
 R'&=2-R^2/2+\tfrac45 D,\qquad
 P'=RP/2-\tfrac\beta2 |Y|^2,\qquad Y'=-RY/4,\\
 R(0)&=0,\qquad P(T)=p_e,\qquad
 Y(0)=z(\cos\eta,-\sin\eta).
 \end{aligned} \tag{4}
\]
The scalar variables of this problem are independent of \(\eta\), and \(Y\) retains its initial direction up to a positive factor for real data.

We give the uniform estimates comparing the true and averaged problems. Put \(z=\epsilon Z_0\), with \(\epsilon>0\) sufficiently small and \(Z_0\) bounded, and take \(|p_e|\le\delta\) with \(\delta\) sufficiently small. Let \(\epsilon\le\delta\), and put
\[
 E=e^{-(T-t)},\qquad F=e^{-t/2},\qquad
 h_R=\delta E+\epsilon F,\quad h_P=\delta E+\epsilon^2 F^2,\quad
 h_Y=\epsilon F .
\]
Use subscripts \({\rm av}\) for (4). Uniformly for large \(T\),
\[
 \begin{aligned}
 |R-R_{\rm av}|&\lesssim\gamma h_R,\qquad
 |P-P_{\rm av}|\lesssim\gamma h_P,\qquad
 |Y-Y_{\rm av}|\lesssim\gamma h_Y .
 \end{aligned} \tag{5}
\]
These bounds also hold on uniform small complex neighborhoods of the prescribed data \(Z_0,\eta,p_e\), and \(v_0\) with \(T=T_0+\gamma v_0\), using the weights at the real base interval. The bound for \(Y\) after division by \(Z_0\) extends through \(Z_0=0\).

Indeed by (5)–(7) of [the near-extremal proof](NEAR_EXTREMAL.md#3-uniform-estimates-through-a-long-interval), the true \(R-R_c,P,Y\) have bounds \(O(h_R),O(h_P),O(h_Y)\). In the rotating coordinates the true equations are (4) with the following additions to the respective right sides:
\[
 \begin{aligned}
 &-2\xi_1/\Omega^2+O(\gamma)(|P|+|Y|),\\
 &-\beta(\xi_2^2-|Y|^2/2)+O(\gamma)(|P|^2+|Y|^2),\\
 &(R-2)\operatorname{Rot}_{-\tau}
        \operatorname{diag}(5/4,-5/4)\operatorname{Rot}_{\tau}Y
       +O(\gamma)(|R-2|+|P|+|Y|)|Y|.
 \end{aligned} \tag{6}
\]
The initial vector differs from that of (4) by \(O(\gamma |z|)\). For (6), at \(\gamma=0\) in the coordinate map we have \(g=\xi_1,\ w=\Omega\xi_2\), \(u=D,\ f=2D/5-\xi_1/\Omega^2,\ V=-\xi_2/\Omega\). Here the notation means the limiting state map with \(\tau\) viewed as a separate angle. This gives the first two rows including the uniform Taylor errors by analyticity. For the last row, after subtraction of \(M_+\) the leading coefficient is \((R-2)\operatorname{diag}(1,-3/2)\). Conjugation by the limiting diagonal \(S_\gamma\) leaves this diagonal unchanged. Its scalar part is \(-(R-2)I/4\), which combines with \(-I/2\) to give \(-RI/4\). The remaining errors obey the displayed bound by the uniform matrix estimate. In particular
\[
       |Y'|\lesssim h_Y,\qquad |R'|\lesssim e^{-2t}+h_R .
\]
These statements and the expansions are valid also on the specified complex neighborhoods, since the imaginary part of \(\tau\) stays bounded.

Use the integral equations with linear parts \(-R_c(R-R_c),R_c P/2,-R_c Y/4\) and the specified boundary data. Their kernels are bounded by a constant times \(e^{-2(t-s)},e^{-(s-t)},e^{-(t-s)/2}\) in the respective directions. Applying these kernels to the explicit oscillatory terms of (6) gives \(O(\gamma h_R),O(\gamma h_P),O(\gamma h_Y)\), respectively. In detail, each term is a sum of nonzero harmonics of \(\tau\) of order one or two. Integrate by parts using their primitives, gaining \(\gamma\) and retaining bounded harmonics. The first two coefficients and their derivatives are bounded by \(C h_Y\) and \(C h_Y^2\), respectively, before including the kernels. The kernel derivatives have the same exponential bounds, and both endpoint terms and integrals give the asserted weights. For the last equation the coefficient and its derivative are bounded by \(C(e^{-2s}+h_R(s))h_Y(s)\). The extra factor is integrable uniformly, so convolution with the forward kernel of rate \(1/2\) gives the required estimate, including at the endpoints. The explicit \(O(\gamma)\) terms in (6) satisfy the bounds directly. In the second row use that the backward convolution of \(h_P^2+h_Y^2\) is \(O(h_P)\). For complex lengths the same integration by parts applies along the rescaled straight segment as in the long boundary problem.

For completeness, the integral operator for (4) is contractive for comparisons in these weights. On any fixed ball in the three weighted sup norms the nonlinear estimates in the equations for \(R-R_c,P,Y\) give, for two inputs with weighted differences \(d_R,d_P,d_Y\), the output bounds
\[
 C\big(\delta d_R+d_P+\delta d_Y\big),\qquad
 C\big(\delta d_R+\delta d_P+d_Y\big),\qquad
 C\delta\big(d_R+d_Y\big).
\]
For example the derivative of \(D\) in \(R\) is \(O(h_P)\), in \(P\) bounded, and in \(Y\) of order \(h_Y\). In the second row the product \(h_R h_P\) has backward convolution bounded by \(C\delta h_P\), by the bounded ratio of the backward kernel times \(h_P(s)/h_P(t)\) and the \(O(\delta)\) integral of \(h_R\). The last row uses the same integral with the rate-\(1/2\) kernel. Thus the norm with factors \(1,D_0,D_0^2\) contracts by choosing \(D_0\) large then \(\delta\) small. The averaged solution exists with the same weights by the [long interval contraction](FIXED_K_TAIL.md#the-central-boundary-problem), whose remainder estimates also apply to (4) with scalar rate one. Choose the fixed comparison ball large enough for both solutions, using (7) of the near-extremal proof for the true one. The integral errors just proved then give (5). The estimates are holomorphic on fixed small parameter neighborhoods by the same contractions. Since both vectors vanish at \(Z_0=0\), Cauchy estimates give the divided bound as well.

## 3. First derivatives of the matching data

Write
\[
 J_T=\tfrac12\int_0^T(R-R_c),\qquad
 A_T=e^{T/2}|\Gamma(T)/z|_\Omega .
\]
Throughout this section \(D_*\) denotes either \(\partial_\eta\) or \(\partial_{v_0}\). In the joint limit \(T_0\to\infty,\ \gamma\to0,\ \epsilon\to0\), with \(Z_0,v_0,\eta\) bounded, the prescribed-\(p_e\) problem satisfies
\[
 \begin{aligned}
 |D_* P(0)|&\lesssim\gamma(e^{-T_0}+\epsilon^2),&
 |D_* A_T|&\lesssim\gamma,\\
 D_* R(T)&=o(\gamma),&
 D_* J_T&=o(\gamma).
 \end{aligned} \tag{7}
\]
The same bounds hold when \(p_e\) is solved by the terminal radius and scalar test (10) of [the near-extremal proof](NEAR_EXTREMAL.md#phase-transfer-and-the-actual-terminal-condition).

To prove the prescribed-data estimates, (5) gives \(O(\gamma)\) errors for the four quantities, dividing \(P(0)\) first by \(e^{-T_0}+\epsilon^2\). For \(A_T\), use \(S_\gamma=\operatorname{diag}(1,\Omega)+O(\gamma)\) and (5) after division. More precisely,
\[
 e^{T/2}\Gamma(T)/z =
  b_T e_{\omega T/\gamma+\eta} + O(\gamma),\qquad
 b_T=e^{T/2}\exp\left(-\tfrac14\int_0^T R_{\rm av}\right) . \tag{8}
\]
Here \(e_\alpha=(\cos\alpha,-\Omega\sin\alpha)\) and \(b_T\) is positive and bounded above and away from zero, by the integrable bounds on \(R_{\rm av}-R_c\). In particular \(A_T=b_T+O(\gamma)\). All errors have the same bounds with first derivatives by the uniform complex estimates, using a local analytic square root of the squared scaled norm for \(A_T\).

The averaged comparison quantities are independent of \(\eta\). Their derivatives in \(v_0\) are \(O(\gamma)\) after the indicated normalization. In fact the averaged equations have no rapid rotation, so the same holomorphic bounds for the comparison quantities hold for lengths \(T=T_0+u_0\) with \(|u_0|\) in a fixed small disk, independent of \(\gamma\). This proves the first two estimates in (7), and the last two with \(O(\gamma)\).

For the improvement to \(o(\gamma)\), first apply the \(O(\gamma)\) bounds for \(D_*R(T),D_*J_T\) on a fixed small disk in \(z\), taking a small **fixed** \(\epsilon\) for Section 2. Cauchy estimates give \(O(\gamma |z|)\) for the difference from the same derivatives at \(z=0\). At zero the scalar equations for \(R,P\) alone have no angle dependence, no rapidly rotating terms and depend analytically on the small \(\gamma\) up to zero. The terminal \(R(T)\) and \(J_T\) converge as \(T\to\infty\), uniformly for these \(\gamma\) and the prescribed \(p_e\), to quantities independent of length. For \(R(T)\) this is (8) of [the long interval estimates](NEAR_EXTREMAL.md#the-two-boundary-problems). For \(J_T\) use the same translated terminal limit with the bound \(O(\delta e^{-(T-t)})\) on \(R-R_c\). The scalar contraction permits a fixed additive complex change in \(T\), just as for the averaged problem. Hence the derivatives in \(T\) tend uniformly to zero by differences and Cauchy bounds, so the \(v_0\) derivatives are \(o(\gamma)\). This proves (7) for prescribed \(p_e\).

Now solve the terminal equations
\[
       z_e=(-1)^k z e^{-T/2}A_T,\qquad p_e=P_e(R(T),z_e).
\]
Here \(k\) is the local angle integer on this wing. By (7) at fixed \(p_e\), \(D_* z_e=O(\gamma |z| e^{-T/2})\). Since the scalar equation is a uniform contraction, implicit differentiation gives
\[
              D_*p_e=o(\gamma),\qquad D_*z_e=o(\gamma).
\]
The \(p_e\) derivatives of the four quantities in (7) are bounded after the same normalization of \(P(0)\), so (7) persists. Also \(\partial_{Z_0}R(T),\partial_{Z_0}J_T,\partial_{Z_0}p_e,\partial_{Z_0}z_e=o(1)\) since the corresponding derivatives in \(z\) are uniformly bounded, by the same estimates with fixed \(\epsilon\).

We record two consequences of these estimates. First, for the remaining phase test of equality of the lifted angles at the cut, its left side minus its target has derivatives in \(v_0,\eta,Z_0\), respectively,
\[
                \omega+o(1),\qquad 1+o(1),\qquad o(1). \tag{9}
\]
Indeed the phase of (8) has the claimed derivatives by its \(C^1\) error and nonzero leading norm. The target angle depends on \(R(T),z_e\) with bounded derivatives by [the terminal graph](NEAR_EXTREMAL.md#2-the-terminal-surface-at-fixed-time-from-an-axis), so its derivatives in the stated parameters tend to zero. We use here the direct angle equality in the \(|\cdot|_\Omega\) coordinates, with the same roots as (11) in the near-extremal proof.

Second, for \(q=1\) at the crossing the end slope obeys
\[
        \log k_{\rm axis}= T+\mathcal E,\qquad
        D_*\mathcal E=o(\gamma),\qquad \partial_{Z_0}\mathcal E=o(1).
        \tag{10}
\]
In fact if \(q_e(R(T),z_e)\) is the \(q\) at the cut of the regular end with inward slope one, then
\[
          \mathcal E=\log\cosh T-T+J_T-\log q_e(R(T),z_e).
\]
The terminal factor is positive bounded away from zero with bounded derivatives at the chosen fixed cut, by the initial-value estimates and inversion of the terminal graph. Thus (10) follows from (7).

## 4. Monotonicity on the two-sided charts

Take any sequence with both limiting axis pairs equal to \(D\), and use the variables of [the local two-sided proof](NEAR_EXTREMAL.md#local-coordinates). In particular \(\eta_R=\theta,\eta_L=-\theta\) and
\[
       \epsilon=e^{-\min(T_R^0,T_L^0)/2},\qquad
       z=\epsilon Z_0,\qquad T_i=T_i^0+\gamma v_i .
\]
The reference lengths are the actual lengths at the chosen profiles. Here \(Z_0\) stays bounded above and away from zero. First solve the two phase equations for \(v_R,v_L\) as functions of \(\theta,Z_0\). By (9) the partial derivatives in \(\theta\) are \(-1/\omega+o(1),1/\omega+o(1)\) respectively, and those in \(Z_0\) are \(o(1)\). Next the equation
\[
             [P_R(0)+P_L(0)]/\epsilon^2=0
\]
after this substitution has \(Z_0\) derivative bounded away from zero by [the scalar size estimate and local coordinate proof](NEAR_EXTREMAL.md#the-scalar-size-estimate). Its \(\theta\) derivative is \(O(\gamma)\) by (7), since \(e^{-T_i^0}\le\epsilon^2\). Thus the solved \(Z_0\) satisfies \(dZ_0/d\theta=O(\gamma)\), and the two total derivatives \(dv_i/d\theta\) have the same leading values as the partial derivatives. Using (10) gives
\[
                \boxed{\displaystyle
                \frac{d\mathfrak r}{d\theta}
                   =-\frac{2\gamma}{\omega}+o(\gamma).} \tag{11}
\]
This is nonzero for all sufficiently late indices. The estimate does not require any comparison of the rates at which \(\gamma\), \(e^{-T_R}\) and \(e^{-T_L}\) tend to zero.

By the limiting alternatives, any additional critical points would yield, on a subsequence, either a point of a one-sided chart (possibly reflected) or a two-sided sequence. Equation (3) with its derivative control leaves only the unique maximum and minimum in the one-sided charts, and (11) excludes the second alternative. Since the fiber is a circle, this proves the exact counts including the extrema. Equation (3) at \(b=1\) and convergence of the extrema give (2). The affine point of this chart converges to that same vertex and the other one is its reflection, giving the affine asymptotic. Each sign side joins these two points by the [deletion rule](HIGH_ORDERS.md#deleting-resonances-and-taking-reflection), so each intermediate ratio strictly between the two affine values has one solution of each sign. This proves all assertions.


## 5. All orders sufficiently near the upper bound

**Full counting theorem.** After increasing \(K_0<K_*\) from [the near-extremal theorem](NEAR_EXTREMAL.md) if necessary, the two-extrema and counting assertions hold on **every** order-\(n\) circle for \(K\ge K_0\). In particular the number of profiles with prescribed order, \(K\) and log slope ratio, with ordered axes, is
\[
 \begin{array}{c|ccc}
 & |\mathfrak r|<r_{\max} & |\mathfrak r|=r_{\max} & |\mathfrak r|>r_{\max}\\ \hline
 K<M_n &2&1&0 .
 \end{array}
\]
At \(K=M_n\) there is just one profile, at zero ratio by reflection, and at \(K>M_n\) there are none. These counts include the order-\(n\) affine resonances, not the rest of the affine family. To count only non-affine profiles, subtract one at each of the two affine ratios for \(K<K_n\), and at zero for \(K=K_n\). At \(K<K_n\) each ratio strictly between the affine values has one profile of each sign. To identify reflection it suffices to use positive ratios and treat zero separately. On a circle at zero ratio, reflection fixes both profiles for odd \(n\) and exchanges them for even \(n\). Indeed all reflection-fixed profiles have zero ratio, so this follows from the action on the circle. The same deletion rule applies before the quotient.

Here are the remaining asymptotics, with \(l=n+3,\ b=10/(3l(l+1)-8)\) and \(\tau=b^{-2}\log(K_*/K)\) as in [BOUNDED_DEFICIT.md](BOUNDED_DEFICIT.md). In this section \(b\) denotes this reference coefficient, separate from Section 1. Along circles as \(K\uparrow K_*\) we have \(l\to\infty\). In addition to (2) when \(\tau\to\infty\),
\[
 \begin{aligned}
 \tau\to\tau_0>15/4\ \text{finite}\quad&\Longrightarrow\quad
     r_{\max}\longrightarrow\log\frac{1+\zeta}{1-\zeta},\\
 \tau\to15/4\quad&\Longrightarrow\quad
     r_{\max}\sim\frac8{15}\frac{\sqrt{\log(M_n/K)}}{b}.
 \end{aligned} \tag{12}
\]
In the first row \(\zeta\in(0,1)\) is the unique positive tilt in [the affine formula (25)](BOUNDED_DEFICIT.md#the-two-affine-endpoints) with level \(\tau_0\). The possible limits are exhausted by these cases since \(b^{-2}\log(K_*/M_n)\to15/4\) by [the maximum theorem](HIGH_ORDERS.md).

### A monotonicity property of the limiting Jacobi equation

First assume \(\tau\to\tau_0>15/4\) finite. We use the [limiting oscillator](BOUNDED_DEFICIT.md#3-the-limiting-oscillator-and-its-jacobi-fields), now translating its independent variable \(r\) so the left endpoint is \(0\). Set \(\omega_0=(4\tau_0/15)^{1/4},\ H=\pi\omega_0\). With the notation there, including the limiting amplitude \(h\), the equations are
\[
 \begin{aligned}
 q''&=(q^2-1)/2,\qquad z''=qz,\quad z(0)=z(H)=0,\quad z>0\text{ inside},\\
 \int_0^H z\,dr&=2\omega_0,\qquad
 \kappa=16h^2/\pi= -2\omega_0^4(q''z-q'z').
 \end{aligned} \tag{13}
\]
Indeed \(B_{xxx}=2\omega_0^3 q'/z\) and \(B_{xxxx}=-\kappa B^{-3/2}\). The limiting log slope ratio is
\[
         \mathfrak r_0=\log\frac{-z'(H)}{z'(0)}
\]
since \(B_x=2\omega_0 z'\). The endpoint zeros are simple.

At a non-affine point let a dot denote a nonzero tangent to the limiting fixed-level arc. The translated functions satisfy
\[
 (\dot q)''=q\dot q,\qquad
 (\dot z)''-q\dot z=\dot q\,z,\qquad \dot z(0)=\dot z(H)=0 .
\]
One has \(\dot q\ne0\) as a function. Otherwise the normalization would give \(\dot z=0\) by simplicity of the Dirichlet solution, and (13) would force \(\dot h=0\) since \(h\ne0\), leaving a zero tangent by reconstruction. Now
\[
      \int_0^H z^2\dot q\,dr=0,\qquad
      \left(\frac{\dot q}{z}\right)'=\frac{\mathrm{constant}}{z^2}.
\]
The first formula follows by integration against \(z\), the second by the Wronskian. The constant cannot be zero by the first formula. Thus \(\dot q\) changes sign precisely once. It follows that
\[
      z^2\left(\frac{\dot z}{z}\right)'=\int_0^r z^2\dot q\,dr
\]
has strict constant sign inside the interval. Consequently \(\dot z/z\) is strictly monotone and its two finite endpoint limits differ, giving \(\dot{\mathfrak r}_0\ne0\). The same reasoning applies to any variation of (13) in \(\kappa\) at fixed \(\omega_0\) for which \(\dot q\ne0\).

At each affine vertex, \(\kappa\) is a regular one-sided coordinate for \(q,z\), with analytic extension through zero. To see this, reflect if needed so \(q\) decreases from its upper turning point \(d\in(-1,1)\) to the lower one, and \(z=-c q'\), \(c>0\). Use \(q(0),q'(0),z'(0)\) as initial data with \(z(0)=0\). Impose \(z(H)=0\), its prescribed integral, and \(2\omega_0^4 q'(0) z'(0)=\kappa\). The linearization at fixed \(\kappa=0\) forces \(\dot q'(0)=0\). For the family with \(q'(0)=0\), \(z\) is proportional to \(q'\) identically, and the first positive zero of \(z\) is the turning time \(R_0(q(0))\) of [the travel-time calculation](BOUNDED_DEFICIT.md#the-travel-time-has-no-extra-turns). Its derivative in \(q(0)\) is strictly positive there. Thus \(\dot z(H)=0\) forces \(\dot q(0)=0\), and normalization forces \(\dot z'(0)=0\). This proves invertibility. The derivative in \(\kappa\) has nonzero variation of \(q'(0)\), hence nonzero derivative of \(\mathfrak r_0\) by the preceding argument. Since \(\kappa=16h^2/\pi\), both vertices are nondegenerate critical points in the signed \(h\) coordinate. Their opposite values are exactly the pair from the first row of (12), by the cubic \(B\) at the two tilts.

For the exact arcs the log slope ratio is \(\log(j(1)/j(-1))=p(1)-p(-1)\) by \(B(X)=(1+a)(1-y^2)j^2\). This is a bounded linear functional of \(p\) in [the varying norms](BOUNDED_DEFICIT.md#2-an-analytic-system-with-a-compact-limit). On the [uniform continuation charts](BOUNDED_DEFICIT.md#4-uniform-continuation-of-the-limiting-circle) it converges locally with two derivatives to \(\mathfrak r_0\). In detail, in the non-affine charts take the fixed linear coordinate there. At an affine vertex take the signed chart coordinate \(h-h_{A,l}\), where the subtracted coefficient tends uniformly to zero, so this coordinate tends to \(h\). For each fixed local coordinate value in a sufficiently small interval the exact solutions converge to the corresponding limiting ones. Indeed any subsequential limit by the compactness there has this limiting coordinate and lies on the indicated arc, where the coordinate is locally injective. The centered charts and uniform derivative bounds keep these solutions in that neighborhood on a smaller interval. The holomorphic estimates and implicit inverses of those charts give bounded holomorphic extensions of \(p\) on uniform smaller coordinate disks. Thus Cauchy bounds and differences give the two derivative convergence. This includes all nearby exact profiles by the completeness of those charts. Strict monotonicity away from the vertices and the two nondegenerate limiting extrema therefore give exactly two nondegenerate extrema on each sufficiently late circle, with the first limit in (12).

### The smallest circles

Suppose \(\tau\to15/4\). Use [the uniform phase chart](PHASE_COORDINATES.md#uniform-analytic-bound-and-curvature) with coordinates \(T=t/b,\ Z=z/b\), writing \(z\) now for its signed mode coordinate. Put \(k=b^{-2}\log(K/K_n)\) on this chart. Both \(k\) and \(\mathfrak r\) have uniform analytic bounds on a fixed small complex disk about the origin, by the bound for the logarithmic level and the estimate \(j=1+O(\gamma_{\rm chart})\) with the chart radius constant sufficiently small. At the origin the gradient of \(k\) tends to zero and its Hessian tends to \(\operatorname{diag}(-25/8,-320/\pi^2)\). Also
\[
         d\mathfrak r|_0=-2m\,dT,\qquad m=(1-b)/3 .
\]
Indeed \(t=3\langle y\log(G/m)\rangle\) in the phase chart. At the constant seed the first variation of \(3\langle xG\rangle\) is therefore \(m\,dt\), since the coordinate variation of the constant function is zero. The inward slopes are \(2(1-3\langle G\rangle\pm3\langle xG\rangle)\) in left, right order by integrating \(Q''=6G-2\). This proves the differential formula.

Consequently one can use \((\mathfrak r,Z)\) as coordinates on a fixed smaller neighborhood with uniformly bounded analytic inverses. The Hessian of \(k\) there at the origin tends to
\[
         \operatorname{diag}(-225/32,-320/\pi^2)
\]
by the chain rule and vanishing limiting gradient. On a fixed small ball it is uniformly negative definite by the uniform third derivative bound. All the circles in this regime shrink to the origin in these coordinates. In fact the original strictly concave chart contains every such circle, its maximizer tends to zero, and the level difference from the maximum is \(b^{-2}\log(M_n/K)\to0\). The uniform quadratic bound confines the whole circle to a shrinking neighborhood.

On a strictly concave chart the projection to \(\mathfrak r\) on these circles has exactly two nondegenerate extrema and no other critical points. For instance solve \(k_Z=0\) for \(Z\) at each nearby \(\mathfrak r\) using \(k_{ZZ}<0\). The resulting one-variable maximum is strictly concave by the Schur complement of the Hessian, and its maximum is at zero ratio by reflection and uniqueness. Its second derivative on the shrinking neighborhood tends uniformly to \(-225/32\). The only possible critical points of the projection are the two intersections of this maximum function with the chosen level, which exist by compactness of the circle and nonconstancy of the projection. At either one \(k_{\mathfrak r}\ne0,\ k_{ZZ}<0\), giving nondegeneracy. Taylor's formula for the maximum function gives the second row of (12).

Every sequence of circles with \(K\uparrow K_*\) has a subsequence covered by one of the three regimes. This proves the existence of one cutoff for the full counting theorem. The counts follow by the same circle and reflection argument as in Section 4.


## 6. Varying \(K\) at a prescribed ratio

**Monotonicity theorem.** In the range of the full counting theorem, after increasing \(K_0<K_*\) if necessary, \(r_{\max}\) has strictly negative derivative in \(K\) on every order-\(n\) disk below its maximum level \(M_n\). It extends continuously to zero at \(M_n\). For each order represented on the strip with \(K_0<M_n\), the function \(\mathfrak r\) is a submersion on the surface, including at the central maximum of \(K\). Here a submersion at the boundary refers to the derivative on the surface extended across \(K_0\). At a prescribed real ratio value \(r_0\) the slice on the disk is

* empty for \(|r_0|>r_{\max}(K_0)\),
* one point on the boundary for equality,
* one smooth compact arc with endpoints at \(K_0\) and a single nondegenerate maximum of \(K\) for \(|r_0|<r_{\max}(K_0)\).

The arc description uses the compactification by affine resonances. The following consequence covers arbitrary fixed positive lower cutoffs.

**Fixed-ratio consequence.** Take any \(\kappa\in(0,K_*)\) and finite \(R>0\). For all sufficiently large \(n\), uniformly for \(|r_0|\le R\), the slice at \(\mathfrak r=r_0\) of the order-\(n\) space over **all** \(K\ge\kappa\) is one smooth compact arc. It has endpoints at \(\kappa\), one nondegenerate maximum \(M_n(r_0)\) of \(K\), and no other critical points of \(K\). It crosses the affine resonance curve exactly once. Deletion of this point gives two pieces distinguished by the sign of \(W(-1)\). The threshold satisfies
\[
 \boxed{\displaystyle
 b^{-2}\log\frac{K_*}{M_n(r_0)}
   =\frac{15}{4}(T_\zeta/\pi)^4(1+3\zeta^2)+o(1),
 \qquad \zeta=\tanh(r_0/2),\quad
 T_\zeta=\int_0^\pi(1+\zeta\cos v)^{-1/2}\,dv .} \tag{14}
\]
Here \(b=10/(3l(l+1)-8)\) as in Section 5. At \(r_0=0\) the maximum is \(M_n\). For bounded ratios [the sharper threshold theorem](RATIO_THRESHOLDS.md) subsequently identifies precisely when the maximum itself is affine at high orders.

### Proof of monotonicity at bounded scaled deficit

At fixed \(n\) the two extrema on a regular order circle are nondegenerate, so they and their values vary smoothly with \(K\). If monotonicity failed arbitrarily near \(K_*\), take a sequence of failures. For \(\tau\to15/4\), the strictly concave graph in the proof of (12) gives the sign. Its maximum function at fixed \(\mathfrak r\) has negative derivative for \(\mathfrak r>0\) in the chart, and is inverted to find \(r_{\max}\). The graph also gives the limit zero at the top and the asserted submersion there by its coordinates.

If \(\tau\to\tau_0>15/4\) finite, the first row of (12) holds also in first derivative in \(\tau\) around this level. Indeed the charts with the level as free parameter in [the bounded strip proof](BOUNDED_DEFICIT.md#5-the-complete-family-on-a-bounded-strip) admit uniform small complex neighborhoods of this additional parameter. The maps and implicit derivatives have the same bounds since the level enters through \(k_{\rm tar}=\log(K_*/K_n)-b^2\tau\) and the scalar residual (14) there. The critical point equation of Section 5 in the affine chart has invertible derivative bounded away from zero in the signed coordinate, by the second derivative convergence. Thus the maximum function itself has a bounded holomorphic extension on a uniform smaller neighborhood. Convergence of its real values and Cauchy bounds give derivative convergence. The limiting expression \(\log((1+\zeta)/(1-\zeta))\) for \(\zeta>0\) has strictly positive derivative in \(\tau\), since
\(\tau=(15/4)(T_\zeta/\pi)^4(1+3\zeta^2)\)
has strictly positive derivative in \(\zeta>0\). This gives the claimed sign in \(K\).

### Proof of monotonicity in the long regime

For sequences (1) we show at the positive maximum that
\[
 \frac{d r_{\max}}{d\gamma}
    =\pi(n+1)\frac{d}{d\gamma}(\gamma/\omega)+O(1/\gamma).
 \tag{15}
\]
The leading term is positive of order \(n\). Since \(n\gamma\to\infty\) and \(dK/d\gamma<0\), this is sufficient. The issue is to control the error after differentiating when arbitrarily many rotations occur in the long interval.

Let \(d\) be the **real base value** of \(\gamma\) at the point of differentiation, and vary \(\gamma=d\chi\) with \(\chi\) in a small fixed complex disk about 1. Work on the one-sided chart near the upper affine vertex of Section 1. Keep its two cut times fixed in the original \(s\) coordinate, namely \(B_i/d,B/d\). Use fixed axis coordinates with the powers of \(d\) in their denominators as in [the general-scale end calculation](NEAR_EXTREMAL_LIMIT.md#2-the-inward-problem-at-a-general-small-scale), subtracting \(F_0,U_0\) at the varying \(m\). On the long passage instead keep the state normalization of [the near-extremal proof](NEAR_EXTREMAL.md#3-uniform-estimates-through-a-long-interval) with the actual \(\gamma\). At each cut the two sets of variables differ only by factors that are powers of \(\chi\).

The end data, including the divided vectors, have uniform holomorphic bounds in these parameters on sufficiently small fixed neighborhoods. Here are details of the dependence on \(\chi\). In (3)–(9) of [the end calculation](NEAR_EXTREMAL_LIMIT.md#the-limit-and-its-regularity-in-the-axis-parameters) the parameter \(\kappa\) is now \(\chi\). The estimates there use boundedness of this parameter and that \(m-1/3=d^2\chi^2/3\). The leading rotation on the finite ends still has real frequency \(\Omega/d\) in time \(d s\), independent of \(\chi\). The inner germ estimates and the bootstrap apply unchanged with complex \(\chi\) close to 1. On subsequent fixed intervals the limiting slow equations (5) there have analytic solutions near these parameters with \(q_*\) bounded away from zero up to both cuts, by choosing the parameter neighborhoods small for the fixed cuts. Hence the continuation and uniform bounds hold there as well. The divided mode uses the simple axis root and difference quotient as in (10)–(11) of that proof, using first the \(d\)-scaled pair. Its scaled leading amplitude stays nonzero on real neighborhoods at the cuts, so a local norm and angle after subtracting the fixed large angular term have bounded holomorphic extensions. The uniform transverse inversion for the terminal surface therefore persists on shrinking the neighborhoods at the base point. These statements use only bounded holomorphic dependence in \(\chi\), with the transversality bounds taken at \(\chi=1\).

On the long passage write \(T\) for its duration in time \(\gamma s\), and use the phase length as unknown,
\[
 L=\omega T/\gamma,\qquad
 L^0=(n+1)\pi-\Omega(B_i+B)/d,\qquad L=L^0+v .
\]
By (12) of [the one-sided chart](NEAR_EXTREMAL.md#4-one-long-side), \(v\) at the base point is bounded. Take \(v\) in a fixed small complex neighborhood of that real value. The boundary problem is solved on the segment \(t=T u,\ 0\le u\le1\). Here \(\Re T\asymp n d\to\infty\), \(|T|\lesssim\Re T\) uniformly, while the imaginary part of every rotation angle \(L u\) stays bounded. Consequently all scalar and mode kernels in [the long interval estimates](NEAR_EXTREMAL.md#the-two-boundary-problems) have their usual bounds with real time replaced by \((\Re T)u\), up to a fixed factor. Indeed \(R_c=2\) in this case, and the matrix exponential uses \(S_\gamma\operatorname{Rot}_{L u}S_\gamma^{-1}\) with the factor \(e^{-Tu/2}\). The perturbation of \(M_+\) is uniformly bounded and analytic by (5)–(6) there. In each convolution the integration factor \(|T|\,du\) costs only a bounded multiple of \(d((\Re T)u)\). Thus the same weighted contraction holds on the complex parameter neighborhoods, giving bounded holomorphic initial and terminal states, scaled mode transfer and integral \(\int_0^T(R-2)\,dt\). It is enough to use the weights at each individual complex parameter for these bounds, since the unweighted contraction and holomorphic iteration hold uniformly on the common parameter neighborhood.

For the terminal phase use the direct equality of angles at the cut, reduced locally near the matched value by the known integer. Its residual has a bounded local holomorphic extension by the scaled nonzero vector transfer just proved, after the constant angular terms are removed. Its derivative in \(v\) at matched real data after the scalar end test is bounded away from zero. In fact the transformed angle equation (11) of [the phase transfer proof](NEAR_EXTREMAL.md#phase-transfer-and-the-actual-terminal-condition) has derivative \(1+o(1)\) in \(v\). The angle diffeomorphism used there and its inverse have uniformly bounded derivatives, and at equality it multiplies the differential of the direct residual by a positive factor bounded away from zero. The other two scalar tests, for \(p_e\) and the transverse left coordinate, have the same uniform inverses as in Section 1. Hence the whole one-sided arc has a uniform smaller holomorphic parameter neighborhood in \(\chi\) and its real tangential coordinate, using the implicit inverses at the base point. For fixed \(n\) these nearby real solutions stay on the chosen order sheet by continuity, including at affine intersections by the divided equation.

Finally on this arc
\[
 \mathfrak r-a_n
   =\log(q_i/q_e)+\frac{\gamma}{\omega}
                    \left(v-\frac{\Omega(B_i+B)}{d}\right)
                    +\tfrac12\int_0^T(R-2)\,dt .
\]
Every term is bounded on the smaller neighborhood. In particular the potentially large contribution proportional to \(n\) has been removed before differentiating. The derivative in \(\chi\) is bounded by Cauchy estimates, giving \(O(1/d)\) in \(\gamma\). At the extremum the derivative in the tangential coordinate vanishes, so the partial derivative just obtained is the derivative of the maximum value after subtraction of \(a_n\). This proves (15). The same argument works for any sequence (1), completing uniform monotonicity.

### Arc classification and threshold

Away from the top and the ratio extrema, the coordinates \(K,\mathfrak r\) are regular by Section 5. At either ratio extremum \(\partial_K\mathfrak r\) in a chart with \(K\) free is nonzero by monotonicity. Thus \(\mathfrak r\) is a submersion there too, and the nondegenerate extremum in the other coordinate gives a nondegenerate maximum of \(K\) on its ratio slice by implicit differentiation. At the top the chart of Section 5 already gives these assertions for \(r_0=0\). For \(|r_0|<r_{\max}(K_0)\) the slice has precisely two points per level until their common last level, where it has one. The two smooth graphs over the lower interval join there, since the level projection is regular below that point and proper on closed subintervals by compactness. This proves the disk slice description.

For the uniform assertion with fixed \(R,\kappa\), one may choose \(K_0\ge\kappa\) sufficiently close to \(K_*\) that the conclusions of the disk theorem hold. If \(K_0>\kappa\), [the interior ratio theorem](FIXED_K_TAIL.md) on \([\kappa,K_0]\) gives exactly two points per level for every \(|r_0|\le R\) at all large \(n\), regular in \(K,\mathfrak r\) by the implicit matching equations. They are non-affine and form two graphs with opposite signs. Also \(r_{\max}(K_0)>R\) by the same theorem applied with a slightly larger bound. Thus these graphs extend the upper arc to \(\kappa\). The affine vertices at \(K_0\) lie outside the specified ratio range. On the [affine resonance curve](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant) the ratio is \(\log((1-t)/(1+t))\) in the tilt \(t\), with nonzero derivative. Hence exactly one transverse intersection occurs on the arc, and removal gives the two stated pieces.

For (14), take any sequence with \(r_0\) converging in \([-R,R]\). The maximum levels tend to \(K_*\), since the interior ratio theorem gives the two regular solutions at every fixed smaller positive level above \(\kappa\) for sufficiently high orders. If \(r_0\ne0\) the maximum occurs at \(r_{\max}=|r_0|\), so the long limit (2) excludes unbounded \(\tau\). At zero \(M_n(0)=M_n\) has limiting scaled deficit \(15/4\). For bounded \(\tau\), (12) gives uniquely the displayed limit in (14), including the case \(r_0\to0\). This proves the uniform asymptotic by compactness.
