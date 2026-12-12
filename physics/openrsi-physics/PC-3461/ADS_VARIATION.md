# A variational identity for the AdS profiles

Use [the logarithmic variables](MATCHING.md) with \(\Lambda=-1,\ c=1\). Here \(x\) is a fixed volume coordinate, \(\ell\) is the length of the interval, and \(k_L,k_R\) are the two positive inward slopes of \(Q\). Set
\[
 F=\log G,\quad B=\log P,\quad U=2F+B,\quad h=F-U/2=-B/2 .
\]
The quantities \(U_L,U_R\) below are the endpoint values. On any differentiable family of regular solutions we have
\[
 \boxed{\displaystyle
 k_L\,dU_L+k_R\,dU_R=\frac23(\ell+k_L+k_R)\,d\log K.} \tag{1}
\]
This also applies to variations solving the linearized equations. The [symbolic companion](verify_fixed_k_tail.py) checks the pointwise flux and the limiting oscillator identity. It puts restrictions on possible additional circles in [the high-order classification](TAIL_STABILIZATION.md). We derive a related identity on the limiting regular half-lines.

## Pointwise first variation

In \(U,h\) put
\[
 D=6e^{U/2+h}+e^{-U/2-3h}+K e^{-U/2+3h}-4
 =6G+L+J-4,\qquad
 Z=U_x^2/4+3h_x^2.
\]
Thus \(L=P/G,\ J=K/(GP^2)\). An action density for this system is
\[
 \mathscr L=Q_x U_x-QZ+D .
\]
Indeed the three Euler–Lagrange equations for \(Q,U,h\) are
\[
 U_{xx}=-Z,\qquad
 Q_{xx}-(Q U_x)_x/2=D_U,\qquad
 -6(Q h_x)_x=D_h .
\]
These hold by the log equations and energy, since \(D_U+D/2=6G-2,\ (Q U_x)_x=D\). The energy equation is \(Q_x U_x-QZ=D\). In particular on a solution the density is \(2D=2(Q U_x)_x\).

Use a dot for differentiation in the family at fixed \(x\). Differentiate the density in both forms and integrate the derivative terms by parts. The product rule gives the local identity
\[
 \mathcal F_x=J\,\dot{\log K},\qquad
 \mathcal F=U_x\dot Q+2Q\dot U_x-(Q_x-Q U_x/2)\dot U+6Q h_x\dot h . \tag{2}
\]
At fixed endpoints \(\dot Q=0\) there, so \(\mathcal F_L=-k_L\dot U_L,\ \mathcal F_R=k_R\dot U_R\). Also
\[
 \int J\,dx=2\ell-4\int G\,dx=\frac23(\ell+k_L+k_R)
\]
by the two flux equations and \(Q_{xx}=6G-2\). This proves (1). Fixing the endpoints by affine normalization is harmless since the slopes and length have the same scale and the other data in (1) are unchanged.

For a form independent of the choice of parameter along the orbit, let \(dx/ds=q=\sqrt Q,\ r=Q_x/q,\ p=U_s,\ y=h_s\). Then
\[
 \mathcal F=q[2\dot p+6y\dot h-(r-p/2)\dot U]. \tag{3}
\]
Indeed the chain rule at fixed \(x\) gives (3) from (2). Allowing a parameter-dependent shift along the orbit adds zero to the expression in brackets, by \(2p_s+6y^2-(r-p/2)p=0\). In particular (3) can be evaluated using variations at fixed \(s\).

## Consequences for the endpoint projections

Write \(u_i=U_i-\frac23\log K\) for \(i=L,R\). Then
\[
 d\log K=\frac{3}{2\ell}\big(k_L\,du_L+k_R\,du_R\big). \tag{4}
\]
Where the pair \(u_L,u_R\) gives smooth coordinates on a two-dimensional sheet, \(K\) is strictly increasing in each coordinate with the other held fixed. At a critical point of \(K\) on a smooth sheet the two endpoint differentials are proportional, \(dU_L=-(k_R/k_L)dU_R\). If the sheet is at least twice differentiable, the exterior derivative of (1) shows at that point that \(d(k_R/k_L)\wedge dU_R=0\). Thus the triple \((U_L,U_R,k_R/k_L)\) has rank at most one at every such critical point.

On a fixed-\(K\) arc, the two endpoint derivatives vanish simultaneously and otherwise have opposite signs. In particular on a closed piecewise smooth path,
\[
 \oint e^{\mathfrak r}\,dU_R=0,\qquad
 \oint e^{-\mathfrak r}\,dU_L=0,\qquad
 \mathfrak r=\log(k_R/k_L).
\]
A circle of regular profiles cannot project to a simple regular closed curve in either plane \((\mathfrak r,U_R)\) or \((\mathfrak r,U_L)\), since either integral would give a nonzero signed area with strictly positive weight by Green's theorem. This obstruction allows self-intersecting projections and retraced arcs.

## A half-line formula

Now fix \(K\) and the unit left slope. Consider a smooth family on the limiting locus \(\Phi=0\) of [TAIL_STABILIZATION.md](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n). These are regular left half-lines tending to the upper state \(E_+\). Use \(s=0\) at the axis and let \(m,\gamma,\omega\) be as in [FIXED_K_TAIL.md](FIXED_K_TAIL.md), with \(\Omega^2=6-8m=\omega^2+\gamma^2/4\). Denote the limiting values by \(U_0,h_0\). On nonconstant such half-lines,
\[
 \begin{aligned}
 h-h_0&=\rho e^{-\gamma s/2}\cos(\omega s+\varphi)+O(e^{-\gamma s}),\\
 q&=q_\infty e^{\gamma s}(1+O(e^{-\gamma s/2})),\qquad \rho,q_\infty>0.
 \end{aligned} \tag{5}
\]
The phase is lifted locally and the errors hold also for one \(s\) derivative and first variations tangent to the limiting locus. In these quantities
\[
 \boxed{\displaystyle
 dU_L=-\frac{6\omega^2}{\gamma}\,q_\infty\rho^2
       \left(d\log\rho+\frac{\gamma}{2\omega}\,d\varphi\right).} \tag{6}
\]

For details of (5), the stable graph estimates give \(r-2\gamma=O(e^{-\gamma s/2})\), \(p=O(e^{-\gamma s})\), \(\Gamma=O(e^{-\gamma s/2})\) in the coordinates of [the fixed-\(K\) passage](FIXED_K_TAIL.md#one-long-side-or-two). The same estimates for derivatives along the graph follow from the analytic contraction in the weighted norms. The linear system for \(\Gamma\) differs from its limiting constant matrix by \(O(e^{-\gamma s/2})\), so after removing its rotation and exponential factor its solution tends to a limiting vector with error \(O(e^{-\gamma s/2})\). This vector is nonzero unless \(\Gamma=0\) identically by invertibility of the limiting transfer. In that case the profile is affine and bounded in \(x\) on the whole half-line, hence constant. The coordinate linearization in the tail proof identifies the limiting spiral with the damped oscillator for \(h-h_0,y\). Indeed \(U-U_0=O(e^{-\gamma s})\) by integration and
\[
 y_s=-\gamma y-\Omega^2(h-h_0)+O(e^{-\gamma s}).
\]
Thus the nonzero limiting vector gives (5), with the corresponding estimates for the variations by differentiating the integrable rotating system. The formula for \(q\) follows by integrating \(q_s=r q/2\).

Let \(H=\rho e^{-\gamma s/2}\cos(\omega s+\varphi)\). Then the equation for \(p\) gives
\[
 (p-\gamma(U-U_0))_s=-3H_s^2+O(e^{-3\gamma s/2}),\qquad
 p-\gamma(U-U_0)=\frac{3}{2\gamma}(H_s^2+\Omega^2 H^2)+O(e^{-3\gamma s/2}).
\]
For the second equality integrate from infinity using the damped oscillator energy derivative \(-2\gamma H_s^2\). The estimates again hold with first variations. Substitute in (3) and use \(H_{ss}=-\gamma H_s-\Omega^2 H\). This yields
\[
 \mathcal F=\frac{6q}{\gamma}
       (H_s\dot H_s-H_{ss}\dot H)+o(1).
\]
The bracket is
\[
 \omega^2\rho^2 e^{-\gamma s}
      \left(\dot{\log\rho}+\frac{\gamma}{2\omega}\dot\varphi\right).
\]
Since \(\mathcal F\) is constant at fixed \(K\) and its initial value is \(-\dot U_L\), taking the limit proves (6).

### Relation to the slope offset

Set \(I=q_\infty\rho^2\). On the same nonconstant locus the limiting slope offset \(R\) of [TAIL_STABILIZATION.md, (7)](TAIL_STABILIZATION.md#length-and-slope) satisfies locally
\[
 R=\log q_\infty-\frac{\gamma}{\omega}\varphi+\mathrm{constant}.
\]
Indeed the incoming scale factor there is \(q(s_0)\exp(\int_{s_0}^\infty(r-2\gamma)/2)=q_\infty e^{\gamma s_0}\). The incoming rotation in that proof is conjugate by a fixed real linear map to the oscillator for \(H,H_s\), both using the same frequency and clockwise orientation. Explicitly in the oscillator coordinates \((H,(H_s+\gamma H/2)/\omega)\) the direction is \((\cos(\omega s+\varphi),-\sin(\omega s+\varphi))\). The linearized map to the rotating \(\Gamma\) coordinates is invertible and intertwines these rotations, hence is a constant rotation and scaling. Division by the left axis value of \(G_{xx}\) can change the phase by a locally constant multiple of \(\pi\). Measuring time from \(s_0\) adds \(\omega s_0\) to the phase, which cancels the scale shift in \(R\). All terminal contributions are fixed at the chosen \(K\).

Consequently (6) can be expressed without a lifted phase as
\[
 dU_L=-\frac{3\omega^2}{\gamma}(dI-I\,dR),\qquad
 d(Ie^{-R})=-\frac{\gamma}{3\omega^2} e^{-R}dU_L .
\]
In particular a closed regular nonconstant half-line family has \(\oint e^{-R}dU_L=0\), with the same restriction on simple regular plane projections as for the finite profiles.
