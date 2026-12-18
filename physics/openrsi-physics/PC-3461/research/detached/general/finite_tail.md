# An early positive-end bound for signed normal curvature

Use the [canonical chart](../../../ADS_CANONICAL.md#1-coordinates-and-criterion)
of the existing orientation test. We bound the first and second
derivatives of the **local stable graph at the cut**, with the angular
constant free. This gives an alternative to integrating to the
[late adjoint box](bend_tail.md#1-variables-and-entry-test).
The graph and its derivatives need never be computed.

## 1. Test at a finite cut

Take a regular stable trajectory with
\(K=8m^3(1-m)^2(1-2m),\ 1/3<m<1/2\). Use \(z=3m-1,\ d=\sqrt z,\)
\(L_0=2(1-m),\ \Omega^2=6-8m\). With \(L=P(x)/G\) and
\(dx/ds=\sqrt Q\), the canonical coordinates are
\[
\begin{aligned}
 a&=3m/(4-2m),& b&=a^2/6+1/8,& \rho&=1/2-a/3,\\
 U&=z^{-1}\log(G^3L/(m^3L_0)),&
 E&=z^{-1}\log(G/m)-\rho U,& \chi&=z(aE-bU),\\
 R&=e^{-\chi}((\log\sqrt Q)_s+\chi_s)/d,&
 p&=e^{-\chi} U_s/d,& Z&=e^{-\chi} E_s.
\end{aligned}
\]
Freeze every chart coefficient, including \(m,d\), when taking
derivatives. Use \(\lambda=(K_{\rm varied}-K)/(m^3L_0^2z^2)\).
In particular \(\lambda_i=K_i/(m^3L_0^2z^2)\) for both orders
of differentiation. The time origin can be reset at any smooth cut.
Use the norm
\[
             S(x,y)^2=\Omega^2 x^2+y^2+dRxy .
\]
The following entry test is conditional on stability, so the upper
bound \(U\le0\) holds automatically.

**Theorem.** Assume at the cut
\[
  -.30\le U\le0,\qquad .80\le R\le1.25,\qquad
  S(E,Z)\le h\le .10 .                                         \tag{1}
\]
Locally on the energy hypersurface the stable set is a graph
\(p=\mathcal P(V)\) over \(V=(R,E,Z,\lambda)\). For a vector
\(v=(v_R,v_E,v_Z,v_\lambda)\) put
\[
 Y=|v_R|,\qquad N=S(v_E,v_Z),\qquad L_1=|v_\lambda|.
\]
The columns below give bounds \(\mathsf G(v),\mathsf H(v)\) on
\(|d\mathcal P(v)|, |d^2\mathcal P(v,v)|\), respectively. The Hessian
uses a straight line in \(V\), with no Taylor factor of \(1/2\).
All decimals are rational.

| \(h\) | \(\mathsf G(v)\) | \(\mathsf H(v)\) |
|---|---|---|
| .01 | \(.002Y+.06N+.038L_1\) | \((.2Y+3.1N+2.9L_1)^2\) |
| .025 | \(.012Y+.159N+.111L_1\) | \((.46Y+3.75N+3.1L_1)^2\) |
| .05 | \(.059Y+.377N+.302L_1\) | \((1.13Y+4.92N+4.58L_1)^2\) |
| .075 | \(.184Y+.813N+.68L_1\) | \((2.44Y+7.5N+7.8L_1)^2\) |
| .10 | \(.559Y+1.924N+1.679L_1\) | \((6.6Y+16.3N+18.6L_1)^2\) |

**Application to normal curvature.** Take derivatives of the cut
data in the [initial coordinates](bend_normal.md)
\(y=(2\log g,P,D)\). Put
\(\mathcal F=p-\mathcal P(V)\), \(\Lambda=|\nabla_y\mathcal F|\),
and let \(\xi\) be a unit tangent to the initial stable surface.
For a target \(m_*>0\) and any \(|\zeta|\le1\),
\[
 \boxed{\begin{aligned}
 \Lambda(m_*-k)\ \ge{}&
 p_{\xi\xi}+m_*p_\zeta\\
 &-\mathsf G(V_{\xi\xi}+m_*V_\zeta)-\mathsf H(V_\xi),
 \qquad k=\mathrm{II}(\xi,\xi).
 \end{aligned}}                                                \tag{2}
\]
In fact any \(\nabla\mathcal F\cdot\zeta\le\Lambda\) suffices.
The inequality follows by the chain rule because
\(\Lambda k=-\mathcal F_{\xi\xi}\), with orientation proved below.
The second derivatives on the right are taken on straight lines
in \(y\). They can also be computed by transporting the quadratic
forcing from first variations as in
[the integral estimate](bend_tail.md#5-forward-computation-of-both-finite-terms).
The estimate of \(\mathsf H\) is needed only on the tangent.
The first bound implies
\[
 |\mathcal F_i-p_i|\le\mathsf G(V_i),\qquad
 \Lambda\ge\Big(\sum_i\max(0,|p_i|-\mathsf G(V_i))^2\Big)^{1/2}
\]
for the three coordinate vectors. These intervals may already rule
out a proposed angle. They also permit an absolute bound on \(k\)
by dividing \(|p_{\xi\xi}|+\mathsf G(V_{\xi\xi})+\mathsf H(V_\xi)\)
by any positive lower bound for \(\Lambda\). For a rigorous test the
cut data and the actual tangent must be enclosed.

## 2. State bounds

Use primes for \(d/dt\) where \(dt=d e^\chi ds\). In this note \(D\)
denotes the canonical potential, distinct from the initial jet. The
[equations](halfline_interval.md#1-an-incoming-cone-with-increasing-angular-constant)
in the frozen chart are
\[
 \begin{aligned}
 U'&=p,&p'&=Rp-3Z^2,&2Rp&=D+3Z^2,\\
 E'&=Z/d,& Z'&=-RZ-D_E/(6d),&R'&=F-R^2,\qquad F=D_U/2,\\
 D&=D^0+\lambda W,&W&=\exp(z(c_3 U+f_3 E)).
 \end{aligned}                                                \tag{3}
\]
All estimates on coefficients below are at \(\lambda=0\).
In \(z^2D^0=\sum_i v_i\exp(z(c_iU+f_iE))\) use
\[
 \begin{aligned}
 v&=(6m,L_0,2-4m,-4),\\
 c_i&=(\rho,1-3\rho,3\rho-2,0)_i+2b,\\
 f_i&=(1,-3,3,0)_i-2a,
 \end{aligned}
\]
counting from one. In particular \(|c_3|\le c=.71\) and
\(|f_3|\le f=2.4\). At the origin
\[
 D=D_E=D_{UE}=0,\quad F=1,\quad D_{EE}=6\Omega^2,\quad
 D_{UU}=6m(1-m)/(2-m)\in[0,1].
\]
On \(-.30\le U\le0,\ |E|\le.075\) use the following absolute
bounds in the indicated order:
\[
 \frac1z(D_{UUU},D_{UUE},D_{UEE},D_{EEE})
 \quad\text{bounded by}\quad
 (A,B,C,D_3)=(.81,.97,5.1,72).
\]
The [checker](finite_tail.py) verifies these on 128 equal closed
intervals of \(0\le z\le1/2\) after cancelling \(z\), using
\(1+w\le e^w\le 1/(1-w)\) for \(w<1\).

Allow \(d\le\bar d\le.708,\ \bar z=\min(.5,\bar d^2)\), and
\(.8\le r<1<R_+\le1.25\) with \(r\le R\le R_+\) initially.
The default bounds are \((\bar d,r,R_+)=(.708,.8,1.25)\).
Write \(o=1.414\), \(\delta=\bar d R_+/(2o)\),
\(I=1.054,\ J=.75\). Completing the square in \(S\) gives
\[
 |x|\le J S(x,y),\quad |y|\le I S(x,y),\quad
 |xy|\le S(x,y)^2/(2\Omega-dR).
\]
Indeed the first two factors can be \(1/(\Omega\sqrt{1-\delta^2})\)
and \(1/\sqrt{1-\delta^2}\). Also
\(2|x(y+dRx/2)|\le J S(x,y)^2\) by the same square completion.

Work while \(s_0=S(E,Z)\le h\) and \(r\le R\le R_+\).
By stability \(p\ge0\), so \(M=-U\in[0,.30]\) persists.
Taylor's inequality gives \(F>.83\) even on the larger rectangle
above. In fact
\[
 |F-1-D_{UU}(0,0)U/2|
     \le z(AM^2+2BM|E|+CE^2)/4 .
\]
Since \(\Omega^2E^2+Z^2\le s_0^2/(1-\delta)\), use
\[
 2Rp+1.66M\le D(0,E)+3Z^2
 \le \big[3/(1-\delta)+D_3 J^3 h/12\big]s_0^2 .
\]
Consequently \(M\le3.2s_0^2,\ p\le2.9s_0^2\).
Put
\[
 \begin{aligned}
 M_*&=3.2h^2,\quad p_*=2.9h^2,\quad e_*=Jh,\\
 t_*&=\bar z(AM_*^2+2BM_*e_*+Ce_*^2)/4,\\
 F_-&=1-M_*/2-t_*,\qquad F_+=1+t_*,\\
 L_*&=BM_*^2+2CM_*e_*+D_3 e_*^2 .
 \end{aligned}
\]
Then \(F_-\le F\le F_+\). Require \(F_->r^2,\ F_+<R_+^2\),
which makes both radial faces inward. Define
\[
 a_*=\min\left\{
 \frac r2-\frac{\bar d\max(F_+-r^2,1-F_-)}{4(o-\bar d/2)},\
 \frac12-\frac{\bar d\max(R_+^2-F_-,F_+-1)}{4(o-\bar d R_+/2)}
                  \right\}.
\]
For any pair solving \(x'=y/d,\ y'=-Ry-\Omega^2x/d+g\) we have
\[
 \frac{d}{dt}S(x,y)^2
 =-RS(x,y)^2+dR'xy+2(y+dRx/2)g .
\]
The two cases \(R\le1,\ R\ge1\) give the bound
\(-2a_* S(x,y)^2\) on the first two terms combined.
For the state \((E,Z)\), Taylor expansion of \(D_E\) gives
\(|g|\le\bar d L_*(s_0/h)^2/12\), so
\[
 s_0(t)\le h e^{-\sigma t},\qquad
 \sigma=a_*-\bar d L_*/(12h)>0 .                               \tag{4}
\]
At \(h=0\) take \(\sigma=a_*\). The constraint then gives
\(p=M=0\) and the angular variables remain zero. The strict
inward inequalities prove continuation for all \(t\ge0\).
In particular this argument requires no estimate on the time
needed to approach the equilibrium before the cut.

## 3. Four bounds for tangent solutions

Write \(\|\psi\|_\beta=\sup_{t\ge0} e^{-\beta t}|\psi(t)|\) for
\(0\le\beta<r\). Use a first variation tangent to the stable
set. Denote its values by
\((P,X,Y,\epsilon,\zeta)=(\delta p,\delta U,\delta R,\delta E,\delta Z)\)
and \(l=\delta\lambda\), a constant. The derivative equations are
\[
 \begin{aligned}
 P'&=RP+pY-6Z\zeta,\\
 FX&=RP+pY-D_E\epsilon/2-3Z\zeta-Wl/2,\\
 Y'&=-2RY+(D_{UU}X+D_{UE}\epsilon+zc_3Wl)/2,\\
 \epsilon'&=\zeta/d,\\
 \zeta'&=-R\zeta-\Omega^2\epsilon/d
   -YZ-\frac{D_{UE}X+(D_{EE}-6\Omega^2)\epsilon+z f_3 Wl}{6d}.
 \end{aligned}                                                 \tag{5}
\]
In the second line the coefficient of \(X\) is \(F=D_U/2\).
The first and second variations within a smooth stable family
are bounded in these coordinates for every fixed \(d>0\).
Indeed at a late cut the [local stable coordinates](halfline_interval.md#2-positive-end-test-and-orientation)
are smooth, the variations after subtracting the moving equilibrium
decay by the stable expansion, and the finite segment back to our
cut is regular. The frozen coordinates allow the equilibrium
to vary. We never assume that its derivatives vanish.

Set
\[
 \begin{aligned}
 W_*&=1/[1-\bar z(cM_*+fe_*)],\\
 A_0&=1+\bar z(AM_*+Be_*),&
 A_1&=\bar z(BM_*+Ce_*),&
 A_2&=20+\bar z(CM_*+D_3 e_*),\\
 B_1&=\bar d(BM_*+Ce_*)/6,& B_2&=\bar d(CM_*+D_3e_*)/6,\\
 \alpha&=a_*-JB_2/2>0,&
 C_*&=3h/(1-\delta)+\bar z J L_*/4 .
 \end{aligned}
\]
By Taylor's inequality \(W\le W_*\), the \(A_i\) bound
\(|D_{UU}|,|D_{UE}|,|D_{EE}|\) respectively and the \(B_i\)
bound \(|D_{UE}|/(6d),|D_{EE}-6\Omega^2|/(6d)\).
The angular energy identity from §2 therefore gives
\[
 \frac{d}{dt} S(\epsilon,\zeta)
 \le -\alpha S(\epsilon,\zeta)+Ih|Y|+B_1|X|+\bar d f W_*|l|/6 .
\]
This uses \(|\epsilon(\zeta+dR\epsilon/2)|\le JS^2/2\)
and holds in upper derivative form at zero. Also
\(|D_E\epsilon/2+3Z\zeta|\le C_* S(\epsilon,\zeta)\).
Indeed the leading term \(3(\Omega^2 E\epsilon+Z\zeta)\) is
bounded by Cauchy–Schwarz, and the error in \(D_E/2\) is at most
\(\bar z L_*/4\).

Let \(b\) be the column of the four norms
\(\|P\|_\beta,\|X\|_\beta,\|Y\|_\beta,\|S(\epsilon,\zeta)\|_\beta\).
The following matrix and column give simultaneous bounds:
\[
 \begin{aligned}
 T_\beta&=\begin{pmatrix}
 0&0&p_* /(r+2\sigma-\beta)&6I^2 h/(r+\sigma-\beta)\\
 R_+/F_-&0&p_*/F_-&C_*/F_-\\
 0&A_0/(4r+2\beta)&0&JA_1/(4r+2\beta)\\
 0&B_1/(\alpha+\beta)&Ih/(\alpha+\beta)&0
 \end{pmatrix},\\
 w_\beta&=W_*
  (0,\ 1/(2F_-),\ \bar z c/(4r+2\beta),\ \bar d f/[6(\alpha+\beta)])^t,\\
 b&\le T_\beta b+(0,0,|Y(0)|,S(\epsilon(0),\zeta(0)))^t+|l|w_\beta .
                                                                    \tag{6}
 \end{aligned}
\]
For the first row integrate \(P'-RP=pY-6Z\zeta\) backwards from
infinity. The kernel has norm at most \(e^{-r\tau}\) at time
\(t+\tau\), and (4) supplies \(e^{-2\sigma\tau}\) for the \(p\)
term and \(e^{-\sigma\tau}\) for the \(Z\) term. The second row
uses the energy constraint. Integrate the last two rows forward
with damping \(2r,\alpha\) respectively. This explains the
opposite signs of the weight in the forward and backward rows.

Require \(H_\beta=(1-T_\beta)^{-1}\) to exist and be entrywise
nonnegative. The checker uses exact elimination. Multiplication in
(6) now bounds all four norms by an explicit nonnegative linear
function of the three inputs \(Y,N,L_1\) of §1. Its first
component bounds \(|P(0)|\).

**Graph and orientation.** The energy constraint solves for \(U\)
by \(F>0\). In the resulting five-dimensional space with variable
angular constant, the local stable manifold has dimension four.
Indeed \(p\) supplies the one unstable direction at the positive
equilibrium as in the [positive-end test](halfline_interval.md#2-positive-end-test-and-orientation).
At any cut satisfying (1), the projection of its tangent onto
\((R,E,Z,\lambda)\) has trivial kernel by (6). Hence it is an
isomorphism, proving the local graph assertion. The same argument
works at every later cut using the same constants because the
corridor is invariant. Consequently \(p-\mathcal P(V)\) has the
same orientation as the late stable residual, positive on the
\(p\) direction with \(V\) fixed. Pulling back to the initial data
preserves this orientation. This gives (2) once the Hessian has
been bounded.

## 4. The Hessian from first variations

At the cut prescribe a straight line in \(V\) with velocity \(v\)
and lift to the local stable graph. Its second variation obeys
(5) with zero \(l\), zero input in the last two rows of (6), and
quadratic sources in the four equations. For a weight
\(0\le\beta<r/2\), take the first bounds from §3 and denote them
by \(p_1,x_1,y_1,n_1\). Put
\[
 e_1=Jn_1,\quad w_1=In_1,\qquad
 T_1=W_* L_1(c x_1+f e_1).
\]
For the four source norms in weight \(2\beta\) the following bounds
suffice:
\[
 \begin{aligned}
 f_p={}&2y_1p_1+6 w_1^2,\\
 f_x={}&2y_1p_1+3 w_1^2+
      (A_0x_1^2+2A_1x_1e_1+A_2e_1^2)/2+\bar z T_1,\\
 f_y={}&2 y_1^2+\bar z(Ax_1^2+2Bx_1e_1+Ce_1^2)/2+\bar z^2 c T_1,\\
 f_n={}&2y_1 w_1+\bar d(Bx_1^2+2Cx_1e_1+D_3e_1^2)/6+
            \bar d\bar z f T_1/3 .
 \end{aligned}
\]
These follow by differentiating (3) twice. For example the
second variation of \(2Rp=D+3Z^2\), after dividing by two,
brings \(2YP-3\zeta^2\) and minus half the Hessian of \(D\)
on \((X,\epsilon,l)\) into the \(FX_2\) equation. Its cross term
in \(l\) has absolute weighted norm at most \(\bar z T_1\).
The two other cross terms use \(W_U=zc_3 W,\ W_E=z f_3 W\).
The oscillator norm uses the reference \(R\) throughout. Its
forcing estimate for the second variation directly includes
\(2Y\zeta\).

For weights also passing the inverse check at \(2\beta\), a
valid \(\mathsf H\) is the **first entry** of
\[
 H_{2\beta}
 \left(\frac{f_p}{r-2\beta},\frac{f_x}{F_-},
       \frac{f_y}{2r+2\beta},\frac{f_n}{\alpha+2\beta}\right)^t. \tag{7}
\]
In particular the Hessian estimate uses no terminal second
variation. Boundedness of the lifted second variation is used
to justify the backwards integration. The quadratic forcing
need not decay, which is why the denominator for \(f_p\) lacks
the \(\sigma\) from the first row of (6).

## Replay and scope

Run from the problem directory with Python 3.9+ and SymPy.

~~~sh
python3 -B research/detached/general/finite_tail.py
~~~

The [rational checker](finite_tail.py) tries
\(\beta=0,.10,.15,.20,.25,.30\), keeping pairs with both
inverses verified. For the gradient each of the three input
coefficients can be minimized independently by linearity,
using (6) at either weight. For the Hessian it takes the minimum
of the **complete** quadratic forms (7). Each form has six
nonnegative coefficients, recovered by evaluation at basis
vectors and sums of two basis vectors. The checker rounds these
and the gradient coefficients up at denominator \(10^{12}\).
The displayed square in each row dominates all six coefficients
of one retained form.

Call `budget(h,dmax,r,R)` with the parameters
\(h,\bar d,r,R_+\) of §2. Only \(h\) is mandatory. Use exact
fractions or decimal strings. On the returned object,
`linear(Y,N,L)` and `quadratic(Y,N,L)` give \(\mathsf G,\mathsf H\)
at the three nonnegative inputs in §1. The latter is a full
second differential bound. For (2) evaluate the former on the
combined vector and the latter just on the first tangent.
Inputs for a class of cuts may use common outward upper and lower
bounds. A rejected radial corridor or matrix means this choice
did not certify entry.

These calculations control the infinite continuation conditional
on stable cut data. The [finite transport proof](finite_transport.md)
encloses the finite segment on selected rectangles. A uniform cap
over all nonconstant witnesses remains open.
The argument is outside Lean.
