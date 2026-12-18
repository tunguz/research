# Two explicit regions of positive half-line derivative

Use the regular stable half-lines and orientation of
[the limiting criterion](curvature_extremes.md). Write
\[
 1/3<m<1/2,\quad K=8m^3(1-m)^2(1-2m),\quad
 \gamma^2=3m-1,\quad L_0=2(1-m),\quad J_0=2(1-2m).
\]
In unit inward jets \((g,P,D)\), put
\[
 M=\log\frac{m^3L_0}{g^2P},\qquad
 X=\partial_P+2(1-g)\partial_D,\qquad K=2gPD .
\]

**Theorem 1.** On any such stable half-line,
\[
               M\le \gamma^2/10000\quad\Longrightarrow\quad X\Phi>0 .
\]
The condition uses only the volume gap at the axis. It applies to
both signs of the initial curvature.

**Theorem 2, computer-assisted.** If \(0<\gamma\le(11/64)^2\)
then \(X\Phi>0\) on **all** regular stable half-lines, without
any volume-gap condition. See [§5](#5-the-whole-upper-strip).
For larger \(\gamma\), a larger gap is outside these two tests.

The comparison uses a positive forcing in the volume variation.
Even at very small \(\gamma\), the angular forcing stays bounded away
from zero when the direction is normalized by \(P\). In particular
the argument need not control many revolutions by resolving their phase.
The [rational checks](halfline_comparison.py) in §§1–4 use no ODE integration.
Section 5 also uses a finite interval ODE calculation. Both proofs
are outside Lean.

## 1. Control from the volume gap

Put \(\mu=\gamma/100\le0.00708\). First use proper distance \(s\),
\(q_*=\sqrt Q\), \(r=(\log q_*)_s\) and
\[
 u=\log(G^2P/(m^3L_0)),\qquad v=-\tfrac12\log(P/(mL_0)),\qquad
 D_*=6m e^{u/2+v}+L_0e^{-u/2-3v}+J_0e^{-u/2+3v}-4 .
\]
Here \(P\) in the functions denotes the evolving field. The
[volume equations](../../../ADS_JACOBI.md#1-reduction-at-fixed-u) give
\[
 r_s=3G-1-r^2,\quad
 2r u_s=D_*+u_s^2/4+3v_s^2,\qquad
 (q_* v_s)_s=-q_*D_{*v}/6 .
\]
Since \(u_s/q_*\) decreases to zero, \(-\mu^2\le u\le0\).
Also \(G<1\) by the maximum test on
\((Q(\log G)_x)_x=2G-2+P/G\), including the regular left axis.

On \(0<s\le1/2\),
\[
 0.91/s\le\cot s\le r\le\sqrt2\coth(\sqrt2s)\le1.17/s.
\]
Indeed \(q_*\) has a simple zero and the scalar second-order
comparisons apply. The upper bound gives
\(q_*(z)/q_*(s)\ge(z/s)^{1.17}\) for \(0<z<s\), hence
\(u_s\le2.17\mu^2/s\) by integrating the monotonicity above.
It follows that
\[
       D_*+3v_s^2\le 5.08\mu^2/s^2,\qquad |v_s|\le1.34\mu/s .
\]
For the second inequality use convexity,
\(D_*\ge2\gamma^2 u\ge-\mu^2\).

We claim \(|v(1/2)|\le2.1\mu\). In fact
\(D_{*vv}\ge2e^{v-\mu^2/2}+9e^{-3v}\ge5\) by minimization,
and \(|D_{*v}(u,0)|\le3.01\mu^2\). Thus
\(D_*\ge2.4v^2-1.01\mu^2\) and \(|v(1/2)|\le3\mu\).
In this smaller range \(D_{*vv}\ge11e^{-9\mu-\mu^2/2}>10.3\),
so the coefficient \(2.4\) can be increased to \(5\), proving the claim.

Set \(l=\log(1/(2s))\). Now
\[
 |v(s)|\le\mu(2.1+1.34l),\qquad
 |D_{*v}|/6\le3.5\mu(2.11+1.34l)e^{0.029l},
\]
using \(D_{*vv}\le20e^{3|v|+\mu^2/2}\).
Integrate the regular equation for \(v_s\) using
\(q_*(z)/q_*(s)\le(z/s)^{0.91}\), and integrate once more to
\(s=1/2\). With \(a_1=1.91-0.029,\ a_2=2-0.029\), this gives
\[
 |v(0)-v(1/2)|\le
 \frac{3.5\mu}{4a_1a_2}
  \left(2.11+1.34(1/a_1+1/a_2)\right)<0.84\mu .
\]

## 2. Bounds in canonical time

Use [canonical time](../../../ADS_CANONICAL.md#1-coordinates-and-criterion)
with scale \(d=1\). Set
\[
 a=3m/(4-2m),\quad b=a^2/6+1/8,\quad \rho=1/2-a/3,\quad
 e=v+au/3,\quad \chi=ae-bu,\quad dt=e^\chi ds,\quad
 R=(\log(e^\chi q_*))',\quad p=u',\quad y=e' .
\]
Here primes mean \(t\)-derivatives and both times start at the axis.
Write \(F=e^{-2\chi} D_*\) in \((u,e)\). Then
\[
 R'=F_u/2-R^2,\quad p'=(F-3y^2)/2=Rp-3y^2,\quad
 y'=-Ry-F_e/6,\quad 2Rp=F+3y^2 .                           \tag{1}
\]
In particular \(|e(0)|\le3\mu\), and \(p(0)=y(0)=0\).
At the origin \(F=F_e=F_{ue}=0,\ F_u=2\gamma^2,\
 F_{ee}=6\Omega^2\), where \(\Omega^2=6-8m\).
On \(-1/20000\le u\le0,\ |e|\le0.043\), use the rational bounds
\[
  0.7\le F_{uu}\le1.1,\qquad |F_{uue}|\le1.1,\qquad
  |F_{uee}|\le5.3,\qquad |F_{eee}|\le75 .                    \tag{2}
\]
These follow by splitting \(m\) into 32 equal parts and using
\(1+x\le e^x\le 1/(1-x)\) on each exponential.

Put \(B=F-2\gamma^2 u+3y^2,\ \tau=\min(t,1/\gamma)\).
As long as \(|e|\le6\mu\), Taylor expansion gives
\[
 B\ge0.91(3\Omega^2 e^2+3y^2),\qquad
 B(0)\le93\mu^2,\qquad |F_u-2\gamma^2|\le97\mu^2 .
\]
For the first estimate bound \(|F_e(u,0)|\le0.55u^2\)
against the \(0.35u^2\) term and the cubic cost by
\((75/6)\,0.043e^2\). For the last use
\(1.1\mu^2(1+|e|)+2.65e^2\).
Comparison in the first equation of (1) gives
\[
                   0.99/\tau\le R\le1.34/\tau,
\]
using the simple zero at \(t=0\) and the two comparison rates
\(0.99\gamma,1.01\gamma\).
Since \(B'=(F_u-2\gamma^2)p-6R y^2\), we have
\(B\le93\mu^2+97\mu^4<94\mu^2\), which closes the bootstrap.
As before \(p/(e^\chi q_*)\) is nonincreasing. Integrate it on
\([t-\tau,t]\) using \(R(z)\le1.34/(z-t+\tau)\) to get
\(p\le2.34\mu^2/\tau\). Thus
\(B=2Rp-2\gamma^2u\le8.3\mu^2/\tau^2\). In summary,
\[
\begin{array}{c|ccc}
 & |e| & |y| & (F_e^2/(4\Omega^2)+9y^2)^{1/2} \\
 0<t\le1 & 4.2\mu & 5.6\mu &20\mu \\
 t\ge1 & 1.24\mu/\tau & 1.67\mu/\tau & 6\mu/\tau
\end{array}                                                    \tag{3}
\]
lists upper bounds. The last column uses
\(|F_e|\le1.10(6\Omega^2)|e|+0.55\mu^4\), by (2) and the
first column, so the norm is at most
\(1.10\sqrt{3B/0.91}+0.2\mu^4\).

## 3. A positive comparison for the varying angular constant

Take \(\delta=P X\) using the axis value of \(P\). **Freeze the
reference \(m\)** and all coordinate constants while varying the
physical angular constant. In the potential, only the coefficient
\(J_0\) changes explicitly. Its variation and the exponential it
multiplies are
\[
 \eta=J_0\,\delta\log K=J_0+4(1-g)\frac{gP^2}{m^3L_0^2},
 \qquad W=\exp(cu+fe),\qquad c=3\rho-2+2b,\quad f=3-2a .
\]
Here \(\eta\ge1.8\) since at the axis
\(g=m e^{\rho u+e}\), \(gP^2/(m^3L_0^2)=e^{(2-3\rho)u-3e}\)
and \(|e(0)|\le3\mu\). We have \(|c|\le0.67,\ 0<f\le2.4\)
and \(0.93<W<1.08\) by (3).

Let \((U,A,E,Y,V)=\delta(u,p,e,y,R)\) at fixed \(t\).
Initially \(U=1, E=-\rho, A=Y=0\), and \(V=O(t)\) by the regular
axis expansion \(R=1/t+O(t)\). Differentiating (1) gives
\[
\begin{aligned}
 A'&=(F_uU+\eta W)/2 + \Delta,\quad \Delta=F_e E/2-3yY,\\
 V'&=-2RV+(F_{uu}U+F_{ue}E+c\eta W)/2,\\
 Y'&=-RY-yV-(F_{ue}U+F_{ee}E+f\eta W)/6.
\end{aligned}                                                 \tag{4}
\]
Use \(N=(\Omega^2 E^2+Y^2)^{1/2},\ H=2\gamma^2 U+\eta,\
 \ell=\max(1,\tau)\). We prove by continuation that
\[
 H/4<A'<3H/4,\qquad N<4\ell H+16\mu\ell U.                    \tag{5}
\]
At the axis \(N\le0.74\), and the first two terms of \(A'\)
in (4) lie between \(0.465H\) and \(0.54H\) whenever \(U>0\).
Thus (3) gives both initial strict bounds. In (5), \(U,H\)
increase and \(U\ge1\).

By (2) and (3), \(|F_{ue}|\le23\mu\) up to time 1 and
\(|F_{ue}|\le6.7\mu/\tau\) later. Indeed
\(|F_{ue}|\le1.1\mu^2+5.3|e|\), with \(\mu\tau\le1/100\).
Since \(N\le4.12\ell(U+\eta)\) within (5), the forcing in the
\(V\) equation is bounded by \(0.8(U+\eta)\).
Its forward kernel integrates to at most \(\tau\) by \(R\ge0.99\gamma\)
and \(R>0\). Hence
\[
 |V|\le0.8\tau(U+\eta),\qquad
 N'\le\frac{|F_{ee}-6\Omega^2|}{12\Omega}N+
       |F_{ue}|U/6+|yV|+0.45\eta .                            \tag{6}
\]
The latter uses \(|EY|\le N^2/(2\Omega)\) and holds for the
upper derivative at a zero of \(N\).

Up to time 1, \(U\le1+3H/8\le0.94H\) from (5).
By \(|F_{ee}-6\Omega^2|\le5.3\mu^2+75|e|\), (6) gives
\(N'\le19\mu N+0.54H\), so
\[
            N\le e^{19\mu}(0.74/1.8+0.54)H<1.1 H .
\]
For \(t\ge1\), (6) gives
\[
       N'\le (6\mu/\tau)N+2.5\mu U+0.46H .
\]
On \([1,1/\gamma]\) the growth factor is at most
\(\exp(6\mu\log(1/\gamma))\le1.023\). Consequently
\(N\le1.6\tau H+2.6\mu\tau U\) there.

For \(t\ge1/\gamma\), both \(Z=U,H\) satisfy
\(Z''\ge\gamma^2Z/2\) and \(Z'\ge0\) by (5).
Thus \(Z(s)\cosh(\gamma(t-s)/\sqrt2)\le Z(t)\) for
\(1/\gamma\le s\le t\). It follows that
\[
 e^{6\mu\gamma(t-s)}Z(s)\le1.01 Z(t),\qquad
 \int_{1/\gamma}^t e^{6\mu\gamma(t-s)} Z(s)\,ds
 \le\frac{2Z(t)}{\gamma(1/\sqrt2-6\mu)}<3.02\tau Z(t) .
\]
For the first bound use \(\log\cosh x\ge x^2/4\) on \([0,1]\)
and convexity beyond 1. Hence
\(N\le3.1\tau H+10.3\mu\tau U\). This improves the norm bound
in (5). Finally (3) gives \(|\Delta|\le22\mu H\) up to time 1
and \(|\Delta|\le6\mu(4H+16\mu U)\) thereafter.
Both are below \(0.18H\), using \(\mu^2 U\le H/20000\).
This improves both bounds on \(A'\), proving (5) globally.

## 4. Orientation

At late times \(A\) is positive and comparable to \(H\) for each
fixed \(K\). Indeed \(A^2\le1.5 HU\) by integrating (5) against
\(2A\), hence \(H'/H\le\sqrt3\gamma\). Integrating the lower
bound in (5) over the preceding unit interval gives
\(A\ge e^{-\sqrt3\gamma}H/4\). Also \(H\to\infty\) and
all the varied state coordinates are \(O_K(H)\) by (5) and (6).

Take the [oriented stable residual](../../../TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n)
at a late cut. Its first term is \(u_s=e^\chi p\), whose variation
is \(A+o_K(H)\). The graph term contributes \(o_K(H)\), since
its state derivatives tend to zero at equilibrium and the parameter
derivative is bounded for fixed \(K\). The regular state coordinates
there are smooth functions of the canonical variables and \(K\).
Taking the cut at fixed canonical time changes no sign, since the
residual vanishes identically along the reference trajectory.
Thus the varied residual is positive sufficiently late. The scalar
transport equation for the residual preserves this sign back to
the defining incoming cut. Since \(P>0\), this proves \(X\Phi>0\).

## 5. The whole upper strip

Take \(d=\gamma\le(11/64)^2<0.03,\ z=d^2\) and switch to
[scaled canonical variables](../../../ADS_INNER.md#1-a-compact-scaled-domain)
for this section. In particular
\[
 U=u/z,\quad E=e/z,\quad M=-U,\quad dt=d e^\chi ds,\quad
 R=(\log(e^\chi q_*))',\quad p=U',\quad Z=d E',\quad
 D=F(zU,zE)/z^2 .
\]
These letters now denote the state. Write
\[
 B=Z+dRE/2,\quad \mathcal X=U+.75zE^2,\quad Y=p+1.5dEB .
\]
Keep the initial jet direction \(X\) and \(\eta\) from §3. For
a nonconstant stable cap use \(\delta=z^2 P X/\eta\), once more
freezing the reference coordinates. Thus
\(\delta K=z^2m^3L_0^2\). The explicit variation of \(D\)
is exactly \(W=\exp(z(cU+fE))\).

### The germ

By the [stable corridor](../../../STABLE_CORRIDOR.md#2-a-scalar-comparison-on-the-inner-box),
every such cap starts with \(-10\le U_i\le0,\ |\sqrt d E_i|\le1.75\).
We use its bounds on the whole trajectory. In particular
\[
 0\le M\le10,\quad |E|\le2.2/\sqrt d,\quad |Z|\le3.7/\sqrt d.
\]
Indeed on \(t\le1/4\) use
\(8.65E^2+3Z^2\le1.04(47+36.75/d)+20\). Thereafter the
bound on the same sum is \(2(4.084)(10)(8.042)+20\).
Thus \(0.966<W<1.035\), and at the axis \(\eta>2.9\) by
the formula of §3, using \(|u_i|\le.009,\ |e_i|\le.0091\).
The [inner derivative bounds](../../../ADS_INNER.md#1-a-compact-scaled-domain)
apply. In particular
\[
 |D_U|\le8,\quad
 |D_E|\le53/\sqrt d,\quad
 |D_{UE}|\le z(11+1.4|E|),\quad
 |D_{EE}-6\Omega^2|\le z(14+68|E|).
\]
Here \(D_U\le2\) by the stable corridor and \(|D_U-2|\le.87 M+1.1zM|E|+.7z E^2\).
On \(0<t\le1.5d\), comparison in \(R'=D_U/2-R^2\)
gives \(.99/t\le R\le1.01/t\).

At the axis
\(\delta U=z/\eta,\ \delta E=-\rho z/\eta,\
 \delta p=\delta Z=\delta R=0\), interpreting the last value
as a limit. Write \(N=(\Omega^2(\delta E)^2+(\delta Z)^2)^{1/2}\).
Through \(t=1.5d\) one has
\[
  0<\delta U\le1.5z,\qquad |\delta R|\le2d^3,\quad N\le1.3z .
\]
To see this, bootstrap these inequalities. In the equation
\(p'=(D-3Z^2)/2\),
\[
 |\delta p'-.5|
 \le .018+4(1.5z)+
 \sqrt{(26.5/1.82)^2+11.1^2}\,1.3 d^{3/2}<.15 .
\]
This improves the bound on \(\delta U\). The forcing in
\(\delta R'+2R\delta R=(D_{UU}\delta U+D_{UE}\delta E+zcW)/2\)
has magnitude below \(1.1z\), so integration improves its bound.
Finally \(Z'=-RZ-D_E/(6d)\) implies
\[
 N'\le \frac{d(14+68|E|)}{12\Omega}N+
       \frac{d(11+1.4|E|)}6|\delta U|+|Z\delta R|+.42d
       <.53d .
\]
The starting norm is at most \(.26z\), which closes the bootstrap.

At \(t=1.5d\), define \(S=R-1/t\) and
\[
 A_*^2=t\big(\Omega^2(\delta E)^2+(\delta Z+dR\delta E/2)^2\big).
\]
The resulting enclosures used by the checker are
\[
 0\le\delta\mathcal X\le2z,\quad
 .375d\le\delta Y\le1.125d,\quad
 |\delta S|\le4d^3,\qquad A_*\le4d^{5/2}.                    \tag{7}
\]
For example \(dR\le.68\), so
\(|\delta Y-\delta p|\le11d^{5/2}\) by the product rule.
For positivity of \(\delta\mathcal X\) use
\(\delta U\ge.35(1.5d)^2/2\).

### Transfer to a cone

Retain the [projected strip checker](../../../PROJECTED_STRIP.md#2-the-calculation)
for the state. Use all 11 bins of width \(1/64\) covering
\(0\le\sqrt d\le11/64\), with the full box from the germ and
\(\lambda=1\). Remove the prior early acceptance near \(U_i=0\).
Replace its tangent data by (7). The [slow differential
inclusions](../../../ADS_INNER.md#4-differential-enclosures)
still apply with just these additional contributions:
\[
\begin{array}{c|c}
 \text{quantity} & \text{extra term or upper bound}\\
 \delta Y' & W(1-zfE/2+.75z^2 c E^2)/2\ \in[.48,.52]\\
 \delta S' & zcW/2\ \in[-.4z,.4z]\\
 A_*' & \le .42d\sqrt t
\end{array}
\]
Indeed \(Y'=D/2-ED_E/4+.75zR'E^2\).
For the first range put \(b=zfE\), so \(|b|\le.0276\) and
\(0\le zcU\le.0061\). Use monotonicity of
\(e^b(1-b/2)\) on this interval. For the norm use
\(|dfW/6|\le.42d\) in the second component.
The \(\delta Y'\) term is added in both the complete step and
midpoint enclosure. All rounding and subdivision conventions of
the original program are retained.

Instead of its final tangent test, use the first row of the
[uniform cone](../../../ALL_CONE.md) with its original state guards.
Write
\[
 h=m(1-m)/(2-m),\quad L=(1-1.5hM)/\sqrt{1-hM},\quad
 D_1=\delta Y+L\delta\mathcal X .
\]
The checker encloses the square root by \([.85,1]\) for \(M\le2\)
and requires \(D_1>0\) and
\[
 |\delta\mathcal X|<8.49D_1,\quad |Y\delta R|<4D_1,\quad
 \sqrt M(A_*/\sqrt t+.75d |E|\,|\delta R|)<19.49D_1 .
\]
These imply the cone conditions since
\(25.1-14.9\sqrt2>4\) and \(\delta B\) differs from the sheared
variation in \(A_*\) by \(d E\delta R/2\).

The [cone calculation](../../../ALL_CONE.md#2-the-cone)
keeps its strict signs. Before normalization of the variation,
the above extra \(\delta Y'\) term enters \(D_1'\) unchanged.
The \(\delta\mathcal X\) equation has no extra term. The
\(Y\delta R\) equation gains \(YzcW/2\), of magnitude below
\(.01\) since \(Y\le3\) by that cone's state estimates. The
angular vector \((\xi,\nu)\) gains
\((0,\sqrt M\,dW(-f/6+zcE/4))\) in its derivative, of norm
below \(.03\). Both are strictly dominated by the corresponding
cone widths times \(.48\). Thus \(D_1\) grows positively at
least exponentially with rate \(.10\).

For clarity on the orientation, the added constant parameter is
a zero eigenvalue at the equilibrium. In the [regular graph
coordinates](../../../TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n)
a tangent with zero normal has bounded state variation, by smooth
dependence of the stable graph and equilibrium. A nonzero normal
grows like a nonzero signed multiple of \(e^t\) and has the
sign of \(\delta\Phi\). After division by this normal, the
state variation tends to the unstable eigenvector normalized to
have positive unit normal. Indeed in the variational equation the
other block has limiting eigenvalues with nonpositive real parts,
so division subtracts the limiting rate 1 and gives an exponentially
stable inhomogeneous equation with a convergent input.
At equilibrium that unstable vector has \(\delta p=\delta U>0\)
by the energy in (1) in scaled variables, and
\(D_1=\delta p+\delta U>0\). Hence the positive growth just
proved forces \(\delta\Phi>0\). The constant cap was already
included in Theorem 1.

### Replay

With Python 3, SymPy and Clang C++20, run from the repository root

~~~sh
python3 -B research/detached/general/halfline_comparison.py
~~~

The final line here was

~~~text
PASS positive varying-K cone, 7831 tangent tests, 3211 exclusions, 3998511 trial steps
~~~

Use `--source` to print the generated translation unit. This
replay uses the previously proved stable-corridor initial bounds
and uniform cone inequalities as inputs.
