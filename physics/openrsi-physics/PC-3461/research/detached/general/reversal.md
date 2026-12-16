# A strict counterexample at order eight

The proposed sign \(W_0\dot I_L<0\) is false. Here is a finite
counterexample independent of the [large-order argument](limit_sign.md).
It uses the [axis equations](../../../UNIFORM_SHOT.md) and the
[opposite-end identity](variation.md#all-three-derivatives-from-one-opposite-end-field).
No numerical guess about the number of branches is needed.

Use unit left slope, inward jets \(g=G_L,\ p=P_L,\ D=K/(2gp)\),
and the exact ray
\[
 \boxed{g=1/500,\quad j=D/p=1.94672598,\quad K=2gjp^2.}
\]
The integral variation in this example starts at the **right** end
and changes \((G_R,P_R)\) to \((e^tG_R,e^{-2t}P_R)\) at fixed \(K\)
and fixed right slope. As always, the other cap is allowed to become
singular and the integral extends to its moving position.

**Theorem.** There are at least three regular order-eight solutions
on this ray with positive inward \(W_L\), where \(W=G'''/G\).
One of them, with \(p=0.25385238051082804820538\ldots\) and
\(K=0.00050179611761146059897\ldots\), satisfies
\[
                 -.569<W_R<-.568,\qquad -466300<\dot I_L<-466000,\qquad
                 \boxed{W_R\dot I_L>0}.
\]
The sign is strict and persists on an open neighborhood in the
matched sheet. The numerical bounds use unit right slope for the
response and the mode, as in the original test. The axis choice matters.

## A short check for three intersections

The [verifier](reversal.py) uses Arb and the
[open-side test](../../../NODAL_DOMAINS.md#2-two-open-sets-for-each-order)
at four exact decimals, with the same \(g,j\) throughout.

| \(p\) | Order-eight side | Taylor steps |
|---:|:---:|---:|
| 0.253852370 | low | 301 |
| 0.253852375 | high | 286 |
| 0.253852420 | low | 292 |
| 0.253852650 | high | 269 |

The test gives strict sides. Throughout the segment \(K\) lies
in the admissible strip and \(3W_L/10=2(1-g)(p-g)-jp>0\).
Thus each of the three open gaps contains a non-affine match.
All have distinct \(K\). This alone contradicts the consequence
of the proposed rule for ray uniqueness. To show that the
response actually has the wrong sign we check one crossing
more closely.

## One simple downward crossing

Fix the following exact decimal and a symmetric interval around it,
\[
\begin{split}
 p_*={}&0.25385238051082804820538374587347415534685611764847\\
       &\phantom{0.}04228943808687606968166908214395369512939126055877,\\
 B={}&[p_*-10^{-84},p_*+10^{-84}].
\end{split}
\]
The two lines of digits concatenate. The [optional search](reversal_probe.py)
recovers this precision by secant refinement from a 15-digit guess.
Only the finite tests on the interval enter the proof.

### The terminal residual

In the increasing volume coordinate from the left write \(R=Q_x\).
At a common **fixed** \(x\) near the other cap form
\[
 y=(G,RG_x,R^2G_{xx}),\qquad t=Q/R^2,\qquad
 E(p)=R W/G_{xx}-h_{\rm reg}(y,t).
\]
Here \(h_{\rm reg}\) is the value of \(h\) on the regular *incoming*
germ at the right, with the displayed \(y\) prescribed at \(t\).
All these data are invariant under inward reversal and positive
slope normalization. In the verifier \(W\) and \(G_{xx}\) are both
divided by the same initial \(W_L\) for the integrations, so the
ratio is unchanged. The third entry of \(y\) uses the actual
\(G_{xx}\). The [axis contraction](../../../UNIFORM_SHOT.md#2-one-regular-equation-at-both-axes)
works with prescribed terminal \(t\) anywhere in \(|t|\le1/1024\).
For complex \(t\), integrate along its straight radius, or
parametrize that segment by \(ut\), \(0\le u\le1\). The same
bounds hold with the length replaced by \(|t|\). Thus the
inverse germ and the residual are holomorphic in the data wherever
the strict bounds below hold.

The verifier constructs the common cut by summing 387 positive
dyadic steps. On **all** of \(B\) it checks \(G,Q>0\) in the open
integration interval, exactly eight interior zeros of \(W\), and
at the cut
\[
 .002<-R<.003,\quad 0<t<1/80000,\quad W,G_{xx}>0,\quad
 y\in(.002,.003)\times(.19,.20)\times(.16,.18).
\]
A zero of \(E\) continues to a regular cap. Indeed all four
section variables agree there and the section scale can be
matched. On the short remaining segment \(|G_t|\le10/(1-28/1024)\)
keeps \(G>0\). The function \(d=R^2G_{xx}\) stays positive by its
linear equation, and \(|h+10/3|<.2\) keeps the mode nonzero.
The conserved positive \(K\) ensures \(P>0\) by the axis equations.
Thus no nodes or further boundary conditions are omitted.
In particular the right slope \(\kappa\) is less than .004, since
\(|\partial_t\log|R||\le14/(1-28/1024)\) on the short remaining
segment. The sign failure here starts the integral variation at
the smaller-slope end.

### Enclosure of the derivative

The Taylor recurrence and the tail inequalities of
[the half-profile verifier](../../../ODD_PEAKS.md) are used at
every step. The real run uses the [node counter](../../../nodal_shoot.py)
and degree 112. A separate Acb run of degree 108 uses the **same**
step lengths on \(|p-p_*|\le r=10^{-46}\). In that run the tail
bounds use complex absolute values, enclosing each disk error by
a square in the real and imaginary parts. The coefficient
inequalities are unchanged by the complex triangle inequality.
The power series are holomorphic in \(p\) by the recurrence and
the majorants. Equivalently their partial sums are locally bounded
and converge pointwise, including at the end of each time step.
Inverses in the recurrence are separated from zero by the tail
test. This gives \(|y_i|<1,\ |t|<1/80000,\ |R W/G_{xx}|<4\)
on this complex disk. In particular \(|E|\le8\) there.

For the two real endpoints of \(B\) the degree is increased to 150.
To evaluate \(h_{\rm reg}\), first find a trial triple at the
axis. No precision assumption on this iteration is used. The code
checks that its absolute entries are below one. It evaluates its
forward series for \((G,a,d,e)\), with \(a=RG_x,\ d=R^2G_{xx},\
 e=dh\), through degree 50 by equation (4) of the axis contraction.
Each series has sup norm at most 320 on \(|t|\le1/1024\). Its
error at the cut is bounded by
\(320(1024|t|)^{51}/(1-1024|t|)<10^{-90}\).
Including this error, the first three values reproduce the desired
data to within \(10^{-80}\) per entry and \(d>1/10\).
In the inverse contraction the inhomogeneous data are weighted by
\(2,10,80\), the output \(h\) by 4, and the contraction constant
is below \(1/8\). The change in \(h\) is therefore at most
\(4\cdot10^{-80}\), which the code adds to the enclosure.

The resulting strict enclosures are
\[
 2.6422\cdot10^{-63}
 < E(p_*-10^{-84}),\ -E(p_*+10^{-84})
 < 2.6424\cdot10^{-63}.
\]
Cauchy's bound on a disk of radius \(r/2\) about each point of
\(B\) gives \(|E''|\le64/r^2\). Thus the secant slope enlarged by
\(128\cdot10^{-84}/r^2\) encloses the derivative on all of \(B\).
The verifier obtains
\[
              -2.643\cdot10^{21}< E'(p)<-2.642\cdot10^{21}.
\]
This is the derivative of the chosen terminal residual with respect
to \(p\). Its magnitude depends on the cut. It is **not** a numerical
estimate of the physical integral response.

### From the residual to the integral sign

The right exponent angle \(\tau_R\) and \(E\) define the same
regular outgoing hypersurface before pullback to the left data.
Both are submersions there. This follows from the
[section and cap coordinates](../zero_sturm.md#why-this-is-the-angular-test)
and the nonzero \(G_{xx}\) on the short cap. This also works for
the variable section \(t\), by including the flow direction,
since the section is transverse. Both functions vanish along the
regular flow. Thus at the match \(dE=c\,d\tau_R\) for a continuous
nonzero multiplier all the way along the short regular cap.

To fix its sign use the [singular cap expansions](../../../ADS_SPHERE.md#2-singular-cap-coordinates).
Set \(z=x_R-x\), and vary the exponent angle at fixed endpoint
and fixed slope \(\kappa=-Q_x(x_R)>0\). At a regular reference
solution
\[
 \partial_{\tau_R} G=\frac{G_R}{\sqrt3}\log z+O(1),\qquad
 \partial_{\tau_R} W=-\frac2{\sqrt3 z^3}+o(z^{-3}).
\]
The differentiated bounds follow by the Euler derivative argument
in [the moment calculation](support.md#three-weights-for-a-single-potential-variation).
The other contributions to the derivative of \(E\), including
the inverse regular germ, are \(o(z^{-3})\) since the derivatives
of \(y\) involve at most two warp derivatives and the germ is
analytic at \(t=0\). Thus
\(c\sim 2\kappa/(\sqrt3\,G_{xx}(x_R)z^3)>0\) towards the cap.
Continuity and nonvanishing give \(c>0\) at the common cut as well.

The size of this multiplier can also be bounded. Write
\(C=6G-2,\ H=1-2Ct,\ d=R^2G_{xx},\ h=RW/G_{xx}\) along the
short regular segment, with \(h_d=\partial_d h_{\rm reg}\).
The equation for \(h\) is
\[
 h_t=\frac{-3h-10+t(Ch-Gh^2)}{tH}.
\]
At fixed \(t\), differentiate the difference between this equation
and the derivative of the graph \(h_{\rm reg}(y,t)\) along the shot.
The difference vanishes on the graph, so its linearization there
is the derivative in \(h\) times the graph error. Only the third
component of \(y_t\) depends on \(h\), with derivative \(Gd/H\).
Consequently
\[
 \frac{c'}{c}=-\frac3t+\frac{-5C-2Gh-h_d Gd}{H},\qquad
 \frac{d'}{d}=\frac{2C+Gh}{H}.
\]
Since \(z\sim\kappa t\), the cap asymptotics just proved give
\(\lim_{t\downarrow0}t^3 c(t)d(t)=2/\sqrt3\).
Hence, at the cut,
\[
 c(t)=\frac{2}{\sqrt3\,t^3d(t)}\exp(-A),\qquad
 A=\int_0^t\frac{3C+Gh+h_d Gd}{H}\,du ,
\]
where the integrand is evaluated at \(u\). We have \(0<G<.004\)
by the axis derivative estimate above, so \(H\ge1,\ |C|<2\).
Thus \(|d'/d|<5\) and \(0<d<.19\). The inverse contraction gives
\(|h_d|\le(4/80)/(1-1/8)<1\), whence \(|A|<7t\).

Increasing \(p\) at fixed \(j\) increases both log jets at
the same rate. Equation (5) of the [variation proof](variation.md#all-three-derivatives-from-one-opposite-end-field)
therefore yields, in unit right slope,
\[
        \dot I_L=2\sqrt3\,p\,E'(p)/c
                =3p\,t^3d(t) E'(p)\exp(A)<0 .
\]
The right inward mode is \(W_R=-10d(0)/3\), with
\(|\log(d(0)/d(t))|<5t\). The verifier now bounds both numbers
as stated. This proves strict reversal. The
implicit function theorem gives persistence for nearby rays.
Neither this proof nor three intersections imply a detached family.

## Numerical check from the opposite direction

As a separate check, [the probe](reversal_probe.py) recovers
\(G_R\simeq0.00226615786231775,\ P_R\simeq0.197602573372451\)
from the regular cap. It then shoots **from the right** in unit
inward coordinates. It takes central differences at
\(\eta=\pm10^{-42}\) in the specified variation, using the same
volume mesh for both shots. With \(x=0\) at this initial axis
and \(R=Q_x\), the field equations give
\[
  \int_0^x P/G\,du=QG_x/G+4x/3+(1-R)/3 .
\]
To the derivative of this primitive at fixed \(x\) we add
\((p/g)(-\delta Q/R)\), which tends to the endpoint contribution
as the cut approaches the left axis. Here \(p/g\) is the limiting
left density and \(-\delta Q/R\) tends to the variation of the
length. This calculation bypasses the residual multiplier \(c\).

| First mesh point with \(-R/\sqrt Q\) above | Estimated \(\dot I_L\) |
|---:|---:|
| \(10^3\) | −475370.38 |
| \(10^5\) | −466089.57 |
| \(10^7\) | −466088.67422 |
| \(10^9\) | −466088.67413 |

These are numerical checks only. The certified bounds come from
the interval argument above.

## Reproduction

Run from the project root with python-flint and assertions enabled.

~~~sh
python3 -B research/detached/general/reversal.py
~~~

For the optional numerical check use

~~~sh
python3 -B research/detached/general/reversal_probe.py --reverse
~~~

The verification uses interval arithmetic and written analytic
arguments. There is no Lean proof of this certificate.
