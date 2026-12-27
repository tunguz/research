# The actual family through the five-return seed

[Profiles](profiles.py) · [Moving section](transfer.py) · [Transient and induction](close_window.py) · [Certificate](certificate.json)

Assume the corrected RT background and optical identities, the
[Stage 2 spectral result](../../spectral-independent/README.md),
[fixed-clock gauge and regularity identities](../../retention-independent/graph.md),
the [all-phase field bounds](../boundary/README.md), and the new
[base](../flow/base.json) and [small](../flow/small.json) ray comparisons.
For the prescribed family, let \(f\) denote the RT wave on the rising
turn and \(W_j=(-1)^j w(jT,\cdot)\). Put \(t_j=\eta p\mu^j\) with
\(\eta=\Lambda D\), where \(D=\mathcal J W_1^{\rm tr}\) is the optical
trial and \(V=\mathcal J^{-1}v\) is the actual growing profile.
Use the first \(n\) with \(|t_n|\ge U\), taking
\(U=.0003322\) for \(p>0\), \(U=.0003624\) for \(p<0\).
On \([-3.39,3.11]\,10^{-90}\setminus\{0\}\) the calculation gives

* \(n\ge44\) and \(U/\mu\le |t_{n-1}|<U\).
* \(E_{n-21}<5\,10^{10}\) and \(E_{n-5}<.00734\), where
  \(E_j=\|W_j-f-t_jV-t_j^2Q_2\|_{q_w}/t_j^2\).
* Through \((n-i)T,\ 4\le i\le10\), the differences of boundary
  \(Q,q,k\) from the signed RT traces at equal physical time are below
  \((1.7\,10^{-7},8.5\,10^{-8},1.1\,10^{-6})/100^{i-4}\) for either sign.

The [next comparison](../reset/README.md) starts at \(n-5\).
The zero parameter uses the RT solution directly.

## Reproduction

Run from the repository root after regenerating the independent inputs.

~~~sh
.venv/bin/python -B review/escape-independent/window/profiles.py
.venv/bin/python -B review/escape-independent/window/transfer.py
.venv/bin/python -B review/escape-independent/window/close_window.py
.venv/bin/python -B -m pytest -q -p no:cacheprovider review/escape-independent/window
~~~

Add `--write` to each script in order to issue new records. The
arithmetic uses Python integers and fractions and Arb enclosures via
python-flint. Tests include an alternative 32768-cell enclosure.
The scaled wave substitution, existence and continuation arguments
and differentiations below are analytic steps. The code checks their
bounds. No legacy Stage 4 solution enclosures enter the calculation.

## 1. Profiles, derivative residual and signed response

Use \(q_w\) given by linear interpolation of the
[129 integers](../weight.json) divided by 10000, at \(j/128\).
Check \(1/41<q_w<.53\). Thus \({\rm Lip}(q_w)<68\). For lower bounds
take both endpoints rounded outward on a \(2^{-96}\) grid in knot
coordinates, clipped to the domain, and all included knots.
For the trial and quadratic template use
\((2+x\partial_x)n\) on the raw dyadic Chebyshev coefficients.
The polynomial \(P\) for the initial base already represents the wave.
Reconstruct the true turn using the
[independent chart](../../trial-independent/chart.md) on the original
RT coefficients. On \(N=65536\) cells in polar angle, the chord error
of a midpoint series \(\sum c_j\cos(j\theta)\) is at most
\(\pi^2\sum j^2|c_j|/(8N^2)\). Add the uniform remainder once.
Every cell here includes both endpoints.

Write \(x=Y(\xi)\) and \(J=-Y'\). Let \(\rho=e^{-2\pi\nu}\),
\(a=1-Y(\rho)\), \(\tau_*=-\log a,\ E=e^{-T}/a\), and
\(y=(Y(\rho\xi)-Y(\rho))/a\). At the half-turn the density is
\(L=e^{-T}J(\xi)/(\rho J(\rho\xi))\), the wave is \(-f(x)\).
With \(A=w_{*,s}(0,\cdot),\ C=A+f+xf'\), the chart bounds give

\[
 \|A\|_{q_w}<132,\quad \|C\|_{q_w}<77,\quad
 \sup \sqrt2/(J^2q_w(Y))<105,\quad
 \sup \rho J(\rho\xi)/J(\xi)<.817 .
\]

The last expression is the derivative of the backward foot.
The third embeds the anchored Stage 2 space into the weighted norm.
The trial and \(Q_2\) have weighted norms below \(3.0824,.192\) and
ordinary derivative norms below \(29.4,6\). The physical value and
slope errors for \(P\) are below \(2\,10^{-39},10^{-34}\).

For variations \(l=\delta L,\ m=\delta M,\ I(y)=\int_0^y l\),
the fixed-clock response before reversal is
\[
 E m/L^2+2f l/L+(f'I(y)-C I(1))/E .
\]
In the trial direction add the trial multiplier times \(W_1^{\rm tr}\)
and differentiate with respect to \(\xi\) using \(I_\xi=l y_\xi\).
The four [transport errors](../../trial-independent/transport.md)
are charged after the chain and product rules, with both integrals
bounded by the value error of \(l\). Division by \(\min J\) proves
\(\|((P_*-m_*)W_1^{\rm tr})'\|_\infty<2.35\,10^{-13}\),
where \(P_*\) includes reversal and \(m_*\) is the trial multiplier.

For the terminal homogeneous response use \(\zeta=l/L\).
Split the two integrals so their coefficients are \(f'-C,-C\)
in measure \(dx=L\,dy/E\). Use the two bounds from the new base
input column on each incident closed \(y\)-cell. In each prefix
and suffix include the entire angular cell containing the evaluation
point, with \(x\)-length bounded by the difference of endpoint samples
plus twice the remainder. Divide by the weight lower bound for the
whole image. This costs less than 1410. The input column covers the
whole terminal slab, including the crossing.

## 2. Differentiation bounds

The fixed-label variables are \((Z,M)=(\log L,M)\) with
\(H_j f(y)=\int_0^1 t^j f(ty)\,dt,\ K=H_0L,\ E=K(1)\),
\(R=yK,\ X=R/E,\ w=EM/L^2,\ S=\tau-\log E,\ c=L(0)\).
Define
\[
 U=M/L^2,\quad N=H_1(KM/L)/K^2,\quad
 g=\exp(2y^2H_1(KLN^2)),\quad
 j=2H_2(K^2 LgN^2)/K^3,\quad d=Rj,\quad F=2RgN^3-3Nd.
\]
With \(\mathcal B=\partial_\tau+(y-1)\partial_y\),
\(\mathcal B Z=-cd,\ (\mathcal B+1)M=cL^2F\).
The [fixed-label derivation](../../trial-independent/transport.md)
also gives \(S_\tau=c\bar g(1)/E>0,\ X_y=L/E>0\), and continuation
of smooth solutions on a bounded tube. A new launch resets \(L=1\)
at the current radius, so \(M\) is the current wave.

The base comparison provides gains \(34.75\) on weighted initial
momentum and 198 on simultaneous sup forcing of both equations, with
the latter used only on the initial trajectory. In estimates with
slack we round 34.75 to 38. The certified tube contains the full
\(10^{-9}\) neighborhood of RT since the nominal zero error is below
\(10^{-17}\). There \(L>.21,\ |U|<30,\ |N|<13,\ g<7,\ j<170\). Along RT, \(d\log L/dS=-b_X\le0\), so \(L\le1\).
Allow 1.01 for \(L,R,c\) on the tube.

For the source Hessian the code multiplies triples of absolute bounds
on the value, Fréchet derivative and half the second derivative by
convolution. The relative triple for \(L,R,c\) is \((1,1,1/2)\)
and for \(R^{-k}\) it is \((1,k,k(k+2)/2)\).
For \(U\) use \((30,.21^{-2},0)(1,2,2)\).
The normalized integrals for \(N,\log g,j\) have weights
\(RL/R(y)^2,\ 2RL,\ 2R^2L/R(y)^3\), of masses
\(1/2,\ R(y)^2,\ 2/3\). Include all corresponding relative triples.
For \(g\) replace the two derivative bounds \(a,b\) of \(\log g\)
by \(7(a,b+a^2/2)\). This gives
\(\|D^2\mathcal R\|<10^{16}\) for \(\mathcal R=(-cd,cL^2F)\).
Use the same rules on
\[
 d_y=2L(gN^2-j),\quad
 F_y=L(U-2N)(6gN^2-3j)+NL(2gN^2+4R^2gN^4-6(gN^2-j)).
\]
These follow from \(RN_y=L(U-2N)\) and extend across the axis.

The physical background has \(S<1.845,\ E>1/8\) through \(\tau=.516\).
For \(b_X/X=2H_2(n^2G)\) use
\(b_{XX}=2n^2G-2b_X/X,\ G_X=2Xn^2G\).
Differentiating yields the bounds \(B_i\) for radial derivatives
of \(b\) in the code. With \(x_1=8\) bounding \(X_y\), differentiate
the integral for \(Z\) along the affine backward labels of slope at most
one. This gives
\[
 z_1=2B_2x_1,\quad x_2=x_1z_1,\quad
 z_2=2(B_3x_1^2+B_2x_2),\quad x_3=x_1(z_1^2+z_2),\quad
 z_3=2(B_4x_1^3+3B_3x_1x_2+B_2x_3).
\]
Consequently \(z_1<1200\) and differentiating
\(L=e^Z,\ M=L^2w(X)/E\) gives third derivatives below \(10^{16}\).

For a wave variation \(u\) at fixed \(X,S\) the
[slope equation](../../retention-independent/algebra.md)
has diagonal \(3b_X-2\le2.8\). The other terms cost at most
\(150000\|u\|_\infty\) by the grouped coefficients there, with
\(|\delta n|\le1/2,\ |\delta b|\le3.84,\ |\delta G|\le3.84G\)
and \(|\delta(b_X/X)|\le2(1.65)(3.84)/3+5.19(3.84)\)
for a unit variation. The homogeneous slope gain is
\(e^T(\phi')^3<3.1\) over a turn by the backward foot formula,
and below 130 on each subinterval up to \(T\).
The physical derivative \(w_{sX}\) is below \(10^5\) by direct
differentiation of the physical equation.

For variation in \(V-W_1^{\rm tr}\) the two ray errors are bounded by
\(q_0'=38(105)(1.85\,10^{-17})<7.4\,10^{-14}\).
A log-density variation of size \(r\) has
\(|\delta X|\le2X(1-X)r,\ |\delta S|\le r\)
by subtracting the two normalized means. Thus
\(\|u\|_\infty\le (23+39+134+168)q_0'<3.3\,10^{-11}\)
using \(E/L^2<23\) and the all-phase bounds.
The growing profile has a derivative by the smoothing and dilation
argument in Stage 3. Its initial slope discrepancy is bounded by
\[
 [2.35\,10^{-13}+30(5.5\,10^{-14})
   +130(1.723)(150000)\|u\|_\infty]/(100.15-3.1)<.000012
\]
by subtracting the signed trial response from the eigenvector identity.
In particular \(\|V'\|<30\). On the entire return
\(\|u_X\|_\infty<.004\) by integrating up to 1.845 with growth 2.8.

For \(\zeta=\delta Z\) use
\((\mathcal B+1)\zeta_y=-\delta(c d_y)\).
The bound \(5\,10^8 q_0'\) for \(\zeta_y\) follows from the triples.
Then \(\delta L_y=L_y\zeta+L\zeta_y\). With \(e=\delta\log E\),
\[
 \delta M_y=2M_y\zeta+2M\zeta_y-e M_y+
 \frac{L^3}{E^2}(u_X+w_{sX}\delta S+w_{XX}\delta X+w_X(\zeta-e))
 +\frac{2LL_y}{E}(u+w_s\delta S+w_X\delta X).
\]
On the terminal bracket the base satisfies
\(L<.57,\ |M|<2.1,\ |L_y|<1.2,\ |M_y|<26,\ E>.29\).
These follow directly from the base column before using the variation.
The two slope corrections are below .00006 and .012.

## 3. Terminal expansion and the signed row

Use the entire closed time interval \(\tau_*\pm10^{-13}\).
Recover zero and linear \(L,M\) columns from the five raw proposals
at \(k2^{-27},\ k=-2,\ldots,2\). Pay the independent trial transport
errors divided by \(2^{14}\) for the base, since the reported errors
are the dual norm multiplied by \(2^{14}\). For the variation use the
full reported errors and the corrections of §2. To enclose a second
base derivative from first derivative error \(e\), take a one-sided
step \(h=10^{-19}\) in the available direction and add
\(2e/h+h(10^{16}+\|p'''\|_1)/2\), where the last norm sums the absolute
Chebyshev coefficients of the proposed third derivative.

The corrected proposal has form \(B+tA_1+t^2H\) in \(L,M\), with
\(B\) the true base and \(A_1\) the variation in \(V\).
The coefficients of \(H=H_2+tH_3+t^2H_4\) use ordinary Lagrange
interpolation on the same nodes, with the quadratic terms resolved
on cells and the remaining terms bounded in coefficient norm for
\(|t|\le3.63\,10^{-14}\). For each cell \([a,b]\), update a prefix
\(H_j f\) by combining the previous endpoint and \(f([a,b])/(1+j)\)
with weights \((a/b)^{1+j}\) and its complement. The hull with the
previous endpoint covers every partial cell, using the same range
on the new piece. At the origin use the cell range divided by \(1+j\).

On these cells compute the base time derivative by
\[
 (L_\tau,M_\tau)=(1-y)(L_y,M_y)+(-cLd,-M+cL^2 F).
\]
Its spatial derivative uses the two identities for \(d_y,F_y\)
above. Apply the Fréchet derivative of the entire right side first
to \(B_\tau\), then to \(A_1\), differentiating every constraint and
the axis value \(c\). This gives \(B_{\tau\tau},A_{1,\tau}\)
without any time derivative of a value error. In log density and
momentum the absolute time derivative bounds used later are
\((5,24),(60,250),(100,100)\) respectively. The bound
\(1-B_{E,\tau}/B_E>3.30\) holds on the whole interval.

At the base crossing freeze
\(f_0=(w_\tau+f'X_\tau)/S_\tau=-A(X)\).
Write \(P_t=f+\mu tV+\mu^2t^2Q_2\) and
\(\mathcal H=w+P_t(X)-f_0(S-T)\).
The base and the first time derivative vanish by \(w=-f\) and
the definition of \(f_0\). The first amplitude derivative vanishes
by the signed eigenvector equation, since the time shift multiplies
the vanishing first time derivative and the radius shift differentiates
the zero base sum. The same cancellation holds for a variation
\(V+z_j\) at input when \(V+z_{j+1}\) replaces \(V\) in \(P_t\)
and its signed image is \(\mu(V+z_{j+1})\).

The differential at fixed time has local terms \(E\delta M/L^2-2w\zeta\)
and two integrals of \(\zeta\,L\,dy/E\), with coefficients
\(w+f_0+(1-X)P_t'\) to the left and \(w+f_0-XP_t'\) to the right.
At the base these give exactly §1. Throughout a segment within
\(r=10^{-9}\) of that state the ratio of the measures is between
\(e^{\pm2r}\), \(|\Delta X|\le r\),
\(|\Delta w|\le13(e^{3r}-1)+23r\), and
\(|P_t'-f'(X_{\rm base})|\le18000r+101|t|30+101^2t^2\,6\).
The weighted denominator decreases by relative amount at most
\(68\cdot41r\). Applying these increments to the row with component
bounds 38 increases the gain to less than 1412. The crude unweighted
row norm is below 700. This extension applies also to the derivative
at the base with the denominator evaluated at the true output radius.

## 4. Removing the initial linear discrepancy

Write \(\mathscr A\) for the optical signed map. In the chosen section
\(Z_{\rm in}=W_1^{\rm tr}+(c_b-c_a)A-c_bC\).
The two gauge multipliers are 1 and \(\rho^{-1}\).
Use the [independently bounded inner powers](../../spectral-independent/README.md)
\(\|\mathscr A^iP\|\le136000000(.9)^i\), the operator bound 2010
and \(\|I-v\Lambda\|<3800\). With \(r=\rho^{-1}\in(2.87,2.88)\)
the powers on the gauge projection \(G=I-v\Lambda-P\) are
\(((rI-\mathscr A)+r^i(\mathscr A-I))G/(r-1)\).
Since \(D-\eta v=(I-v\Lambda)(D-v)\), this and §1 give
\[
 z_i=\mathcal J^{-1}\mu^{-i}\mathscr A^i
       (\mathcal J Z_{\rm in}/\eta-v),\qquad
 \|z_i\|_{q_w}\le4(.0288)^i .
\]
In particular the signed image of \(V+z_i\) has the normalization
used in §3. The initial derivative is bounded by \(10^7\) from
the formula for \(Z_{\rm in}\) and §2. The ray variation \(D_i\)
from \(z_i\) is bounded by \(152(.0288)^i\) and hence its physical
wave by \(10^5(.0288)^i\). By the slope equation,
\[
 \mu\|z_{i+1}'\|\le3.1\|z_i'\|+
          130(1.723)(150000)10^5(.0288)^i .
\]
This proves \(\|z_i'\|\le10^{14}(.04)^i\) directly.
In the ray variables integrate the \(\zeta_y\) equation of §2, then
\[
 (\mathcal B+2)\delta M_y=\delta(cL^2F_y)
       +2 Z_y\delta(cL^2F)+2cL^2F\zeta_y .
\]
Dropping damping and bounding the elapsed time by one, the triples
and \(z_1<1200\) give \(\|\partial_\tau D_i\|\le10^{18}(.04)^i\)
from the original transport equations.

Put \(b_i=|t_i|^{-2}\|W_i-f-t_i(V+z_i)-t_i^2 Q_2\|_{q_w}\).
Initially \(b_0<.192\).
For \(i\le n-21\), \(|t_i|\le4\,10^{-44}\). Suppose \(b_i\le3\,10^{26}\).
Then \(\|W_i-f\|_{q_w}\le8|t_i|\).
Write \(t=t_i\), and use \(X_a,P_a\) for the exact ray states from
\(W_i,f+tV+t^2Q_2\) in log density and momentum. Both are within
\(456|t|\) of \(B\) by first contact. The equation for
\(X_a-P_a-tD_i\) uses the averaged Jacobian between both exact
states, dominated by the base comparison throughout the tube.
Its additional force is the difference of this Jacobian and the one
at \(B\), applied to \(tD_i\). The initial error has zero density
component. Thus, componentwise,
\[
 |X_a-P_a-tD_i|
 \le t^2[b_i A_h+198\cdot10^{16}\cdot456\cdot152(.0288)^i]
\]
where \(A_h\) is the local homogeneous column. The new small comparison
bounds the discrepancy of \(P_a\) from the corrected proposal by
\(5\,10^{-8}t^2\) in both components. Converting that proposal to
log variables costs a quadratic remainder below \(300t^2\) in total
by \(L>.20,\ |A_{1,L}|<2,\ |H_{L,M}|<20\).

The clock mismatch is at most \(456|t|\). By §3 the true crossing
is in the bracket, with shift \(\lambda t,\ |\lambda|<140\).
Taylor expansion at \(\tau_*\) now gives
\(X_a=B_*+t(A_{1,*}+D_{i,*}+\lambda B_{\tau,*})+t^2H_a\)
in log variables. The componentwise bound for \(H_a\) is
\(b_i A_h+C_p+C_d(.04)^i\), where
\(C_p=300+140(100)+250(140)^2/2\),
\(C_d=198\cdot10^{16}\cdot456\cdot152+140\cdot10^{18}\).
The displacement itself is below \((1200,4000)|t|\).

Apply the cancellation in §3 with \(V+z_{i+1}\).
For the base functional along the straight segment with speeds
\(z=1200,m=4000\), the first and second derivatives of \(\log E\)
cost \(z,z^2\) by mean and variance, and those of \(X\) cost
\(z,6z^2\). Thus the second derivative of the base functional costs
\[
 H=150z^2+2(23)3zm+18000z^2+445(6z^2)+170z^2 .
\]
The time term is affine. Charge \(1500b_i\) for the initial column,
\(41(700)(C_p+C_d(.04)^i)\) for the other state errors,
\(41H/2\) for the Taylor remainder, and
\(41[\mu z(30+10^{14}(.04)^i)+\mu^2]\) for the displaced profiles.
Division by \(\mu^2\) proves
\[
 b_{i+1}\le.15b_i+2\,10^9+10^{26}(.04)^i,\qquad
 b_i\le3\,10^9+2\,10^{26}(.15)^{i-1}\quad(i\ge1).
\]
This closes the induction. The sharp upper endpoints for \(\mu,\eta\)
show \(|t_{43}|<U\) on the full parameter interval. Hence
\(j=n-21\ge23\) and
\(E_j\le b_j+4(.0288)^{23}100.16^{20}/.000003303125<5\,10^{10}\).

## 5. Sixteen small resets and the edge

For \(i=21,\ldots,6\), put \(t=t_{n-i}\), \(e=E_{n-i}\).
From the induction in the record,
\(|t|\le U/100.15^{i-1}<3.63\,10^{-14}\) and
\((38e+5\,10^{-8})|t|<4\,10^{-13}\).
The two exact paths from the actual and pure inputs are each within
\(38(4)|t|\) of the RT path by first contact. Compare them by the
base homogeneous column to get \(e t^2 A_h\).
Use the small comparison for the pure path only, giving the additional
\(5\,10^{-8}t^2\) error from the corrected proposal. These estimates
and the bracket width put every terminal segment strictly within the
neighborhood of §3.

Let \(A_E,H_E\) be the linear and higher density terms integrated to
the outer ray. At the actual clock crossing,
\[
 \lambda\in\frac{(A_E+tH_E)/(B_E+[0,t](A_E+tH_E))
                        \ \pm4\,10^{-13}}{1-B_{E,\tau}/B_E}.
\]
This follows by the mean value theorem on the logarithm and the
preceding log-density errors. The same estimates at each endpoint
bracket the root since the absolute quotient is below one.
On every cell for \(L,M,K,E\) use \(U_1=A_1+\lambda B_\tau\),
\(U_2=H+\lambda A_{1,\tau}+\lambda^2 B_{\tau\tau}/2\),
\(DU=U_1+tU_2,\ \widehat U=U+tDU\) with base \(U=B_*\).
For \(X,w\), equate orders in \(EX=yK,\ L^2 w=EM\), dividing
the second quotient by the full displaced denominator. This is the
exact remainder after subtracting the constant and linear terms.
Use \(f'=-E^2(M_y-2ML_y/L)/L^3\) and differentiate once more
with \(E\partial_y/L\) for \(f''\). The nominal quotient is
\[
 w_2+f'X_2+\tfrac12 f''(\widetilde X)(DX)^2+
 \mu V'(\widetilde X)DX+\mu^2Q_2(\widehat X)
 +f_0\big(E_2/E-\tfrac12(DE/\widetilde E)^2\big).
\]
For the intermediate arguments pay \(1210000|tDX|\) on \(f''\).
Use the complete intersecting angular cells for \(V',Q_2\),
and enlarge by .000012 on the former. The weight is minimized over
the whole image including \(10^{-17}\) additional padding, covering
the true displacement from the corrected proposal by the log bound.
The computed weighted nominal quotient is below 52.732 uniformly
in both signs. The true crossing has \(S=T\) and \(X\) maps onto
the unit interval. Reversal thus gives the promised recurrence
\[
 E_{n-i+1}\le(53+1412e)/100.15^2
\]
using \(41(700)(5\,10^{-8})\) for the forced error. Round upward
to multiples of \(10^{-20}\) at each step.

Finally the weighted wave error at each preceding input is bounded
by \(8|t_j|\) through \(n-21\), then by
\(|t_j|(3.0824+1.95\,10^{-15}+|t_j|(.192+E_j))\) through \(n-5\).
Let \(\epsilon\) be 34.75 times the maximum over the required inputs.
This is below \(10^{-9}\) even for the last input. The base clock has
speed at least .21 and crosses before .513141, leaving room to reach
\(T\) by .516 on each comparison. The maximal wave difference at
equal physical radius and time is bounded by
\[
 d=\epsilon\big(e^{.516+2.2(1.723+\epsilon)+3\epsilon}+134+168\big)
     +13(e^{3\epsilon}-1).
\]
Indeed \(E=e^{\tau-S}\), \(L\ge e^{-1.6 S}\) along RT.
Charge the multiplier \(E/L^2\), then the matched-radius and matched-time
derivatives of §2. The edge \(q\) costs \(d/2\) by averaging.
The log change of the normalized edge lapse is bounded by the
oscillation of the log change of \(g\), at most \((3.84+d/4)d\)
by integrating \(2X n^2\). Thus \(k\) costs at most
\(1.65(\exp((3.84+d/4)d)-1)\). These checks include the turn from
\(n-5\) through \(n-4\) for both signs.
