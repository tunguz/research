# Exact transverse signs at every affine resonance

Work on \([-1,1]\), with ordered axes, \(\Lambda=-1,\ c=1\). Write \(k_L=Q_x(-1),\ k_R=-Q_x(1)\), and set
\[
 \mathfrak r=\log(k_R/k_L),\qquad t=-\tanh(\mathfrak r/2).
\]
At any regular affine resonance of order \(n\) use the [additional local sheet](BIFURCATION.md#1-the-statement) with amplitude \(\epsilon=G'''(-1)/G(-1)\). We use \(\mathfrak r,\epsilon\) as coordinates there. Indeed on the resonant curve the tilt runs over \((-t_n,t_n)\) and the slope ratio gives exactly that tilt by the formula above.

**Theorem.** At \(\epsilon=0\), with the slope ratio fixed,
\[
 \boxed{\quad
 \operatorname{sgn}\partial_\epsilon\log K=
  -\operatorname{sgn}\partial_\epsilon\log k_L=
  -\operatorname{sgn}\partial_\epsilon\log k_R=
  \begin{cases}
    -1 & n\ \text{odd},\\
    -\operatorname{sgn}\mathfrak r & n\ \text{even}.
  \end{cases}\quad} \tag{1}
\]
For even \(n\) the vanishing at \(\mathfrak r=0\) is simple as a function of the ratio. Thus all resonances except the homogeneous ones of even order admit non-affine profiles at strictly higher \(K\) and the **same ratio**. At the exceptional points the [negative definite Hessian](EVEN_ORDERS.md) gives a strict local maximum.

We give an exact proof using a fourth primitive, a symmetric cube equation and the ordering of successive lobes. It requires no large-order or small-tilt approximation. See [the algebra checks](verify_affine_sign.py). Section 5 applies the result to the known circles.

## 1. The fourth primitive with fixed boundary data

Use \(b=b_n(t)\), \(m=(1-b)/3,\ a=bt\). Throughout the calculation the unvaried functions are the affine ones
\[
       G=m+ax,\qquad Q=(1-x^2)(b-ax),\qquad |a|<m.
\]
Thus \(k_L=2b(1+t)\), \(k_R=2b(1-t)\). Write
\[
 A=m^2-a^2+2m(1-2m),\qquad I=(m^2-a^2)(1-2m),\qquad D=3A-2I>0 .
\]
A dot means the fixed-ratio derivative in (1). Put
\[
 w=(G'''/G)^{\displaystyle\cdot},\qquad
 \sigma=\dot k_L/k_L=\dot k_R/k_R,\qquad \phi=\dot Q-\sigma Q .
\]
Here and through (2), primes refer to \(x\). By [the differentiated mode equation](BIFURCATION.md#2-exact-integral-formulation),
\[
  w(-1)=1,\quad Qw''+4Q'w'+(28G-6)w=0,\qquad
  \phi^{(4)}=6\dot G''=-\tfrac35(Qw'+3Q'w).
\]
The function \(\phi\) and its first derivative vanish at both ends. This gives the local expression
\[
 \phi=-\frac{3}{20D}\,Q^2
              [G(Qw'+3Q'w)-5aQw] . \tag{2}
\]
Indeed at \(a\ne0\) put \(u=G,\ B=a^2 Q=u^3-u^2+A u-I\). The expression \(Q^2[\cdots]\) is \(a^{-5} B^2[B u w_u+(3u B_u-5B)w]\). When differentiating \(B^j(f w_u+g w)\) in \(u\), reduce to the power \(B^{j-1}\) and the new pair
\[
  \big((j-4)B_u f+B(f_u+g),\
             jB_u g+B g_u-(28u-6)f\big).
\]
Starting at \(j=2\) with \(f=B u,\ g=3uB_u-5B\), four such steps give \(4D B^2(B,3B_u)\). This verifies the fourth derivative, also at \(a=0\) by continuity along the resonant family. The boundary conditions hold by the factor \(Q^2\). Their homogeneous cubic kernel is zero.

The [angular bound at prescribed slopes](ADS_ANGULAR.md) gives the last step from slopes to \(K\). The differentiable gap is nonnegative on the two-sided smooth family and vanishes at the resonance. Hence
\[
       (\log K)^{\displaystyle\cdot}
      =\sigma\, b\,\partial_b\log K_{\rm aff}(m,bt),
      \qquad m=(1-b)/3, \tag{3}
\]
where \(t\) is fixed and the derivative includes the dependence of \(m\). The derivative in (3) is strictly negative. Indeed \(K_{\rm hom}(m)\) is strictly increasing with positive derivative for \(0<m<1/3\), and both factors \(1-a^2/m^2,\ 1-a^2/(1-m)^2\) multiplying it are nonincreasing in \(b\).

## 2. A cubic integral in the symmetric coordinate

Put \(q=\sqrt Q,\ ds=dx/q,\ Y=Q^{7/4}w\), and take \(s\in[0,2S]\) with the left end at zero. All further primes refer to \(s\). Define
\[
 p=\frac{Q_x^2}{4Q}-\frac{Q_{xx}}3,\qquad
 V=\frac{10}3-\frac{35}4p,\qquad h=G/\sqrt q.
\]
The [affine change of variable](BIFURCATION.md#4-the-admissible-part-of-each-curve) gives
\[
 Y''+VY=0,\qquad
 p=2b/3+z^2,\qquad
 z'=-H,\qquad H=\sqrt{z^4+2bz^2+b^2(1-t^2)}. \tag{4}
\]
Indeed \(p=4bU\) in that calculation. Take the signed square root \(z\) positive on the left of the minimum and negative on the right. It is smooth inside, vanishes at \(S\), is odd about \(S\), and satisfies \(z\sim 1/s\) on the left. The potential \(V\) is even about \(S\) and strictly increasing on \((0,S)\). By simplicity and the node count \(Y(2S-s)=(-1)^n Y(s)\), with \(Y\) positive at small positive \(s\).

We also have
\[
 h''=\tfrac34 p h,\qquad
 \frac{\phi}{Q}=-\frac{3}{20D}(hY'-5h'Y).
\]
In fact \(q^{-1/2},x q^{-1/2}\) satisfy the first equation by differentiation, and the second is (2). Apply [the spectral variation formula (13)](ADS_PENCIL.md#4-a-test-on-infinitesimal-profile-variations) to the smoothly continued regular mode, obtained on the additional sheet by dividing \(G'''/G\) by \(\epsilon\). At the resonance its value is \(w\). With \(\dot Q/Q=\sigma+\phi/Q\), this gives
\[
 \begin{aligned}
  \sigma\int Y^2
  &=\frac{3}{100D}
      \int (hY'-5h'Y)\big(5Y^2-4(Y^2)''\big)\\
  &=\frac{2}{75D}\int
       \left[(138p-80)h'-\tfrac{39}{2}p'h\right]Y^3 . \tag{5}
 \end{aligned}
\]
All integrals in this proof are over \(0<s<2S\) unless restricted. For the second line first expand the bracket as \((5+8V)Y^2-8(Y')^2\). Use
\[
 \int h(Y')^3=-\int h'Y(Y')^2-\tfrac23\int(hV)'Y^3,\qquad
 \int h'Y(Y')^2=\int(h'''/6+h'V/2)Y^3 .
\]
The resulting coefficient of \(Y^3\) inside the integral of the first line is \(8h'''-(80+40V)h'/3+8V'h/3\), giving (5). The integrations by parts are valid since at either end, with distance \(\rho\), \(Y=O(\rho^{7/2}),\ h=O(\rho^{-1/2}),\ p=O(\rho^{-2})\), with differentiated bounds from regularity in \(x\) and the simple zeros of \(Q\).

Only the part
\[
 h_*(s)=\tfrac12[h(s)+(-1)^{n+1}h(2S-s)]
\]
contributes in (5). Its leading coefficient at zero, multiplying \(s^{-1/2}\), is
\[
 B_*=\frac{1}{\sqrt2}\left(
       \frac{m-a}{\sqrt{k_L}}+(-1)^{n+1}\frac{m+a}{\sqrt{k_R}}\right).
\]
This follows from \(q\sim k_Ls/2\) and its right counterpart. For odd \(n\) the coefficient is positive. For even \(n\) it has the sign of \(\mathfrak r\), with simple zero at \(t=0\) by direct differentiation of the two summands. At this zero \(h_*=0\) by symmetry. Otherwise replace \(h\) in the last integral of (5) by \(B_* f\) where \(f=h_*/B_*\).

On the left half,
\[
    f>0,\qquad f'=-\frac{H-d}{2z}f,\qquad
             d=(-1)^{n+1}b\sqrt{1-t^2}. \tag{6}
\]
To verify this, the positive solution of the first order equation has \(f''=3pf/4\) by (4). At the midpoint it has zero derivative and a nonzero limit when \(d>0\), and a simple zero when \(d<0\). This follows by using \(z\sim |d|(S-s)\) and \(H=|d|+O(z^2)\). It therefore spans the solutions with the required parity, by ordinary second-order uniqueness at \(S\). Its behavior at zero is a positive multiple of \(s^{-1/2}\), since \(z=1/s+O(s)\). This proves (6), including the uniqueness of the normalization \(f\sim s^{-1/2}\). We use the same normalized \(f\) even when \(B_*=0\). It varies continuously with the tilt, also in the weighted endpoint bounds. For example one can integrate the first order equation from the left after subtracting \(-1/(2s)\) from its logarithmic derivative near zero, and continue across the middle by the second order equation.

## 3. Removing the singular terms from the weight

For the symmetric cube of the mode equation use the formally self-adjoint operator
\[
  \mathcal L u=u^{(4)}+10(Vu')'+(9V^2+3V'')u,\qquad
  \mathcal L(Y^3)=0 .
\]
The second identity follows by differentiating four times. In particular
\(\int \mathcal L(u)Y^3=0\) for \(u=f',zf\). Both functions are \(O(\rho^{-3/2})\) with differentiated bounds, while \(Y^3=O(\rho^{21/2})\), so all boundary terms vanish.

The two tests close on simple polynomials. Write the results in row form
\[
  (\mathcal L(f'),\ \mathcal L(zf))
      =(f',zf)(N_0+z^2N_1).
\]
Substitution of (4), (6) gives
\[
 \begin{aligned}
 N_0&=\begin{pmatrix}
 100-1000b/3+832b^2/3-48d^2 &(200-320b)d/3\\
 (160b-50)d &100-200b+64b^2-208d^2
 \end{pmatrix},\\
 N_1&=\begin{pmatrix}
 320b-400 & -320d\\
 240d &-320b-400
 \end{pmatrix}.
 \end{aligned}
\]
For example one can differentiate with \(z'=-H,\ H'=-2z(z^2+b)\) and reduce powers by \(H^2=z^4+2bz^2+d^2\). The equations extend to the other half by parity. The determinant of \(N_1\) is \(6400\Delta,\ \Delta=25-16b^2+12d^2>0\).

By (6), \(p'f=4z^2 f'-2d zf\). The weight in (5) for \(f\) is thus \((92b-80+60z^2)f'+39d zf\). Add the two tests with coefficients \(N_1^{-1}(-60,0)^{\mathsf T}\). This removes all \(z^2\) terms, giving
\[
 \boxed{\displaystyle
 \sigma\int Y^2=\frac{2B_*}{75D}
                 \int \mathcal W Y^3,\qquad
 \mathcal W=-C_1 f'+C_2 z f ,} \tag{7}
\]
where
\[
 C_1=\frac{5}{\Delta}
 (325-270b-264b^2+128b^3+(198-144b)d^2),\qquad
 C_2=\frac{2025d}{2\Delta}.
\]

## 4. Positivity by consecutive lobes

We record bounds on \(b\) to control the coefficients. First \(b<2/5\) at every resonance. In fact the positive test function \(u=(1-tx)^{-7/2}\) in the affine eigenvalue problem yields
\[
 E_0(t)\ \ge\ \min\frac{\mathcal H_t u}{u}
 =\min\left[\frac{28}3-\frac{7t^2(1-x^2)}{4(1-tx)}\right]
 =\frac{35}6+\frac72\sqrt{1-t^2}.
\]
The inequality follows by multiplying against the positive ground state with weight \(B^3\) in the notation of [the eigenvalue problem](BIFURCATION.md#1-the-statement), and integrating by parts. For \(|t|\le1/2\) use \(b=10/(3E_n(t))\) and this bound. For \(|t|>1/2\) use \(b<1/(1+3|t|)\).

If \(n\ge2\) we have the stronger bounds
\[
 b<3/10,\qquad |d|\le20/89 .
\]
Indeed, in the affine problem before multiplying \(B\) by \(b\), the length in the Liouville variable is \(\int_0^\pi (1+t\cos v)^{-1/2}dv\). Its square is at most \(\pi^2/\sqrt{1-t^2}\) by Cauchy–Schwarz and the elementary integral of \((1+t\cos v)^{-1}\). The potential is bounded below by \(35/6\). Comparison with the Dirichlet eigenvalues gives \(E_n\ge35/6+(n+1)^2\sqrt{1-t^2}\), so \(b\le20/(35+54\sqrt{1-t^2})\) and the bound on \(|d|\) follows. Split at \(|t|=4/5\) and use admissibility above that value to obtain the stated bound on \(b\).

It follows that \(C_1>0,\ |C_2|/C_1<1/2\), with the ratio strictly less than \(1/4\) for \(n\ge2\). Indeed the ratio is at most
\[
    \frac{405 |d|}{2(325-270b-264b^2)}
\]
and one can use \(|d|\le b<2/5\) or the two stronger bounds. In particular \(\mathcal W>0\) on \((0,S)\). For \(d>0\) both terms are positive. For \(d<0\), (6) gives \(-f'\ge zf/2\). For every \(n\ge1\), \(\mathcal W\) is also strictly decreasing there, since
\[
   \mathcal W'/f=-\tfrac34 C_1 p-\tfrac12 C_2(3H-d).
\]
When \(d>0\) this is immediate. When \(d<0\) we have \(n\ge2\), and \(H\le z^2+b\) gives \((3H-d)/2\le 3z^2/2+2b\le3p\).

The integrand \(\mathcal W Y^3\) is even about \(S\). If \(n=0\), it is positive on the left. Otherwise pair each negative lobe there with the preceding positive one, truncating the last lobe at \(S\) if necessary. Across their common zero \(s_0\), the two positive functions \(Y(s_0-u)\) and \(-Y(s_0+u)\) start at zero with equal positive derivative in \(u\). The latter has strictly larger potential as long as both points are in \((0,S)\). Hence its ratio to the former decreases from one while both are positive, by differentiation of their Wronskian. Its lobe ends, or is truncated at \(S\), no later than the reflected preceding one. The decreasing weight now shows strict positivity on every pair after integration. Any unpaired positive piece contributes positively as well. Thus \(\int\mathcal W Y^3>0\). The integral is continuous at the homogeneous tilt by the normalized solutions and endpoint bounds above. Equations (7) and (3) prove (1), including the simple zero.

## 5. Exact signed counts throughout the upper strip

Use the [circle and ratio theorems](EXTREMAL_SLOPES.md#5-all-orders-sufficiently-near-the-upper-bound) on their common strip \(K\ge K_0\), with **no bound on the ratios**. On a circle at \(K<K_n\), let \(r_a>0\) be its positive affine resonance ratio and \(r_{\max}\) its positive maximum ratio. Then
\[
                         r_a<r_{\max}.
\]
Indeed at each of the two affine points (1) makes the ratio a regular coordinate on the fixed-\(K\) circle by the implicit function theorem. This also proves the following counts of ordered non-affine profiles, with sign meaning that of \(G'''(-1)/G(-1)\).

| Ratio range at \(K<K_n\) | Count | Signs |
|---|---:|---|
| \(\lvert\mathfrak r\rvert<r_a\) | 2 | opposite |
| \(\lvert\mathfrak r\rvert=r_a\) | 1 | as in (1) for \(\partial_\epsilon\log K\) |
| \(r_a<\lvert\mathfrak r\rvert<r_{\max}\) | 2 | both as in (1) |
| \(\lvert\mathfrak r\rvert=r_{\max}\) | 1 | as in (1) |
| \(\lvert\mathfrak r\rvert>r_{\max}\) | 0 | |

To see the sign, \(K_{\rm aff}\) on the resonant curve decreases strictly in \(\lvert\mathfrak r\rvert\) by [the affine analysis](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant). Thus at fixed \(K\) on the side \(\lvert\mathfrak r\rvert>r_a\), the profile issuing from the affine point has sign given by (1). There is no other affine point on this side and the two branches meet at the ratio extremum. Both have the same sign up to it. The branch crossing the resonance switches sign there. These are the only sign changes by endpoint uniqueness.

For \(K\ge K_n\) on the same strip, every non-affine profile of the order under consideration has odd \(n\) and negative sign. At \(K=K_n\) the odd circle contains the homogeneous point at zero ratio. The remaining arc has negative sign by (1) and strict decrease of the resonant level away from zero ratio. Above \(K_n\) the sign persists to the [unique top](HIGH_ORDERS.md#5-global-maxima-and-the-level-sets). The ordinary ratio counts still apply, deleting the homogeneous point at \(K_n\). No circle or disk count outside the established strip is assumed here.
