# An attached disk and signed angular transitions at order one

Use the ordered interval \([-1,1]\), with \(\Lambda=-1,\ c=1\).
Set
\[
 b=5/26,\quad m=7/26,\quad q=3m=1-b,\quad
 \alpha=2(1-m),\quad\beta=2(1-2m),\quad
 K_1=m^3\alpha^2\beta,\quad L_1=K_1(1-.002 b^2).
\]
The [shooting peak](ODD_PEAKS.md) satisfies
\[
 .03849163513575257036639<C_1<.03849163513575257036641 .
\]

**Theorem.** Complete the order-one space by its affine resonances.
In the superlevel \(K\ge L_1\) the connected component containing
the homogeneous resonance is a closed disk. Its sole critical point
is the peak \(C_1\). The [confinement theorem](ONE_CAPTURE.md)
proves that it contains **every** order-one profile at these levels
with unshifted mean \(h=\langle G/m-1\rangle/b\le.0196\).
On this disk the non-affine fibers are as follows.

| Angular level | Ordered profiles |
|---|---|
| \(L_1\le K<K_1\) | two open arcs, one of each sign |
| \(K=K_1\) | one negative open arc |
| \(K_1<K<C_1\) | one negative circle, with two reflection-fixed profiles |
| \(K=C_1\) | the negative peak |
| \(K>C_1\) | none |

The [prescribed slope-ratio counts](PHASE_COUNTS.md#counts-when-the-slope-ratio-is-also-prescribed)
apply on this disk with \(M_1\) replaced by \(C_1\).

For \(K\ge K_1\) define \(\sigma\ge0\) by
\(\sigma^2=\langle G/m-1\rangle/b\), with mean \(dx/2\).
The original local estimates below constrain putative competitors
outside the disk. The [mean-constrained comparison](ONE_COMPARISON.md)
now supplies \(h<.0196\) for **every** profile over \(K\ge L_1\).
Thus the confinement theorem makes the counts global, with
[\(C_1=M_1\)](ONE_GLOBAL.md). No topology below \(L_1\) is needed.

## 1. A bilinear system directly in the volume coordinate

Write \(A=1-x^2,\ G=m(1+bE),\ Q=b(A+r)\), with \(r''=2qE\)
and \(r(\pm1)=0\). Set \(\nu=r/A\). Write
\(\|f\|_j^2=\langle A^j|f|^2\rangle\), dropping the subscript at
\(j=0\). For ordinary Legendre polynomials \(P_i(1)=1\) let
\[
 \lambda_i=i(i+1),\quad c_i=\lambda_i-6,\quad
 k_{ij}=\sqrt{(i+j)!/(i-j)!},\qquad
 p_{ij}=\sqrt{2i+1}\,P_i^{(j)}/k_{ij},\quad i\ge j.
\]
These derivatives form an orthonormal basis at weight \(j\), by
the differentiated Legendre equation and polynomial density. Use
\(p_i=p_{i0},\ p=p_{43}=315x/\sqrt{5040}\). Put
\[
 E=h+N,\quad N=L+X,\quad L=s p_1+z p_4,\quad X\perp 1,p_1,\qquad
 W=G'''/G=b\sqrt{5040}\,z w,\quad w=p+v,\quad v\perp p.
\]
The last orthogonality uses weight 3. Subscripts on \(E,w\) and their
outputs below indicate coefficients in the respective bases. The two
parameters are \(s,z\), so \(X\) may have a nonzero fourth coefficient.

[The original equations](BIFURCATION.md#2-exact-integral-formulation) give
\[
 E'''=\sqrt{5040}\,z(1+bE)w,\qquad
 \sqrt{5040}\,z\big((A+r)w'+3(A+r)'w\big)=-14 E'' .
\]
Let \(R_i=\langle A^3 p_{i3}Ew\rangle\). Project the first equation
at weight 3, and the second at weight 2 integrating by parts. Then
\[
 \begin{split}
 k_{i3}E_i&=\sqrt{5040}\,z(w_i+bR_i),\quad i\ge3,\\
 14 k_{i2} E_i&=\sqrt{5040}\,z
 \big(\sqrt{c_i}\langle A^3p_{i3}(1+\nu)w\rangle
        -2\langle A^3p_{i2}\nu'w\rangle\big),\quad i\ge2 ,
 \end{split}
\]
where the first term in parentheses is omitted at 2. For \(i\ge3\)
eliminate \(E_i\) and divide by \(z\) to obtain
\[
 (20-\lambda_i)w_i=B_i,\quad
 B_i=c_i\langle A^3p_{i3}\nu w\rangle
       -2\sqrt{c_i}\langle A^3p_{i2}\nu'w\rangle-14bR_i.
\]
Equivalently these are the projections of the differentiated mode
equation, so they hold for the regular mode at affine resonances too.
One may also take limits from the [local bifurcation](BIFURCATION.md),
keeping the mode normalized. The homogeneous linear equations in the
mode apply before fixing its fourth coefficient.

Define bilinear maps \(F,T,D\) of \(E,w\) by
\[
 F_i=B_i/(20-\lambda_i)\ (i\ne4),\quad F_4=0,\quad D=-B_4/14,\qquad
 T_i=\sqrt{5040}(F_i+bR_i)/k_{i3}\quad(i\ge3),
\]
\[
 T_2=-2\sqrt{210}\langle A^3p_{22}\nu'w\rangle/14 .
\]
Since \(D(1,w)=w_4\), the update is just
\[
 (v,X,h)^+=\big(F(E,w),\ zT(E,w),\ -D(N,w)\big).                  \tag{1}
\]

## 2. Operator bounds

The following table gives bounds per unit norm of each argument
in \(\|\cdot\|\) and \(\|\cdot\|_3\), with output norms
\(\|\cdot\|_3,\|\cdot\|,|\cdot|\), respectively. The centered input
\(N\) may be any vector perpendicular to 1.

| Inputs | \(F\) | \(T\) | \(D\) |
|---|---:|---:|---:|
| \(1,p\) | 0 | \(b\) | 1 |
| \(1,v\) | 2.21 | 2.3 | 0 |
| \(L,p\) | .754 | .56 | .1308 |
| \(N,p\) | 1.3 | 1.3 | .54 |
| \(L,v\) | 1.8 | 1.8 | 1.4 |
| \(N,w\) | 3.05 | 4 | 1.4 |

Here are details of the exact estimates in the verifier's constants
routine. For centered data the Dirichlet kernel
\[
 \nu_N=-q\left(\int_{-1}^x\frac{1+y}{1+x}N(y)\,dy+
                 \int_x^1\frac{1-y}{1-x}N(y)\,dy\right)
\]
gives \(\|\nu_N\|_\infty\le q\|N\|/\sqrt3\) and
\(\|\sqrt A\,\nu_N'\|_\infty\le2q\|N\|/\sqrt3\) by Cauchy–Schwarz,
subtracting the kernel mean in the first estimate. Also
\(\|A^{3/2} p_{i3}\|_\infty\le\sqrt{(2i+1)/2}\) by the associated
Legendre addition formula
\(P_i^2+2\sum_{j=1}^i A^j(P_i^{(j)}/k_{ij})^2=1\).

For \(i\ge3,\ i\ne4\), write \(d_i=|20-\lambda_i|\).
For \(F,T\) respectively take \((\gamma_i,a_i)=(1,14)\)
or \((\sqrt{5040}/k_{i3},c_i)\), using cancellation in \(F_i+bR_i\).
Bessel's inequality on the first two products and the individual
coefficient bound on \(R_i\) give
\[
 \frac q{\sqrt3}\max_i\frac{\gamma_i c_i}{d_i}
 +\frac{2q}{\sqrt3}\max_i\frac{2\gamma_i\sqrt{c_i}}{d_i}
 +\sqrt{\sum_i b^2(\gamma_i a_i/d_i)^2(2i+1)/2}.
\]
For \(T\) add in quadrature the row bounds \(2\sqrt{210}(2q/\sqrt3)/14\)
and \(b\sqrt{9/2}\) at 2 and 4. For \(D\) take the single row
directly. On constant input \(\nu_1=-q\) and all matrices are
diagonal. Above 150 use \(d_i\ge i^2,\ c_i/d_i\le1.001,\
\sqrt{5040}/k_{i3}\le75/i^3\). The summand is at most
\(10/i^3\), costing at most \(5/150^2\) in the square.

For the sharper bounds, compute the matrix entries on
\((p_j,p_{k3})\) through output 16 as rationals times square roots.
The response \(\nu\) to \(P_j\) is
\[
 -q,\quad -qx/3,\quad 2q A P_j''/(\lambda_j(\lambda_j-2))
\]
at \(j=0,1,\ge2\) respectively, by twice differentiating \(A\nu\).
Only \(k\le i+j\) contributes by polynomial degree at weight 3.
With \(k=4\) only \(j\le i+4\) contributes. For the latter statement
test the \(\nu\) term against \(P_j''\) at weight 2 and move the
derivative of \(\nu\) onto its test function for the second term.
Both test polynomials have degree at most \(i+2\). The \(R_i\)
test has degree at most \(i+4\) at weight zero.

With \(k=4\), the low rows have Frobenius norm below 1.22
over \(j\ge1\). For \(j=1,4\) and \(k\ne4\), each matrix has norm
below .96 by the square root of the product of maximum absolute
row and column sums. For \(L,p\) the two columns have disjoint
parities and no high outputs, so take the larger column norm.

For \(i\ge17\) put \((\gamma,a)=(1,14/286)\) or \((.015,1.06)\).
The tail norm is bounded by
\[
 \gamma(1.06 C_0+.122 C_1+b a C_2),
\]
where \(C_0,C_1,C_2\) bound the weight-3 norms of
\(\nu w,\sqrt A\,\nu'w,Ew\). For \(j=1,4\) take
\((q/\sqrt3,2q/\sqrt3,3)\), giving a combined norm below
1.25 for each matrix and hence \(1.25\sqrt2<1.8\).
For \(k=4\) only \(j\ge13\) can contribute by \(i\le j+k\).
Take \(C_1=2q/\sqrt3,\ C_2=\sqrt{9/2}\), and
\(C_0=2q C_2/\sqrt{182\cdot180}\) by orthogonality of \(A P_j''\).
Combining low and high rows in quadrature proves the table.

## 3. The complex chart and its majorants

Let \(\rho^2=|s|^2+|z|^2\). On \(\rho<R=.11\) use the product
of open balls
\[
 |h|<H=.063,\quad \|v\|_3<V=.195,\quad \|X\|<B=.022 .
\]
The table gives the following strict bounds for (1).
\[
 \begin{aligned}
 .754R+1.3B+(1.8R+3.05B+2.21H)V&<V,\\
 R\big(.56R+1.3B+.193H+(1.8R+4B+2.3H)V\big)&<B,\\
 .1308R+.54B+1.4(R+B)V&<H .
 \end{aligned}
\]
Thus the holomorphic map sends the product strictly inside itself.
The Earle–Hamilton fixed point theorem gives a unique fixed point
holomorphic in the parameters, for instance by applying it to the
bounded holomorphic functions into the product, with the weighted
sup norm. All bilinear maps are the continuous extensions from
polynomials by §2.

This chart agrees near the origin with the real bifurcating sheet.
Indeed \(s\) has nonzero derivative in affine tilt and \(z\) has nonzero
derivative in transverse amplitude since the initial mode is a multiple
of \(p\). The projections above identify the germs by uniqueness.
The original equations and the mode equation
\[
 ((A+r)^4w')'+(8+28m E)(A+r)^3 w=0
\]
now hold on the entire ball by holomorphic continuation, first as
distributions tested against smooth interior test functions. This is
legitimate since \(r\) depends continuously into \(H^2\) and \(E,w\)
are locally square integrable. In particular the products involving
\(w'\) can be integrated by parts. Vanishing on a real open set
suffices for holomorphic continuation.

Here are details ensuring regularity and that the chart remains open.
For \(N_*=R+B\) the kernel bound gives
\(\|\nu\|_\infty\le q(H+N_*/\sqrt3)<.12\).
Also \(E\) is continuous up to the ends. Its coefficient equation in
§1 gives \(E_i=O(i^{-5/2})\) uniformly, by the individual bound on
\(R_i\), while \(\|p_i\|_\infty\le\sqrt{2i+1}\). Hence \(r\) is \(C^2\)
and \(A+r\) has only the two simple endpoint zeros. The mode equation
is regular inside. At each axis a solution equal to 1 there is obtained
by integrating the divergence equation twice from that axis with zero
initial flux. On a sufficiently short subinterval this is a contraction
on continuous functions since the inner integral is \(O(d^4)\) in
distance \(d\) to the axis, canceling the outer denominator. The second
solution by reduction of order has a nonzero \(d^{-3}\) leading term,
excluded by \(\|w\|_3<\infty\). Thus \(w\) is regular and nonzero at
each end. The integral formula gives a continuous derivative there.
The equation for \(E'''\) and the factored endpoint formula in
[BIFURCATION](BIFURCATION.md#2-exact-integral-formulation) bootstrap
to smoothness. All steps are locally holomorphic in the parameters.
For example, the regular scalar multiple at an end can be recovered
by a continuous integral functional on a short interval where the
solution normalized to 1 has nonzero mean. For interior regularity
one may likewise recover the two coefficients in an analytic
fundamental basis by two independent local integral functionals.

On the real ball the number of interior zeros of \(w\) stays one
by simplicity and the nonvanishing at the ends. For \(z=0\) the
equations give affine \(G\) with its regular resonant mode. For
real \(K>0\), positivity follows as below. Nearby solutions of this
order have the same projections and normalization available with
strict bounds, hence belong to the chart by uniqueness. At an affine
point this assertion uses the divided mode on the local bifurcation
sheet. In particular the chart has open image where admissible, and
the inverse coordinates are continuous.

Use the following two holomorphic functions.
\[
 \Phi=(K/K_1-1)/b^2,\qquad
 J=\log(k_R/k_L)=\log(1+\nu(1))-\log(1+\nu(-1)).
\]
We claim \(|\Phi|<10^6,\ |J|<.28\). The second follows immediately
from the bound on \(\nu\). For the first set
\(D_3=\sqrt{5040}R(1+1.7b)\sqrt{1+V^2}\). Orthogonality gives
\[
 \|E\|_\infty\le H+\sqrt8\,N_*+\|E'''\|_3/\sqrt{80},
 \qquad \|E'''\|_3\le
 \sqrt{5040}R(1+b\|E\|_\infty)\sqrt{1+V^2}.
\]
Here \(\sum_{i\ge3}(2i+1)/k_{i3}^2=1/80\) by telescoping.
The right side of the combined affine inequality is below 1.7 at
1.7, so \(\|E\|_\infty<1.7,\ \|E'''\|_3<D_3\).
In particular \(1/6<|G|<.36\). Similarly
\[
 \|E'\|_1^2\le6N_*^2+D_3^2/60,\qquad
 \|E''\|_2^2\le24N_*^2+D_3^2/6 .
\]
At some \(|x|\le1/2\) each \(|E^{(j)}(x)|\) for \(1\le j\le3\)
is bounded by \(\sqrt6(3/4)^{-j/2}\) times its respective norm
bound, by averaging the sum of normalized squares. There use
\[
 |Q|\le b(1+.12),\quad |Q'|\le b(1+4q\sqrt{H^2+N_*^2}),\qquad
 |Q''|\le2b(1+1.7q)
\]
and the [conservation law](MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
with \(U=G'/G\),
\[
 \begin{aligned}
 P&=Q'G'+QG''-Q(G')^2/G+2G(1-G),\\
 K&=G\big[Q'(2UP^2+PP')-Q(U^2P^2+UPP'+(P')^2)
                 +(4-6G)P^2\big]-P^3 .
 \end{aligned}
\]
The latter expression is independent of \(x\) by continuation from
the germ. Substitution gives the asserted majorant, as checked in
the chart routine. For real data \(G,Q\) are positive inside and
\(K>0\) excludes zeros of \(P\), including the axes. Its sign is
positive by integrating \(P/G=(QG'/G)'+2(1-G)\).

## 4. Capturing competitors and the shooting peak

Let \(K\ge K_1\), with no initial assumption of proximity to the
resonance. Nonnegativity of \(h=\sigma^2\) follows from the
[mean bound](MATCHING.md#1-logarithmic-variables-and-necessary-bounds).
Use the [mean identities](FIVE_JACOBI.md#1-variables-and-preliminary-estimates)
with zero shift, now at \(b=5/26\). Specifically put
\[
 c_b=\frac{5+4b}{(2+b)(1+2b)},\quad e=bE,\quad f=\log(1+e),\quad
 u=\log(G^2P/(m^3\alpha)),\quad v_0=u-3f,\quad \zeta=3f-2u .
\]
For \(R_0(y)=\exp(y)-1-y\) let
\(S_0=3R_0(f)+2R_0(v_0)+R_0(\zeta)\). Then
\[
 \langle S_0\rangle\le3c_b b^2\sigma^2,\qquad
 \|u\|^2\le 7\langle S_0\rangle<(7.3 b\sigma)^2
\]
with the last inequality weak at zero. These use only the integrated
fluxes, \(K\ge K_1\), and weighted Cauchy–Schwarz on positive parts.
Also \(u''=-[(G'/G)^2+(G'/G)(P'/P)+(P'/P)^2]\le0\) by the flux
and conservation equations. At its maximum \(y\),
\(u(y)\le2u((x+y)/2)-u(x)\); integrating and using the resulting
kernel \(4\mathbf1_{[(y-1)/2,(y+1)/2]}-1\) gives
\(\max u\le\sqrt5\|u\|\). Thus \(\sigma\le.06\) implies
\(\exp u\le1.24\). As in the pointwise algebra of the mean estimates,
with \(Y=1+e,\ Z=\exp(u)/Y^2\),
\[
 S_0=\frac{3e^2+(2Z+1)(1-Z)^2/Z^2}{Y}\ge3e^2/1.24 .
\]
Indeed if \(Y>1.24\) use
\(1/Z-1\ge(Y-1)Y/1.24\) and \(Y^2>3(1.24)(Y-1.24)\).
Consequently \(\|E\|\le n_*=\sqrt{1.24c_b}\,\sigma\).

For \(\sigma\le.06\), \(3.05 n_*+2.21h<1\), so a nonzero
mode cannot have fourth coefficient zero by the complementary
equation in §1. Normalize it and use the sharper column bound to get
\[
 \|v\|_3\le v_*=\frac{1.3 n_*}{1-3.05 n_*-2.21h}<V,\qquad
 \rho\le\frac{\sqrt{h^2+n_*^2}}
 {1-b\sqrt{9/2}\sqrt{h^2+n_*^2}\sqrt{1+v_*^2}}<.096 .
\]
The second bound uses \(E_1=s,\ E_4=z(1+bR_4)\).
For \(|z|\) alone one may replace the numerator by \(n_*\).
Thus
\[
 \|X\|\le |z|\big(1.3 n_*+.193 h+(4 n_*+2.3h)v_*\big)<B.
\]
These solutions are inside the chart. For \(\sigma\le.047\)
the same estimates give \(\rho<.075\).

The verifier also repeats the [interval shooting proof](ODD_PEAKS.md)
at order one and checks the bracket for \(C_1\). The enclosed peak
is reflection-fixed. Its common axis slope \(a\) gives
\(0<\sigma^2=(2b-a)/(2bq)<.053^2\). It is therefore captured.

## 5. Exact Taylor calculation and separation

Compute homogeneous terms through degree 50 in the complex chart.
The verifier restricts to
\[
 (s,z)=(t\lambda/\sqrt3,\lambda/3),\qquad
 w=(315/\sqrt{5040})\widehat w,\qquad \widehat w_0=x .
\]
At each degree integrate \(E'''=105\lambda(1+bE)\widehat w\)
three times. The second derivative at zero is prescribed by
\[
 14E''(0)=-105\lambda
 ((A+r)\widehat w'+3(A+r)'\widehat w)(0).
\]
Fix the linear coefficient by \(s\) and provisionally give this
degree of \(E\) zero mean. With \(\mathcal L=A\partial_x^2-8x\partial_x+8\)
the mode satisfies
\[
 \mathcal L\widehat w=-r\widehat w''-4r'\widehat w'-28mE\widehat w.
\]
Adding a mean \(h_i\) to \(E_i\) at this Taylor degree changes the
right side by \(-14 h_i x\), so solve for \(h_i\) by canceling the
projection on \(x\). Invert \(\mathcal L\) on the weight-3 orthogonal
complement. This is the exact triangular polynomial solve checked
at each step. Evaluate the angular series using the
[axis formula](ODD_PEAKS.md#1-matching-at-a-regular-interior-point)
with \(g=G(-1),\ a=Q'(-1),\ e=105 b\lambda\widehat w(-1),\
P_0=aG'(-1)+2g(1-g)\), and compute \(J\) by formal logarithms.
Reflection sends \((s,z)\) to \((-s,z)\) and preserves \(h,\Phi\),
negating \(J\). Interpolate at \(t=0,\ldots,26\) in \(t^2\)
for \(\Phi\), and at \(t=1,\ldots,26\) after dividing \(J\) by \(t\).
These sets suffice by the homogeneous degrees. Undoing the substitution
multiplies the \(t^j\lambda^i\) coefficient by
\((\sqrt3)^j3^{i-j}\).

For each of \(\Phi,J\) let \(a_i\) be the sum of absolute normalized
coefficients at degree \(i\). The degree-50 remainder is bounded by
\(M(\rho/R)^{51}\), by the order of vanishing and Schwarz's lemma
on complex lines through zero. Here \(M=1000001,1\), respectively,
includes the complex majorant and \(\sum a_i R^i\).
For \(h(0,z)=\sum h_i z^i\) use the same argument with \(M=.1\).
The verifier checks \(h_1>.1307\) and
\[
 .06\left(h_1-\sum_{i=2}^{50}|h_i|(.096)^{i-1}
             -.1(.096/R)^{51}/.096\right)>.06^2 .
\]
Thus a reflection-fixed profile captured in §4 must have
\(|z|<.06\).

The angular terms through degree two are
\(\ell z-T s^2-Z z^2\), with
\(0<\ell<.746,\ T>3.84,\ Z-T>12.8\).
For real \(.06\le\rho\le.075\) the upper bound
\[
 \Phi\le \frac{.746^2}{4(12.8)}-3.84\rho^2+
      \sum_{i=3}^{50}a_i\rho^i+1000001(\rho/R)^{51}<-.002
\]
follows by completing the square and checking both endpoints by
convexity in \(\rho^2\). All competitors from §4 with
\(\sigma\le.047\) and the captured reflection-fixed ones now
lie strictly within \(\rho<.06\).

For \(r_0=.06,\ \epsilon=.00245\), the variation of the Hessian
from zero on the real ball of radius \(r_0\) is bounded by
\[
 \sum_{i=3}^{50}i(i-1)a_i r_0^{i-2}
 +\frac{2M}{\epsilon^2}((r_0+\epsilon)/R)^{51}.
\]
This uses the product rule for the polynomial and Cauchy's second
derivative estimate on a complex line in each real unit direction.
For \(\Phi\) the bound is below .5. For \(J\) it is below .36 even
after adding \(2a_2\). With the linear term \(-2qs/\sqrt3\) of
\(J\) we obtain
\[
 7I<-D^2\Phi<34I,\qquad \|D^2 J\|<.36,\qquad |\nabla J|>.9 .
\]

## 6. The transition diagram

The superlevel \(\Phi\ge-.002\) inside the real \(\rho\le.06\)
ball stays strictly away from its boundary. It is compact, and
its image is relatively open and closed in the completed space
over \(K\ge L_1\) by chart openness and compactness. Strict
concavity makes it connected with a unique peak, necessarily
the enclosed shooting solution. Reflection puts the peak at
\(s=0\), and \(\ell>0\) implies \(z>0\) there. Strict radial
decrease from the peak gives a closed disk and one strictly convex
oval at each lower angular level through \(L_1\).

The affine subset is exactly \(z=0\). Its angular function is even
in \(s\), strictly concave, and maximal at the seed. This gives
two transverse affine marks below \(K_1\), just the seed at
\(K_1\), and no affine points above. The normalized \(w(-1)\)
is negative by continuation, so positive \(z\) means negative
sign. This proves the table, including a strictly increasing path
from the seed to the peak on the reflection-fixed line.

Finally the outward normal on a level oval turns at speed at least
\(7/(.746+34r_0)\) per unit arclength. The gradient of \(J\) turns
at speed at most \(.36/.9\), strictly smaller. Its winding is zero
because it extends without zeros over the enclosed disk. The normal
has winding one. The relative angle thus crosses a multiple of
\(\pi\) exactly twice per oval, transversally, giving precisely two
nondegenerate extrema. The [signed crossing argument](AFFINE_SIGN.md#5-exact-signed-counts-throughout-the-upper-strip)
gives the stated prescribed-ratio counts.

## Replay

Run with python-flint and assertions enabled.

~~~sh
python3 -B one_disk.py
~~~

The [verifier](one_disk.py) uses rational arithmetic with outward
square root bounds, and Arb enclosures for the existing shooting
certificate. The [recorded output](one_disk_replay.txt) and analytic
proof are outside Lean.
