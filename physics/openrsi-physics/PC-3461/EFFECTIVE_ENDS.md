# Quantitative matching to the outgoing regular axis

Use ordered profiles with \(\Lambda=-1,c=1\), including the regular
divided mode at affine resonance. In the notation of the
[interior transfer](EFFECTIVE_TRANSFER.md), set
\[
 \chi=3m-1=\gamma^2,\qquad
 M=10^{220}\chi^{-5},\qquad H_*=1000\log M,\qquad y=10^{-30}.
\]
Here \(1/3<m<1/2\) is the upper homogeneous root and all times
are in the scaled variable \(t=\gamma s\). The constants below apply
for every \(0<K<32/729\). In particular there is no loss as \(K\)
decreases to zero.

**Theorem.** Suppose the [scaled interior](SCALED_CORE.md)
provides a segment of length at least \(H_*+1\), with the orientation
and smallness in [the transfer data](EFFECTIVE_TRANSFER.md#1-data-and-estimates).
Then the outgoing end of that profile passes through the graph of
§3. Matching to its regular axis determines the terminal \(P\) and
the length locally, with the latter determined by a strictly increasing
angle equation. The two matching steps work also at a divided mode.
The scalar equation left at the incoming cut has an explicit error
of strict sign, given in §5. In particular
\[
              n\gamma\ge\max(10^{14},5000\log M)                 \tag{1}
\]
suffices for this conclusion at **at least one end** of every
order-\(n\) profile.

**Two long sides.** If the scaled interior contains an upward crossing
of \(R=0\) and has lengths at least \(H_*+1\) on both sides of
the crossing, the profile is non-affine, \(K\) is regular there
and the central mode angle is a local coordinate on its fixed-\(K\)
fiber. This excludes any compact additional fiber component entirely
in this regime. See §6 for the precise angle-lift argument.

The length condition in (1) does not force both sides to be long.
The incoming-axis analysis in the one-long-side case and a uniform
treatment of smaller \(n\gamma\) are still required for a numerical
connectivity threshold. The proof below uses analysis outside Lean.

## 1. Regular axis and volume coordinate

Use the inward volume variable \(x\) at the outgoing axis with
\(Q_x(0)=1\). Put
\[
 X=\chi x,\quad L=\chi Q,\quad G=m+\chi F,\quad
 D=F'',\quad W=G_{xxx}/G=\chi^3 B .
\]
In §§1–3 primes on volume functions mean differentiation in \(X\).
The [profile equations](MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
give
\[
 L''=2+6F,\qquad D'=G B/\chi,\qquad
 (L^3B)'=-10L^2D .                                                 \tag{2}
\]
For the affine double end the reference functions are
\[
 L_0=X(1-X)^2,\qquad F_0=X-1,\qquad G_0=m+\chi(X-1).
\]
Choose the cut \(X_c=1-y\), and put \(X_0=\chi/1000\).
All shooting parameters here use the volume normalization at the
axis. The state at \(X_c\) uses the scale-free transfer coordinates
in the **outward** orientation.

Write \(F(0)=-1+b,\ F'(0)=1+d,\ D(0)=\lambda\),
\(g_0=(1-2\chi)/3+\chi b,\ p_0=\chi^2(1+d)+2g_0(1-g_0)\).
By [the regular jet formulas](MATCHING.md#2-initial-data-without-a-coordinate-scale),
\[
 J=\frac{2g_0p_0[\chi^3\lambda+2(1-g_0)(p_0-g_0)]-K}{\chi^2}=0 .
\]
With \(K=8m^3(1-m)^2(1-2m)\), this is a polynomial, zero at
\(b=d=\lambda=0\). The sum of absolute coefficients in all four
variables including \(\chi\) is below 600. At the origin in the
shooting parameters
\[
 J_b=\frac{4(1+\chi)}{81}(40-75\chi+27\chi^2-20\chi^3)>.3,\qquad
                 0<J_d\le J_b/4.
\]
Thus \(b_d\in[-1/4,0]\). For complex \(|d|,|\lambda|\le M^{-4}\)
the equation determines a unique \(b\) in \(|b|\le10^5 M^{-4}\)
by the iteration \(b\mapsto b-J/J_b(0)\). Its constant term is
below \(4001M^{-4}\) and the derivative in the disk is below .01
by the coefficient sum and degree at most 6 in the shooting
parameters. For real parameters \(p_0>0\), the bracket is positive
and therefore \(g_0>0\), even when \(1-2\chi\) is arbitrarily small.
Indeed at the reference point \(p_0=(2-\chi)^2/9\),
\(p_0-g_0=(1+\chi)^2/9\).

## 2. A polynomial loss for both propagation directions

If \(.9X\le |L|\le1.1X\) and \(|G|\le1\) on an axis interval,
integration of (2) gives
\[
 \|B\|_\infty\le 6\|D\|_\infty,\qquad
 \|D-D(0)\|_\infty\le 6(X_{\rm end}/\chi)\|D\|_\infty .
\]
This applies to the nearby complex solutions up to \(X_0\).
Indeed \(\|D\|\le2|\lambda|\) there, and integration of \(F'',L''\)
strictly improves the two initial bounds. Existence and holomorphic
dependence at the axis follow directly by integrating \(D'\) after
substituting \(B=-10 L^{-3}\int_0^X L^2D\) and obtaining \(F,L\)
by integration from the initial values. On a sufficiently short
axis interval this is a contraction on a fixed ball about \(\lambda\)
in continuous functions. With \(L/X\) bounded away from zero the
integral after substituting \(v=Xu\) has a bounded Lipschitz constant
before the last integration. For real data uniqueness identifies
the solution with the regular germ.

On \(X_0\le X\le X_c\) assume
\[
       |F-F_0|,\ |F'-1|,\ |L-L_0|,\ |L'-L_0'|\le M^{-1}.        \tag{3}
\]
The same estimates apply when solving **backwards**, with no
regularity assumption in this middle interval. The oscillator in (2)
has the positive energy
\[
        E=|D|^2+A|B|^2,\qquad A=G_0L_0/(10\chi).
\]
For the reference coefficients the cross terms cancel and
\(E'=(G_0'/G_0-5L_0'/L_0)A|B|^2\).
Under (3) the extra contribution is at most \(E\). In fact,
\(G_0\ge 1/4000,\ L_0\ge\chi\,10^{-63},\ |L_0'|\le1\).
The perturbation coefficient in the cross terms is bounded by
\[
 \sqrt{10G_0/(\chi L_0)}
 \left(\frac{|G-G_0|}{G_0}+\frac{|L-L_0|}{|L|}\right)
 \le 3 M^{-1/3},
\]
using \(1/L_0,\sqrt{10G_0/(\chi L_0)}<M^{1/3}\).
The diagonal perturbation is at most \(6|L'/L-L_0'/L_0|
\le24M^{-1/3}\). These estimates apply also to complex coefficients.
For any two points in the interval the ratio of the energies
of a nonzero mode, in either direction, is below
\[
 e\cdot4000(4\cdot10^{63}/\chi)^5<M^2 .                            \tag{4}
\]
Indeed \(G_0\) increases and \(L_0\) has just one maximum, so these
are bounds for the integrated absolute logarithmic derivatives.
Also \(M^{-1}<A<M\).

For the small forward shooting data of §1 we have
\(\sqrt{E(X_0)}\le 20|\lambda|\), since \(A(X_0)<1\).
Consequently \(|D|,|B|\le M^2|\lambda|\) and direct integration
strictly improves (3). This continues the solution to \(X_c\).
Real data have \(G>0\) since \(F'>0\), and \(Q>0\) off the axis.
The metric coefficient
\[
      p=2G(1-G)+\chi^2(L'F'+L D-\chi L(F')^2/G)
\]
stays positive by the polynomial conservation law of
[the order-one chart](ONE_DISK.md#3-the-complex-chart-and-its-majorants).
At \(p=0\) that law gives \(K=-GQ p_x^2\le0\). The identity holds
by continuation of the regular germ while \(G>0\).

## 3. Transverse terminal graph

Write \(\xi=S^{-1}\Gamma\) as in the interior transfer. At the cut
the scale-free state in the outward direction is
\[
 \begin{split}
 R&=-L'/\sqrt L,\qquad
 P=-\sqrt L[2 F'/G+p'/(\chi p)],\\
 \Gamma&=(\chi L D/G,-\gamma L^{3/2}B).
 \end{split}                                                       \tag{5}
\]
The reference values \(R_*,\pi_*\) are \(R^a(-y),P^a(-y)\) of
[the affine exit](EFFECTIVE_TRANSFER.md#5-the-outgoing-affine-comparison).
In particular \(R_*=R_a(\pi_*)\), \(5y<-\pi_*<9y\).

For the affine variation \(b=b(d,0)\), the radial polynomial is
\(L=X[(1-X)^2+3bX+dX^2]\). At the reference,
\(L_d=X_c^2(3b_d+X_c)>.24,\ L_d'>0,\ L_0'=-y(2-3y)\).
Hence
\[
             R_d<-.1/y^2,\qquad |P_d|<10^8/y .                   \tag{6}
\]
For the second bound observe that at the cut \(G,p>.3\) and
\[
 \frac{p'}{\chi}=2(1-2G)F'+\chi\left(L''F'
 -\chi L'(F')^2/G+\chi^2 L(F')^3/G^2\right)
\]
on the affine locus. The moduli of \(F,F',L,L',L''\) and their
first affine variations are below 20. Substitution bounds the
bracket in (5) by \(10^4\) and its first variation by \(10^7\).

The holomorphic vector \(v=\xi/\lambda\) extends to \(\lambda=0\).
At the center \(M^{-4}<|v|<M^4\). For the lower bound divide (2)
by \(\lambda\) and take the limit. The initial layer gives
\(|D(X_0)/\lambda|\ge.98\), then (4) bounds the energy below.
The two multipliers of \(D,B\) in (5) have modulus above \(M^{-1}\)
and \(\|S\|\le5\). On the entire complex domain the moduli of
\(R,P,v\) are below \(M^5\), using (2), (3), (5),
\(|G|,|p|>.3\) at the cut and \(\|S^{-1}\|\le 2\).
Thus first and second derivatives on the half domain are bounded
by \(M^{15}\) by Cauchy.

For real inputs use signed radius \(z_e=\lambda |v|\) and a local
clockwise lift \(\theta_e\) of the unit vector \(v/|v|\). On the
ball \(\|(d,\lambda)\|\le M^{-110}\), \(|v|>M^{-4}/2\).
The first and second derivatives of \(R,P,z_e,\theta_e\) there
are bounded by \(M^{60}\) by the norm and angle formulas. At the
center the differential of \((R,z_e)\) is upper triangular and
has inverse norm at most \(M^{15}\) by (6), \(|v|>M^{-4}\)
and the sharper first derivative bound \(M^{10}\) for \(R\).
The inverse covers \(|R-R_*|,|z_e|\le M^{-130}\) by applying the
fixed central inverse to the residual. Its Lipschitz constant
after subtraction from the identity is at most
\(M^{15+60-110}\) and the constant correction is below
\(2M^{15-130}\). We obtain the graph
\[
        P=P_e(R,z_e),\qquad \xi=z_e e_{\theta_e(R,z_e)} .
\]
Here \(e_\theta=(\cos\theta,-\sin\theta)\) in the transfer coordinates.
At \(z_e=0\) this gives precisely the regular divided mode line.
On the graph domain,
\[
 P_e(R_*,0)=\pi_*,\qquad |P_{e,R}|<.01,\qquad
 |P_{e,z_e}|,\|D\theta_e\|\le M^{80}.                             \tag{7}
\]
For the small derivative, at the center it is \(P_d/R_d\).
Throughout the parameter ball the change in the forward differential
is at most \(M^{-50}\). The inverse differential changes by at most
\(2M^{30-50}\) by the inverse difference formula. Multiplying by
the forward \(P\) differential of size at most \(M^{10}\) still
leaves an error below \(M^{-9}\).

## 4. Why actual long profiles reach this graph

Start at the incoming cut of the given segment, in the direction
of the long transfer. Its state is in the small solution ball
of [the transfer theorem](EFFECTIVE_TRANSFER.md) up to a time
\(T_0\ge H_*+1\), with \(|P(T_0)|<10^{-36}\).
Continue until the first subsequent time with \(P=\pi_*\) or
\(P=10^{-25}\). Such a time exists. Up to either boundary the
transfer estimates apply by continuation. Indeed on any subinterval
starting at the same initial point the boundary solution coincides
with the actual one while the latter stays in the uniqueness ball.
The weighted bound \(j\le10^{-22}(e^{-t/2}+e^{t-T})\) keeps it
strictly inside the radius \(10^{-20}\) ball. The inverse
coordinates persist there by their strict inclusion as well.
The regular axis is at finite time with unbounded \(R\).
The positive boundary is impossible, since there \(R>1\) and
\(2u=RP-Z-A>0\) by the quadratic estimates of
[the shell inverse](EFFECTIVE_TRANSFER.md#2-uniform-coordinates-on-the-energy-shell),
whereas \(U\le U_0\) by
[the tangent inequality](EFFECTIVE_BAND.md#1-one-interval-containing-almost-all-zeros).

Let \(T'\ge H_*+1\) be the first negative boundary time.
By the outgoing comparison the state there has
\[
 P=\pi_*,\quad |R-R_*|<2\cdot10^{-16}e^{-T'/2},
 \quad \|\xi\|\le 10^{-22}e^{-T'/2},\qquad e^{-T'/2}\le M^{-500}.
\]
Use inward volume coordinates translated and rescaled so that this
point has \(X=X_c,\ L=L_0(X_c)\), before imposing unit axis slope.
Then
\[
 |F-F_0|,\ |F'-1|,\ |L'-L_0'|,\ |D|,\ |B|< M^{-495}             \tag{8}
\]
there. For detail, the shell inverse on
\(|g|,|w|,|P|\le10^{-8}, |R|\le3\) has output bounded by \(10^{-7}\).
The line segment comparing the two cut states is in the half-radius
box for the small coordinates and \(|R|<2.1\). Cauchy bounds
the inverse derivatives by 100. Use \(G=m e^{\chi f}\),
\(F'= -GV/(\gamma\sqrt L)\), (5), and \(L_0(X_c)>.9y^2\).
Here \(g,w\) in the shell inverse denote the scaled mode components.

Propagate (8) **backward in \(X\)**. As long as (3) holds, (4)
implies \(|D|,|B|\le M^{-492}\), since \(M^{-1}<A<M\).
Integrating (2) now bounds all four errors in (3) by \(M^{-490}\).
This proves continuation to \(X_0\), since \(L>0\) there and
throughout the interval. In particular
\(L(X_0)<1.01X_0,\ L'(X_0)>.99\). With \(0<G<1\) on the
actual profile, \(|L''|\le4/\chi\). Thus the actual axis is at
\(X_A\in[X_0-2X_0,X_0)\) with
\(.9<L'<1.1\) between it and \(X_0\).
Otherwise integrating \(L'\) gives a zero even sooner.

Use the first estimate of §2 with \(X-X_A\) in place of \(X\).
It gives \(\|D-D(X_A)\|_\infty\le.012\|D\|_\infty\) on the
remaining interval, hence \(\|D\|_\infty\le2|D(X_0)|\)
by comparing both terms to the axis value.
Thus integration back to \(X_A\) gives all four errors in (3)
below \(M^{-488}\). The reference \(L_0\) has slope above .9
here, so \(|X_A|<2M^{-488}\) and
\(|L'(X_A)-1|<M^{-487}\).

Finally normalize the actual slope \(l=L'(X_A)\) to one by
\(\widetilde X=(X-X_A)/l,\ \widetilde L=L/l^2\).
The parameters \(b,d,\lambda\) in this normalization have moduli
below \(M^{-485}\), since the two derivatives of \(F\) acquire
factors \(l,l^2\). Thus we have precisely a regular shot of §1.
The cut \(\widetilde X=X_c\) differs from \(X=X_c\) by less than
\(M^{-486}\) in the old variable. Its time \(T\) differs from
\(T'\) by less than \(M^{-484}\), using \(|dt|=|dX|/\sqrt L\)
and \(L>.5y^2\) in this short interval. This last bound also
holds if a short forward continuation in \(X\) is needed, by
\(|L''|\le4/\chi\). The transfer ball persists across the change,
by the local differential equations there, whose speeds are below
\(M\) in the uniqueness ball. Consequently \(T\ge H_*\), and
the state at this normalized cut is on the graph (7), with
\(|P-\pi_*|<M^{-145}\) by the derivative bounds of §3.
For an affine profile the divided mode line agrees by uniqueness
of the regular mode germ. This proves actual entry, including when
\(K\) is arbitrarily small.

## 5. Solving the terminal equations

Allow arbitrary small incoming transfer data
\(|Y_i|,|z|\le10^{-25}\), \(\xi(0)=z e_\theta\), either reference
\(R_c\), and \(T\ge H_*\). In the transfer with \(P(T)=\pi\)
write \(R_T=R(T)\), \(X_T=\xi(T)/z\), extended by division when
\(z=0\). Use \(E_T=e^{-T/2}\le M^{-500}\).
For \(|\pi-\pi_*|\le M^{-145}\),
\[
 \begin{gathered}
 |R_T-R_a(\pi)|<2\cdot10^{-16} E_T,\qquad
 |\partial_\pi R_T|<.44,\qquad E_T/40\le |X_T|\le40E_T,\\
 |\partial_T R_T|,\ |\partial_z R_T|,\ |\partial_\theta R_T|,\
 |\partial_\pi X_T|,\ |\partial_T X_T|,\
 |\partial_z X_T|,\ |\partial_\theta X_T| \le M^2 E_T .           \tag{9}
 \end{gathered}
\]
Here all partial derivatives hold the other supplied data fixed.
For derivatives in the incoming data apply Cauchy on the larger
transfer domain to the outgoing comparison error and to the
normalized propagator \(e^{T/2}\Pi(T,0)\), bounded by 40 there.
The comparison error before adding \(R_c(T)-2\) also has
\(\pi\)-derivative below \(10^{10}E_T\). For length derivatives use
\(\partial_T R_T=\dot R(T)-P'(T)\partial_\pi R_T\) and the same
formula for \(X_T\), where dots denote the vector field and
\(P'\) here denotes the time derivative.
At the affine state the corresponding terms
\(\dot R_a-P'_a R'_a(\pi)\) cancel identically. The vector field
on the segment between the two terminal states has derivative
below \(M\), by the shell inverse and the scaled equations.
This proves (9), also for the divided vector by its homogeneous
equation.

Let \(j\) be the integer specifying a terminal lift. First impose
\[
     z_e=(-1)^j z |X_T|,\qquad \pi=P_e(R_T,z_e).                   \tag{10}
\]
The two inputs stay inside (7) since
\(|R_T-R_*|\le .43 M^{-145}+2\cdot10^{-16}E_T\).
The right side of the second equation has \(\pi\)-derivative
of modulus below .01 by (7), (9), and differs at \(\pi_*\)
from \(\pi_*\) by at most \(M^{81}E_T\). Thus it maps the
specified interval strictly into itself and gives one solution
there. Its derivatives with respect to \(T,z,\theta\) are below
\(M^{84}E_T\) in modulus by implicit differentiation.

With this solution substituted, let
\[
 \Psi(T,z,\theta)=\varphi(T)-\theta_e(R_T,z_e).
\]
Matching the mode is exactly \(\Psi=j\pi_{\rm circ}\), where
\(\pi_{\rm circ}\) is the circle constant. This condition at zero
radius matches the divided mode. From (7), (9), (10) and the
[interior angular derivatives](EFFECTIVE_TRANSFER.md#4-differentiating-the-matching-equations)
we have
\[
 |\Psi_T-\omega/\gamma|<10^{-8},\qquad
 \Psi_\theta>1/3000,\qquad |\Psi_z|<M^3 .                         \tag{11}
\]
Indeed the change in any of the three angular derivatives from
the frozen \(\pi\) value of \(\varphi\) is bounded by
\(M^{170}E_T\), using \(|\partial_\pi\varphi|\le4\cdot10^{12}\).
For the original \(z\)-derivative use (9) and \(|X_T|\ge E_T/40\).
The angle lift is continuous in length since the graph neighborhood
is contractible. For each choice of \(j\) the target above the
initial value at \(H_*\) is attained exactly once, and the matched
time has \(|\partial_z T|<M^3\).

The remaining matching scalar is the incoming \(P(0)\). Write
\(P_s(0)\) for the stable half-line value at the same incoming data,
and set \(D_T=P_s(0)-P(0)\) after (10) but before imposing the angle.
Then
\[
 \begin{aligned}
 10^{-30}e^{-T}&<D_T<10^{-28}e^{-T},\\
 |\partial_T D_T|&<10^{-27} e^{-T},\qquad
 |\partial_z D_T|<M^2 e^{-T}.
 \end{aligned}                                                     \tag{12}
\]
For the first line restrict the stable trajectory to \([0,T]\).
Its terminal \(P_s(T)\) has modulus at most \(10^{-22}E_T\).
Integrate \(\partial_\pi P(0)\), within relative error \(10^{-13}\)
of \(K_P(0,T)\in[e^{-T},2e^{-T}]\), from \(\pi\) to \(P_s(T)\).
The integration length is between \(4y\) and \(10y\).
For \(\partial_T\), use
\(\partial_T P(0)=(\partial_T\pi-P'(T))\partial_\pi P(0)\)
and \(|P'(T)|\le 20y\) by (3) of the transfer proof and the
equation \(P'=RP/2-Z\). For the derivative in \(z\) at fixed
\(\pi\), the comparison with \(P_s(T)\) just used holds with
absolute upper bound \(10^{-24}e^{-T}\) also for complex
incoming data of modulus up to twice the original radius.
Indeed the weighted derivative argument of the interior transfer
uses only absolute values. Thus Cauchy on radius \(10^{-25}\)
applies before substituting (10). The \(\partial_z\pi\) term
is bounded by (9)–(10). After the angle equation is imposed the
total \(z\)-derivative of the error is therefore below \(M^5e^{-T}\).

For the implication of (1), take the longer side if there is a
crossing and the entire oriented interval otherwise. Its length
is at least \(n\gamma/4\) by the scaled theorem, hence at least
\(H_*+1\). The estimates apply without any assumption on the
other end.

## 6. Two terminal matches from a crossing

Take an upward central crossing with both required segments and
orient time outwards separately. Each reference is \(R_c=2\tanh t\),
with \(Y_i=0\). Write \(S(z,\theta)\) in this section for the
stable initial \(P_s(0)\) at \(\xi(0)=z e_\theta\).
We use the following real bounds for \(|z|\le10^{-25}\),
\[
       10^{-21}\gamma z^2\le S(z,\theta)\le10^{11}z^2 .           \tag{13}
\]
Indeed the weighted half-line contraction of the interior transfer
gives \(j(t)\le 10^3 |z| e^{-t/2}\) by the same iteration with
the smaller input radius. Integrate \(P'=RP/2-Z\) backwards,
\[
 S(z,\theta)=\int_0^\infty
              \exp\left(-\int_0^t R/2\right) Z(t)\,dt .
\]
The exponential kernel has modulus below \(2\) since
\(R=2\tanh t+Y\) and \(\int|Y|\le 2\cdot10^9|z|\).
Use \(|Z|\le10^4 j^2\). The same bound on \(P(t)\) holds
at any later starting time by the identical estimate on the tail.
The upper bound holds also on the complex \(z\)-disk.

For the lower bound it suffices to work for
\(0\le \tau=t/\gamma\le h=10^{-5}\).
There \(|R|<3\cdot10^{-5}\). In \(\tau\) the matrix of the
original mode is
\[
 \begin{pmatrix}\gamma R-\chi V&1\\-10G&-3\gamma R/2\end{pmatrix}.
\]
Its norm is below 7, and \(|\Gamma(0)|\) lies between
\(|z|/2\) and \(5|z|\). Hence \(|\Gamma|\le6|z|\),
\(|d\Gamma/d\tau|\le 42|z|\). Use the shell relation for \(w\)
and \(|P|\le10^{11}|z|^2\) to get \(|V|\le10|z|\).
The \(g\) equation gives
\[
             dV/d\tau=g+\gamma RV/2-\chi V^2 .
\]
If \(|g(0)|\ge.1|z|\), then \(V\) has derivative of one sign
with modulus at least \(.08|z|\) throughout this interval. Thus
\(\int_0^h V^2\,d\tau\ge(.08z)^2 h^3/12\) by the double-integral
formula for variance. Otherwise \(|w(0)|>.4|z|\) gives
\(|V(0)|>.001|z|\) by the shell formula at \(R=0\). Since
\(|dV/d\tau|<7|z|\), the same integral bound holds.
Using \(Z\ge3V^2/4\) and the kernel lower bound \(1/2\) on this
short interval proves (13), including the zero-amplitude case.

Parametrize the rightward central \(\Gamma\) by its Euclidean norm
\(r\) and clockwise angle \(\eta\). On reversal its second
coordinate changes sign. In the two respective transfer coordinates
the radii are \(z_i=\alpha_i(\eta)r,\ 1/5\le\alpha_i\le2\)
by the bounds on the change of basis in the transfer proof.
The initial angles \(\theta_i\) depend only on \(\eta\) at fixed
\(K\). Given both terminal lifts, solve the two angle equations
locally for the times \(T_i\) by (11). The last scalar equation
at the crossing is
\[
       \sum_i S(z_i,\theta_i)=\sum_i D_{T_i}.                     \tag{14}
\]
Indeed the two initial \(P\) values must sum to zero, and then
the inverse on the energy shell matches the full state under
reversal. If an actual time equals \(H_*\), the implicit function
argument still applies at that endpoint by the strict estimates
and local smoothness at every finite time.

By (12)–(13), at each actual solution, writing
\(E=\max_i e^{-T_i/2}\), we have
\[
                       M^{-2} E\le r\le M^2 E .
\]
In particular \(r>0\). The original smallness of the two \(z_i\)
needed for the estimates follows directly from the scaled interior.
Since \(E\le M^{-500}\), differentiation of the holomorphic function
\(S(z,\theta)/z^2\), bounded by \(10^{11}\), shows that
\(S_z\ge 10^{-21}\gamma z\) at both positive radii.
Indeed the quotient derivative has modulus below \(10^{38}\) on
the half disk by Cauchy and the real quotient has the lower bound
in (13). Thus the left side of (14) has \(r\)-derivative at least
\(10^{-22}\gamma r\), whereas the right side has derivative
of modulus at most \(4M^5 E^2\). The former is strictly larger.

It follows that \(r\) is determined smoothly by \(K,\eta\).
The crossing is transverse by the interior estimates. Equations
(10)–(14) thus give local coordinates on the profile space:
integration and a common volume rescaling construct the profile,
and evaluating the state at the crossing gives the inverse.
All inequalities used to solve the equations are strict and the
analytic maps vary smoothly in \(K\) at each fixed \(0<K<32/729\).
The local mode order is unchanged by simplicity of its zeros
and endpoint regularity.

Finally the selected upward crossing is unique. On the given
segments this follows from the scaled interior estimates, and on
the outward extension to the cut we have \(R>1\) for \(t\ge H_*\).
Between the cut and either axis the nearby double-end polynomial
has just one simple zero of \(L'\), a maximum. Indeed on
\(0\le X\le1/2\), \(L''\) is within \(10^{-3}\) of \(6X-4\);
from \(1/2\) to \(X_c\), \(L_0'=(1-X)(1-3X)\le-y/2\)
and (3) applies. Thus the upward crossing varies continuously.
On a compact fixed-level component entirely of this type the
nonvanishing central mode has a continuous **real** angle lift:
start at the regular right-axis mode direction and transport
backwards to the crossing, as in
[the angle argument](NEAR_EXTREMAL.md#6-excluding-additional-components-and-varying-the-level).
The initial direction is fixed by the sign of \(G_{xx}\) there,
which cannot vanish on such a component. Near the axis the first
mode coordinate is of order \(X\) with nonzero leading coefficient
and the second \(O(X^{3/2})\), so the starting angle extends
continuously. The lift would have to attain its maximum, impossible
for a local coordinate. This proves the two-sided assertion.

## Replay

Run the [algebra and scalar checks](effective_ends.py) with
assertions enabled and SymPy, together with the two input checks.

~~~sh
python3 -B scaled_core.py
python3 -B effective_transfer.py
python3 -B effective_ends.py
~~~

See the [recorded checks](effective_ends_replay.txt). These verify
symbolic identities and selected numerical margins. The ODE
continuation, inverse and matching deductions are written proofs.
