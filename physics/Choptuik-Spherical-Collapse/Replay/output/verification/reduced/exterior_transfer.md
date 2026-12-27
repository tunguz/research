# From the early cone to the limiting Bondi mass

This gives the continuum argument for the cylinder and the fixed-member
limit in [exterior](exterior.md). The numerical comparisons are those in
[the checker](exterior.py), with [the saved enclosures](exterior.json).
All estimates to first contact are on **finite** regions. Only after
first contact has been excluded do we take limits, with \(p>0\) fixed.
Two simplifications in §6 use the same exterior comparison. Its clock
bound forces infinite cylinder time, and its field bounds give an
integrable tail directly from the original compact data. Time averages
then suffice to identify the limiting mass.

## 1. Interfaces and causal domain

Assume a regular spherical characteristic solution with the
[compact family](../../../plan/centre_cone/bondi_stage4_smooth_family.md#initial-cone),
and the two inputs below for the **same** member and selected incoming
generator. Write \(i=n-10,\ C=16384,\ R=C R_i=C e^{10T}R_n\).
Use \(R\) as unit of radius, mass and time throughout the proof.

* The regular inner evolution and [prehistory and harmonic comparison](exterior.md#comparison-to-the-harmonic)
  give a complete escaping launch at generator clock \(iT\). Outside
  this generator through launch, \(|q|,|Q|\le .35,\ 0\le k\le .51\).
  Let \(v\) be the radius of an incoming ray **on the launch**.
  The selected label is \(v_0=1/C\). At \(x=1\) on the launch,
  \(Y<.00012\). For \(1\le v\le V=\sqrt{R_0/R}\), \(V\ge10^{30}\),
  \[
   |Q(0,v)-G(iT-\log(Cv)+8)|<.000040,\quad |Q(0,v)|<.00258,
  \]
  where \(G\) is the real first harmonic of amplitude at most .00253
  and frequency \(\pi/T\). For \(v>V\) only \(|Q(0,v)|\le.35\)
  is needed. The zero in these data denotes elapsed time from launch.
* The [terminal estimate](terminal.md#2-a-weaker-floor-allows-a-coarser-sweep)
  gives a regular inner solution through first marginality on \(v_0\),
  at \(u_A\), followed by strict trapping. In the present units the
  marginal radius is at least
  \(\alpha=.00043\,e^{-10T}/C\). It is essential that this is a ray
  tracked from the launch. A trapped sphere without this identification
  would not justify the later lower mass comparison.

Here \(u\) is half central proper time, translated to vanish on launch.
At fixed outgoing time \(u\) write \(x\) for areal radius and use
\[
 \begin{gathered}
 b=\bar g,\quad d=b/g=1-2m/x,\quad k=d^{-1}-1,\quad
 h=(x\psi)_x,\quad q=x\psi_x=h-\psi,\quad Q=xh_x,\\
 Y=q^2-\tfrac12\log d,\qquad D=\partial_u-b\partial_x .
 \end{gathered}
\]
Only in this note the two null derivatives of radius are
\(\nu=x_u|_v=-b,\ \lambda=x_v|_u=\kappa d\).
At regular untrapped points the
[null equations](../../../plan/centre_cone/bondi_stage4_characteristic_hole.md#domain-and-equations)
give
\[
 \lambda_u|_v=2\kappa\nu m/x^2,\quad
 m_x=dq^2,\quad Dm=-bd Z^2,\quad
 Z=-xD\psi/b,\quad W=q-Z,\quad P=Q+kq .
                                                               \tag{1}
\]
In particular \(W=(x/b)\partial_u\psi|_x,\ P=(x/b)\partial_u h|_x\).
On launch \(\lambda=1\), and it stays at most one on the escaping part.

We use the regular local characteristic equations and uniqueness, with
the positive-radius continuation argument of the
[finite rectangles](../../../plan/centre_cone/bondi_stage4_characteristic_hole.md#continuation-on-finite-rectangles).
Here is the part of that argument needed at the end. On any finite
label rectangle \(v_0\le v\le v_2,\ 0\le u\le u_A\) while the outgoing
expansion is nonnegative, radius is bounded below by the positive
radius on \(v_0\). The mass lies between 0 and the finite launch mass
\(M_0\). Integrate \((\log(-\nu))_v=2\kappa m/x^2\) from the regular
inner edge, using \(\kappa\le\kappa(0,v)\). The two scalar equations
for \(\zeta=x\psi_u|_v,\ \vartheta=x\psi_v|_u\) are
\(\zeta_v=-\nu\vartheta/x,\ \vartheta_u=-\lambda\zeta/x\).
Integrating first in \(v\), then in \(u\) and using Grönwall bounds
both. Thus \((\log\kappa)_u=2\zeta^2/(x\nu)\) gives a positive lower
bound on this compact rectangle. These are continuation bounds for
the [regular null integral equations](../../../plan/centre_cone/bondi_stage4_horizon.md#horizon-regular-evolution-and-a-scalar-sign-test)
through a limiting slice, including zero expansion. No uniform lower
bound in \(v_2\) is assumed.

The escaping times form an initial interval \([0,u_H)\) with
\(u_H\le u_A\). Indeed reaching arbitrarily large radii requires
positive outgoing expansion throughout by outgoing Raychaudhuri.
Earlier cones reach at least the same radii at fixed labels by
\(\nu<0\). If an untrapped finite rectangle at a limiting time reaches
radius \(>2M_0\), it continues a little farther with this radius
bounded below by some \(R_*>2M_0\). On every larger finite rectangle
a first zero farther out is impossible, since there \(x\ge R_*\)
and \(m\le M_0\). Also
\[
 \log\frac{\kappa(0,v)}{\kappa(u,v)}
 =\int_0^u\frac{2(-m_u|_v)}{x d}\,du'
 \le\frac{2M_0}{R_*-2M_0}
\]
on that exterior. Thus \(\lambda\) has a positive lower bound there
and these cones escape. This gives an initial open interval and,
by continuation on each finite rectangle at its supremum,
\[
                     x(u_H,v)\le2M_0\qquad(v\ge v_0).            \tag{2}
\]
The argument only requires the causal region through marginality.
All outgoing cuts before \(u_H\) meet \(x=1\) since \(x(u,v_0)\le1/C\).
On them \(M_B(u)=\lim_{v\to\infty}m(u,v)\) is finite, nonincreasing
and at least \(m(u,v_0)\ge m(u_A,v_0)\ge\alpha/2\). This already
supplies the lower bound for \(M_f=\lim_{u\uparrow u_H}M_B(u)\).

## 2. Exterior comparison before first contact

Fix a finite escaping cut through which \(Y_1=Y|_{x=1}\le.014\),
including a possible first equality. Use
\[
 t(u)=\int_0^u b(u',1)\,du',\qquad c_b=b(u,x)/b(u,1),\qquad
 y=\frac{x}{t+x}.
\]
In the exterior \(x\ge1\), \((\log c_b)_{\log x}=k\ge0\).
On each incoming ray \(dx/dt=-c_b\), hence \(v\ge t+x\).
All comparisons can first be made up to any finite incoming label.
These parts of the exterior are closed both along incoming rays to the
past and radially inward to 1. In particular, at fixed outgoing time
all radial integrals ending on \(v\le V\) involve only such labels.
The equations used below are
\[
 (xq)_x=Q,\quad (x(1-d))_x=2d q^2,\quad
 (\mathcal D+1)Q=\mathcal R=2kQ+2(1+k)q^3-3kq,\quad
 \mathcal D=(x/c_b)\partial_t-\partial_{\log x}.
                                                               \tag{3}
\]
Use \(A=.0033,\ B=.0043,\ N=.12265,\ H=.0336,\ D_2=.0004\).
The bootstrap at 1 gives \(1-d_1+2q_1^2\le.028\) and
\(|q_1|+B<N\).

### Near labels

For \(v\le V\) bootstrap \(|Q|\le Ay+B/x^2\). On the outgoing
radial segment \(y\) is nondecreasing. Integrating (3) yields
\[
 |q|\le Ay+(|q_1|+B)/x,\qquad
 1-d\le \frac{c_0+4NAy\log x}{x}+2A^2y^2,\qquad
 c_0=.028+4\sqrt{.014}\,B+2B^2.
\]
Here the joint bound at 1 is used before relaxing \(|q_1|+B\) to
\(N\). Split the cross term using \(\log x/\sqrt x\le2/e<.736\)
and \(2ab\le a^2+b^2\), charging \(.0023/x\) and
\((2NA\cdot.736)^2 y^2/.0023\). Dividing by the remaining lower
bound for \(d\) gives \(k\le H/x+D_2y^2=:\bar k\) by
[the cylinder comparisons](exterior.py). Thus
\(c_b\le e^H(1+x/t)^{D_2}\) for \(t>0\), by radial integration.
Along the incoming ray bound earlier radii by \(v\). With
\(z=v/(t+x),\ \theta=t/(t+x)\) this gives
\[
 z\le1-\theta+\frac{e^H}{1-D_2}\theta^{1-D_2}(1+z)^{D_2}
 \le\frac{e^H}{1-D_2}(1+z)^{D_2}.
\]
The right side before the last inequality increases with \(\theta\).
The checked inequality at \(z=1.05\) and monotonicity of
\(z/(1+z)^{D_2}\) give \(v\le1.05(t+x)\).

Since \(q^2\le(N^2/H+A^2/D_2)\bar k\), the opposite signs of
the two pure \(q\) terms in (3) give
\[
 |\mathcal R|\le\bar k(5Ay+(2B+3N)/x).
\]
Indeed \(2(1+H+D_2)(N^2/H+A^2/D_2)<3\). Integrate along the incoming
ray to obtain
\[
 Q(t,x)/x=Q(0,v)/v+\int_x^v \mathcal R\,d\xi/\xi^2 .             \tag{4}
\]
At an earlier radius \(\xi\), \(y\le y_\xi=\min(1,\xi/(t+x))\).
Under \(x\int_x^\infty(\cdot)d\xi/\xi^2\) the functions
\(\xi^{-2}, y_\xi/\xi, y_\xi^2/\xi,y_\xi^3\) cost respectively
\(1/(3x^2),\ y/x,\ .607y/x,\ 1.5y\) or less by splitting at
\(t+x\). The third uses
\(\max_{0<y\le1}y(\log(1/y)+1/2)=e^{-1/2}\).
Consequently the improved coefficients on \(y,x^{-2}\) are
\[
 .00258+5HA+.607D_2(2B+3N)+7.5D_2 A<A,\qquad
 H(2B+3N)/3<B .
\]
This excludes first contact, including the cylinder endpoint.

### Distant labels

For \(v>V\) the [far barrier](../../../plan/centre_cone/four_stage_cylinder.md#optional-replacement-for-the-far-collar)
uses \(a=.9999,\ w=.3501,\ \beta=8.01\),
\[
 F(y)=\frac{w y^a}{\sqrt{1-(\beta/a)w^2(1-y^{2a})}},\qquad
 |Q|\le F+B/x^2,\qquad v\le4(t+x).
\]
These inequalities are strict initially and on the join by the near
estimates, since \(.35y\le F\le2.62y^a\). Both are bootstrapped
together. For a far radial endpoint freeze \(F\) there, which dominates
the near bound \(Ay\) and all interior values of \(F\). Then
\(|q|\le F+(|q_1|+B)/x\). For \(f=1-d\) subtract the equilibrium
\(f_c=2F^2/(1+2F^2)\) with this frozen \(F\). The exact equation is
\[
 (\partial_{\log \xi}+1+2F^2)(f-f_c)=2d(q^2-F^2).
\]
Its kernel from \(\xi\) is bounded by \(\xi/x\) on positive terms.
Use \(f_1+2q_1^2\le.028\) before relaxing the other coefficients,
as above. This yields
\[
 f-f_c\le\Delta=(.03008+4NF\log x)/x,\qquad
 k\le2F^2+\frac{(1+2F^2)^2\Delta}{1-(1+2F^2)\Delta}
 \le .0315/x+2.001F^2 .                                        \tag{5}
\]
For \(x\le10^9\), \(y\le4x/V\) gives \(F<2\,10^{-13}\).
For larger \(x\) use \(\Delta<5\,10^{-9}\) by monotonicity of
\(\log x/x\), and
\(\Delta\le.03025/x+.00017F^2\) by \(\log x/\sqrt x<.00066\).
In \((1+2F^2)^2\le1+4.5F^2\) charge the extra \(4.5F^2\Delta\)
using the first bound. These are the two positive denominator checks
in the far comparison.

On both sets of labels \(k\le H/x+\min(.246,14y^{2a})\).
Integrate on the outgoing ray splitting at \(t/8\) when in range.
The two contributions beyond \(H\) are at most \(14/(2a\,8^{2a})\)
and \(.246\log(8(1+x/t))\). Thus \(c_b\le2(1+x/t)^{1/4}\).
The same clock comparison as above gives
\(z\le(2/.75)(1+z)^{1/4}\), hence \(z<4\).

For the field, \(yF'=F(a-\beta F^2)>0\) and
\(\mathcal D y=-y(1-y+y/c_b)\ge-y\).
Thus \((\mathcal D+1)(F+B/x^2)\ge(1-a)F+\beta F^3+3B/x^2\).
When \(F\le .0005/x\), (5) and (3) give
\[
 x^2|\mathcal R|
 \le 2(.03151)(.0048)+
 \max(2(1.032)(.12315)^3,3(.03151)(.12315))<3B .
\]
Otherwise \(x>10^9\). On the box \(k\le2.001F^2,\ |Q|,|q|\le F\),
the scalar cubic is affine in \(k\) and its extrema in \(q\) occur
at the ends or at \(q^2=k/(2(1+k))\). With \(c=2.001\) the total
including \(2kQ\) is bounded by
\([2c+\max(3c-2,2(1+cw^2),2c\sqrt{c/2})]F^3<\beta F^3\).
To reduce to this box first lower \(k\) by at most \(.0315/x\),
then clip \(q,Q\) by at most \(N/x,B/x^2\). Along those segments
\(|q|\le\min(247F,.351)\), \(|Q|\le1.001F\).
The derivative costs in this order are bounded by
\(2|Q|+3|q|,\ \max(6(1+k)q^2,3k),\ 2k\).
The checker bounds the total excess by \(200F/x<(1-a)F\).
The strict comparison therefore excludes either sign of field
contact. The clock comparison was strict too. Exhausting finite
incoming truncations proves the bounds up to the specified escaping
cut, with no condition imposed at spatial infinity.

## 3. The moving region and the virial estimate

Define \(s(v)=\int_1^v\lambda(v',1)\,dv'\) with the integrand taken
where each incoming ray crosses the cylinder. Use this clock only
through the last crossing on the chosen finite interval. The crossing
is unique by \(x_u|_v<0\), the labels increase, and \(s=t\) at the
cylinder by \(dx=-b\,du+\lambda\,dv\). Hence
\[
 1+s\le v,\qquad
 1\le x\le X(s)=(1+1.5s)^{3/5}\le1+s .
\]
The first inequality uses \(\lambda\le1\), the last \(X'\le.9\).
The entire moving region lies between launch and cylinder. Along
each such ray \(t+x\ge1+s\), since \(d(t+x)/dt=1-c_b\le0\).
For \(v\le V\) we therefore have
\(\sqrt x\,y\le1.5(1+1.5s)^{-1/10}\).
For \(v>V\) evaluate the clock bound **at the cylinder** to get
\(1+s>V/4\). Throughout its incoming segment
\(\sqrt x F\le2.62(1.5)^a(1+1.5s)^{.3-.4a}\).
Using the checked constants gives on both sets
\[
             x k\le K=.0346,\qquad \sqrt x\,|q|\le M=.13025 .
                                                               \tag{6}
\]

We record the separated [virial estimate](../../../plan/centre_cone/bondi_stage4_cylinder_virial.md#a-wedge-ending-at-a-cylinder),
since the lower bound on the mass enters here. From (1) and
\((x/b)Dq=Z+kq\),
\[
 \partial_u(dq^2/x^2-m/x^3)-\partial_x(bd q^2/x^2)
 =bd\,[(q+Z)^2+2q^2Z^2]/x^3 .
\]
Fix \(B_c\ge1\). Integrate between launch and a finite escaping cut,
on the wedge from the incoming ray \(v=B_c\) to \(x=B_c\). The
wedge remains regular and untrapped, even when its lower edge is
inside the cylinder. Let \(\sigma\) be its last inner radius,
\(m_\sigma\) its mass there, \(m_{\rm end}(x)\) the last outgoing
mass profile, \(m_{\rm in}(x)\) the mass along the lower edge, and
\(\mathcal J\ge0\) the integral of the right side. With
\(I_{B_c}(f)=\int bd f^2\,du\) at \(B_c\), one obtains
\[
 \frac{I_{B_c}(q)}{B_c^2}+\mathcal J
 =\frac{m_{\rm end}(B_c)}{B_c^2}-\frac{m_\sigma}{\sigma^2}
 +\int_\sigma^{B_c}\frac{m_{\rm end}(x)+m_{\rm in}(x)}{x^3}\,dx .
\]
Indeed the moving lower edge cancels its \(q^2\) flux, and on the
last slice integrate \(m_x/x^2\) by parts. For \(Z\) replace the
first mass by the initial one using
\(\partial_u m|_x=bd(q^2-Z^2)\). Both masses in the integrand are
at most \(x/2\). By (1) and \(B_c\ge v_0\),
\(m_\sigma\ge m(u,v_0)\ge\alpha/2\). Thus for \(f=q,Z\)
\[
 I_{B_c}(f)/B_c^2
 \le 1/\sigma-1/(2B_c)-\alpha/(2\sigma^2)
 \le 1/(2\alpha)-1/(2B_c).                                    \tag{7}
\]
There is no lower bound assumed for \(d\) on the approaching inner
edge. At the cylinder \(d_1\ge1-.028\) during the bootstrap, so
\(\|q_1\|_{L^2(ds)}\le[2\alpha(1-.028)]^{-1/2}\).

## 4. Why the projection controls the response

Here is the calculation behind [the projection coefficients](../../../plan/centre_cone/bondi_stage4_advanced_projection.md)
at weight exponent one. In \((s,x)\) coordinates put
\(a_b=\lambda(v,x)/\lambda(v,1),\ \ell=\log x\) and write
\(\dot f=(x/a_b)\partial_s f|_x=(x/b)\partial_u f|_x\).
In this section \(\partial_\ell\) holds the incoming label fixed.
Equation (1), (3) and the radial constraints imply
\[
 \begin{split}
 (\log a_b)_\ell=k,\quad k_\ell=(1+k)(2Z^2-k),\quad
 q_\ell=-(1+k)q+W,\quad P_\ell=(1-2k)P-A_bW,\\
 A_b=2(1+k)q(q+Z)-k,\qquad
 \dot q=P-W,\quad \dot k=2(1+k)(2qW-W^2),\quad \dot Y=2qP-W^2 .
 \end{split}                                                    \tag{8}
\]
For example \(\partial_\ell=x\partial_x|_u-\dot{}\) and
\(\partial_\ell Q=Q-\mathcal R\). Thus \(1\le a_b\le e^K\).
With
\[
 \varpi=P(s,X)/X,\quad \delta=q-\frac{q_1}{a_b x}
     =\frac{1}{a_b x}\int_1^x a_b W\,d\xi,\qquad
 G_b=-kq^2-(k-\log(1+k))/4 ,
\]
differentiate \(a_b qP\) and \(a_b\delta P\) using (8).
The respective derivatives are \(x\,\partial_s G_b+
a_b(WP-kW^2/2)\) and \(a_b(WP-2k\delta P-\delta A_b W)\).
Subtract before estimating and integrate in \(\ell\). This gives
\[
 q_1P_1=q_1\varpi-\int_0^{\log X}x\partial_s G_b\,d\ell
       +\int_0^{\log X}a_b(kW^2/2-2k\delta P-\delta A_bW)\,d\ell .
                                                               \tag{9}
\]
Since \(G_b\le0\) and \(X\) increases from one, the moving endpoint
when integrating the middle term in \(s\) is nonpositive. The terminal
integral is bounded above by \(KM^2+K^2/8\) using (6) and
\(k-\log(1+k)\le k^2/2\).

On \(0\le s\le S\) write
\[
 U=\|W_1\|_{L^2(ds)},\quad I=\|\sqrt X\,\varpi\|_{L^2(ds)},\quad
 \|f\|^2=\iint a_b x^{-1}|f|^2\,d\ell\,ds .
\]
On each incoming line integrate \(k_\ell/(1+k)=2Z^2-k\)
against \(x\), obtaining \(\int x Z^2 d\ell\le D_*=K/2+K^2/4\).
Then
\[
 |A_b|\le (L_*+N_*\sqrt x|Z|)/x,\qquad
 L_*=\max(K,2(1+K)M^2),\qquad N_*=2(1+K)M .
\]
On that line multiply \(\delta,W,P\) by \(\sqrt{a_b/x}\) to get
\(z,w,p\). The integral for \(\delta\) bounds \(|z|\) by the
convolution of \(|w|\) with \(e^{-3\ell/2}\) on the positive
half-line. Its \(L^2\) and sup bounds are \((2/3)\|w\|_2\) and
\(\|w\|_2/\sqrt3\). Hence the last term in (9), integrated in \(s\),
costs at most
\[
 R_1\|W\|^2+R_2\|W\|\|P\|,\qquad
 R_1=K/2+2L_*/3+N_*\sqrt{D_*/3},\quad R_2=4K/3 .
\]
For the \(Z\) part use
\(\int\sqrt x|Zzw|\,d\ell\le\sqrt{D_*}\|z\|_\infty\|w\|_2\).

Solve the \(P\) equation of (8) from the outer endpoint. In the
weighted variable \(p\) its terminal term is
\(e^{\ell/2}a_b(X)^2 a_b(x)^{-3/2}\varpi\). The absolute kernel
on \(w(\xi)\) for log radius \(\xi\ge\ell\) is at most
\(e^{3K/2}e^{-(\xi-\ell)/2}|A_b(\xi)|\).
For \(e^{-\xi}\) in place of \(|A_b|\) the squared Hilbert–Schmidt
norm without \(e^{3K/2}\) is at most
\(\int_0^\infty e^{-2\xi}(1-e^{-\xi})d\xi=1/6\).
Including \(\sqrt x|Z|\) in that kernel gives instead at most
\(D_*\max_{\xi\ge0}e^{-2\xi}(1-e^{-\xi})=4D_*/27\).
Thus
\[
 \|P\|\le C_I I+C_W\|W\|,\qquad C_I=e^{2K},\qquad
 C_W=e^{3K/2}(L_*/\sqrt6+N_*\sqrt{4D_*/27}) .
\]
For the other estimate integrate first on **outgoing** rays. At
fixed \(x\), \(a_b\,ds=b\,du\). Along these rays \(dx/ds=a_b\ge1>X'\).
Each intersection with the region is an interval starting at 1.
At fixed \(u\), \(xW_x=P-kW,\ x b_x=kb\), so after multiplying
by \(\sqrt{b/x}\) the incoming boundary value costs
\(e^{-\ell/2}\sqrt{b_1}|W_1|\), and the source kernel is bounded
by \(e^{-(\ell-\xi)/2}\) for \(\xi\le\ell\). Integration gives
\(\|W\|\le U+2\|P\|\). Since \(2C_W<1\), put
\[
 w_*=(U+2C_I I)/(1-2C_W),\qquad p_*=C_I I+C_W w_* .
\]
The two norms are bounded by \(w_*,p_*\). If
\(rU^2+cUI+q_* I^2=2R_1 w_*^2+2R_2 w_*p_*\), integration of
\(\dot Y_1=2q_1P_1-W_1^2\), (9) and \(r<1\) give
\[
 Y_1(S)\le
 Y_1(0)+2(KM^2+K^2/8)
 +\left(q_*+\frac{c^2}{4(1-r)}\right) I^2
 +2\int_0^S q_1\varpi\,ds .                                   \tag{10}
\]
The cost in (10) uses the actual outward enclosures of \(r,c,q_*\)
from the checker, including in the square completion. Substitution
of the older, looser coefficient table need not give the same bound.

## 5. The incident term and first contact

For \(v\le V\), (6) and the near comparison give
\[
 |\varpi|\le\frac{(1+K)A}{1+s}+\frac{B+KN}{X^3}.
\]
For \(v>V\) change just the first term to
\((1+K)2.62(1+s)^{-a}\), using \(X^{a-1}\le1\).
Taking the near first term and the inverse cube on the whole
half-line costs at most
\((1+K)A\sqrt{1.5^{.6}/.4}+(B+KN)/\sqrt3\) in \(I\).
For the far term use \(1+s>V/4\) and \(X\le[1.5(1+s)]^{.6}\).
The checked sum is below .0112. With its unrounded value the first
three terms of (10) total less than .00172.

Split the remaining integral by \(L=e^{22T}<V\).
For \(1\le v\le L\) take \(\omega=G(iT-\log(Cv)+8)/v\).
Since \(ds\le dv\), the integral of \(|\omega|\) through any such
endpoint costs at most \(22T(2/\pi)(.00253)\) over the 22 periods
of the absolute harmonic. By (4) with \(x=X\), using the four
kernel integrals in §2 **before** relaxing \(y/x\) to \(y\), and
including \(kq/X\),
\[
 |\varpi-\omega|\le
 \frac{H(2B+3N)/3+KN}{X^3}
 +\frac{5HA+.607D_2(2B+3N)+KA}{X(1+s)}
 +\frac{7.5D_2A+.000040}{1+s}.
\]
The three weights integrate to at most \(5/6,5/3,22T\),
respectively. Thus \(\int_{v\le L}|\varpi|ds<.0713\).
On \(L<v\le V\) the cylinder clock satisfies \(1+s>L/1.05\)
and \(1+1.5s\ge L\), so the unweighted norm costs at most
\[
 (1+K)A\sqrt{1.05/L}+(B+KN)L^{-1.3}/\sqrt{3.9}.
\]
On \(v>V\) the squared norm of
\(c_*(1+s)^{-a}\) with weight \(X^j\), \(j=0,1\), is bounded by
\[
 c_*^2\frac{1.5^{.6j}}{2a-1-.6j}(V/4)^{-(2a-1-.6j)}.
\]
Use \(c_*=(1+K)2.62\) for \(j=1\), since the inverse cube was
already integrated globally. Add \(B+KN\) for \(j=0\), as
\(X^{-3}\le(1+s)^{-a}\). The sum of the two late unweighted bounds
times \(2/\sqrt{2\alpha(1-.028)}\) is below .00102. By (7) this
bounds the absolute late pairing including its factor two.

Equation (10) holds at **every** earlier endpoint. Until \(v=L\)
let \(B_*(s)=.00172+2\int_0^s\sqrt{Y_1}\,|\varpi|\,ds'\).
Then \(Y_1\le B_*\) since \(q_1^2\le Y_1\), and
\((\sqrt{B_*})'\le|\varpi|\). Thus the early pairing together
with the initial cost is at most \((\sqrt{.00172}+.0713)^2\),
also when the chosen interval ends before \(L\). For later endpoints
add only the late pairing. This gives
\[
 Y_1(S)\le(\sqrt{.00172}+.0713)^2+.00102<.0138<.014 .
\]
First contact is impossible. The cylinder and the exterior estimates
therefore hold on every escaping cut after launch.

## 6. The fixed-member limit by time averaging

Fix \(p>0\) within the established range. Constants below may depend
on this member. The clock \(t\) is unbounded. Otherwise write \(t_*\)
for its finite supremum and take a fixed label
\(v>\max(V,4(1+t_*),4(2M_0+t_*))\). It cannot meet the cylinder
before \(u_H\), by \(v\le4(1+t)\) there. It remains in the exterior
where \(x(u,v)\ge v/4-t_*>2M_0\) for all escaping \(u\).
Continuity at this **finite** label contradicts (2). This also implies
\(\int g_\infty du=\infty\) since \(g_\infty\ge b_1\). The radial
limit of \(g\) is finite at each escaping time by the bound on
\(\int_1^\infty q^2 dx\) below. The mass argument needs only
unbounded \(t\).

To control infinity in space, (5) and the near estimate give a
uniform \(d\ge\delta>0\) and bounded \(q\) outside the cylinder on
the entire escaping interval. Thus
\(\int_1^\infty q^2 dx\le M_0/\delta\).
An incoming ray at a point \(x\ge1\) there has launch label \(v\ge1\).
Tracing it farther back to the **original** initial cone keeps it
outside the selected generator by strict ordering of the labels.
The prehistory estimates from §1 therefore extend the lower \(d\)
and upper \(|q|\) bounds over that part of the ray as well, after
enlarging constants. Radius increases to the past on the entire ray.
Use the finite original mass \(M_{\rm init}\) in the same units,
so \(k=2m/(x d)\le2M_{\rm init}/(\delta x)\) throughout.
In the single scalar shift of the prescribed data, \(h_{\rm init}\)
vanishes beyond a finite radius. For the original foot radius
\(\sigma\ge x\), \(Dh=bkq/x\) gives
\[
 |h(t,x)|\le |h_{\rm init}(\sigma)|
       +\int_x^\sigma |kq|\frac{d\xi}{\xi}
       \le C_p/x .
\]
In particular \(\psi(t,1)=h(t,1)-q(t,1)\) is bounded. Integrating
\((x\psi)_x=h\) on each outgoing cone gives
\[
             |q(t,x)|\le C_p(1+\log x)/x,\qquad x\ge1 .          \tag{11}
\]
Its square is integrable independently of \(t\).

For every fixed \(x\ge1\), (7) and \(b(u,x)\ge b(u,1)\) yield
\[
 \int_0^\infty d(t,x)q(t,x)^2\,dt\le x^2/(2\alpha).
\]
Thus the time average of \(d q^2\) tends to zero at every such
radius. By Tonelli and dominated convergence with (11),
\[
 \lim_{S\to\infty}\frac1S\int_0^S\big(M_B(t)-m(t,1)\big)\,dt
 =\lim_{S\to\infty}\int_1^\infty
       \frac1S\int_0^S d(t,x)q(t,x)^2\,dt\,dx=0 .
\]
The cylinder mass itself has a limit since
\(d m(t,1)/dt=d_1(q_1^2-Z_1^2)\) is absolutely integrable by (7)
for both fields at 1. The Bondi mass has a limit by monotonicity.
Their averages converge to their respective limits, so
\[
                 \alpha/2\le M_f=\lim_{t\to\infty}m(t,1)\le .014
\]
by \(m(t,1)=(1-d_1)/2\le Y_1\).
Restoring units gives \(.000215R_n\le M_f\le .014\,C e^{10T}R_n\).
All member-dependent majorants have disappeared. This reasoning does
not require pointwise late-time decay, a uniform convergence rate in
\(p\), or identification with a separate horizon mass limit.
