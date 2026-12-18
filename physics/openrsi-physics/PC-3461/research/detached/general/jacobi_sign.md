# Positive response at every tilted affine bifurcation

Work in the ordered negative cosmological constant problem at
\(\Lambda=-1,\ c=1,\ K>0\). Write \(W=G_{xxx}/G\) and denote by
\(W_L,W_R\) its two values in the **unit inward** coordinates.
For the [integral response](README.md) take the variation
\((\delta\log G_R,\delta\log P_R,\delta\log K)=(1,-2,0)\) from
the right, at unit right slope, allowing a singular left return.
Write \(\dot I_L,\dot I_J\) for the resulting derivatives of the
integrals of \(P/G,\ K/(GP^2)\) on the moving volume interval.

**Theorem.** At every order, near **each admissible affine resonance**
on the additional sheet, every non-affine match satisfies
\[
             W_R\dot I_L<0,\qquad 0<\dot I_J/\dot I_L<1 .
\]
The same conclusion holds from the left. In fact the two limits of
\(-(\dot I_L-\dot I_J)/W_R\) and \(-\dot I_J/W_R\) at the
resonance exist, are strictly positive, and are given by integrals
of a positive weight times the squared affine mode in (4) below.
Equation (7) gives positive weights for the non-affine profiles
themselves in these neighborhoods.
The sheet is locally an analytic graph over \(g,D/p\), where
\(g=G_L,\ p=P_L,\ D=K/(2gp)\). At fixed \(g\), the derivatives of
\(p,D\) along this graph with respect to \(D/p\) are strictly negative
and strictly positive respectively.

This extends the [homogeneous result](seed.md) through the entire
open tilt interval. It does not control the size of the neighborhoods
uniformly or assert uniqueness among distant solutions on the same
ray. The unadjusted variation in (1) has no pointwise sign supplied
by this argument.

## 1. An exact formula before taking limits

Use the left-to-right volume coordinate on \([-1,1]\), with inward
slopes \(k_L,k_R\). Then \(W_L=k_L^3 W(-1),\ W_R=-k_R^3 W(1)\).
Let \(X_p=p\partial_p,\ X_D=D\partial_D\) in the three independent
left jets \(g,p,D\). Put \(M_p=\dot I_L-\dot I_J,\ M_D=\dot I_J\).
For \(j=p,D\), take the shot in direction \(X_j\) from the **left**.
In proper distance \(ds=dx/\sqrt Q\) set
\[
 Z=Q^{7/4}W,\qquad V=\tfrac{35}2G-\tfrac52-\tfrac{35}{16}Q_x^2/Q .
\]
On any regular non-affine profile,
\[
 \boxed{\displaystyle
   -\frac{M_j}{W_R}
       =\frac{1}{k_R^7 W(1)^2}\int Z^2\,\delta_j V\,ds .}       \tag{1}
\]
Here \(\delta_j\) holds \(s\) fixed, measured from the initial end.
The answer is unchanged by using a varying translation of \(s\).

Indeed \(Z_{ss}+VZ=0\) by the [mode equation](../../../UNIFORM_SHOT.md).
The integral is \([Z_s\delta_j Z-Z\delta_j Z_s]\). At the right
axis let \(\rho\) be remaining proper distance and \(z=1-x\).
The regular reference has \(z\sim k_R\rho^2/4\). For the variation
at fixed remaining volume distance the logarithm in \(\delta G\)
is \(G(1)\,\delta_j\tau_R\log z/\sqrt3\), by the
[cap expansions](../../../ADS_SPHERE.md#2-singular-cap-coordinates).
Thus the inverse-cube term in \(\delta W\) is
\(-2\delta_j\tau_R/(\sqrt3 z^3)\). The change to fixed \(s\) adds
only the transport of a regular reference. In detail the variation
of remaining proper length at fixed \(z\) is \(O(\sqrt z)\) there
by integrating the variation of \(Q^{-1/2}\) with
\(\delta Q=O(z)\). The variation of the whole proper length
is finite by the same cap estimates. Thus at fixed \(s\) the
change of remaining \(z\) is \(O(\rho)\).
Consequently, with differentiated expansions as in
[the three-weight calculation](support.md#three-weights-for-a-single-potential-variation),
\[
 Z=(k_R\rho/2)^{7/2}(W(1)+O(\rho^2)),\qquad
 \delta_j Z=(k_R\rho/2)^{7/2}
     \frac{-2\delta_j\tau_R}{\sqrt3 (k_R\rho^2/4)^3}
       +o(\rho^{-5/2}).
\]
The final bracket is \(2\sqrt3\, k_R^4 W(1)\,\delta_j\tau_R\),
and the initial one vanishes. The
[opposite-end identity](variation.md#all-three-derivatives-from-one-opposite-end-field)
at unit right slope gives \(M_j=2\sqrt3\,\delta_j\tau_R\).
The angle is invariant under changes of volume scale. This proves
(1). Translation of proper time adds a multiple of \(V_s\), with
zero integral against \(Z^2\) by the same bracket applied to \(Z_s\).

## 2. Replace the radial derivative at the seed by an affine one

At the affine resonance use the notation
\[
 G=m+ax,\quad Q=(1-x^2)(b-ax),\quad b=1-3m,\quad t=a/b,\quad
 u=m-a,\quad v=m+a,\quad L=b+a,\quad R=b-a .
\]
Thus \(L=1-2u-v=k_L/2,\ R=1-u-2v=k_R/2\) are positive.
The letters \(L,R\) in the formulas below are half-slopes.
Write
\[
 \begin{aligned}
 K&=4(u+v)uv(1-u-v)(1-u)(1-v),\\
 \Delta&=3(uv+(u+v)(1-u-v))-2uv(1-u-v),\\
 h_p&=(u+v)(1-v)=p,\qquad h_D=v(1-u-v),\qquad D=2(1-u)h_D,\\
 s_p&=1,\qquad s_D=-1,\qquad
 \eta_j=X_j W_L=s_j\tfrac{20}3(1-u)h_j .
 \end{aligned}
\]
Here \(3W_L/10=2(1-g)(p-g)-D\) in left jets. The formulas
for \(p,D\) follow from \(G(-1)=u,\ k_L G_x(-1)=2La\)
and \(W_L=0\). In particular \(g,W_L,\log K\) are independent
local coordinates, since \(g,W_L\) parametrize two independent
directions and at fixed \(g,W_L=0\),
\(K_v=4u(1-u)R(u+2v(1-u-v))>0\).

Use the [fixed-ratio transverse vector](../../../AFFINE_SIGN.md#1-the-fourth-primitive-with-fixed-boundary-data)
on the additional sheet, normalized by \(\delta W(-1)=1\).
It changes \(\log k_L,\log k_R\) by the common amount \(\sigma\).
Subtract this vector times \(\eta_j/k_L^3\) from \(X_j\).
The remainder is tangent to the affine surface, since its
\(W_L\) derivative vanishes. Denote this affine variation by
\(\widehat\delta_j\).

For clarity, its action can be computed in two steps.

* Solve for auxiliary affine changes \(du,dv\) by imposing
  \[
     du=\frac{3u\eta_j}{20\Delta},\qquad d\log K=1.
  \]
* From these changes subtract a common infinitesimal scaling of
  \(b,a\) by \(r_j=\sigma\eta_j/k_L^3\).

Indeed the fixed-ratio vector has
\(\delta Q=\sigma Q+\phi\), where the fourth primitive in
[AFFINE_SIGN, (2)](../../../AFFINE_SIGN.md) gives
\(\phi''(-1)/6=-3u k_L^3/(20\Delta)\). Its contribution to
\(\delta g\) besides the common scaling is exactly this quantity.
Its contribution to \(\delta\log K\) comes entirely from common
scaling, by the first derivative of the sharp angular bound, or
[AFFINE_SIGN, (3)](../../../AFFINE_SIGN.md). This proves the two steps.

Set \(d_*= \sqrt{LR}\). We will show that both affine variations obey
\[
        \widehat\delta_j\log b<0,\qquad
        \widehat\delta_j\log d_*<0 .                            \tag{2}
\]
The benefit is a **pointwise** spectral comparison in proper distance
centered at the minimum of the affine Liouville potential. In that
coordinate the potential and the signed auxiliary variable \(z\) are
\[
 V=\frac{10}3-\frac{35}4\left(\frac{2b}3+z^2\right),\qquad
 z'=-\sqrt{z^4+2bz^2+d_*^2},\qquad z(0)=0                     \tag{3}
\]
by [the affine transformation](../../../AFFINE_SIGN.md#2-a-cubic-integral-in-the-symmetric-coordinate).
By differentiating the separated integral for \(|s|\) from zero
to \(|z|\), both inequalities in (2) imply
\(\widehat\delta_j(z^2)<0\) off center. Thus
\(\widehat\delta_j V>0\) on the entire open interval.

Let \(w\) be the affine regular mode with \(w(-1)=1\), and
\(Y=Q^{7/4}w\). The claimed positive representation is
\[
 \boxed{\displaystyle
 \lim_{\rm seed}-\frac{M_j}{W_R}
    = k_L^{-7}\int Y^2\,\widehat\delta_j V\,ds .}               \tag{4}
\]
To verify the multiplier, factor the analytic angle as
\(\tau_R=W_L H\). The affine surface returns regularly in a
neighborhood of this seed, so the factorization is analytic there.
On the additional sheet \(H=0\). Hence \(X_jH=\widehat\delta_j H\)
at the seed by our tangent subtraction. At a nearby affine profile
the left-normalized mode has inverse-cube coefficient at right
\(-2k_L^3 H/\sqrt3\) in remaining volume distance. This follows by
varying \(W_L\) at the affine profile, where \(\delta W\) solves
the mode equation on the unperturbed background and has initial
value \(\delta W_L/k_L^3\), then using the singular term in §1.
These expansions differentiate along the affine family by the
analytic cap construction. Equivalently the two local Frobenius
solutions for the linear mode are given by the regular germ and
reduction of order. At the seed the singular coefficient vanishes,
so the bracket calculation of §1 for this affine mode yields
\[
 \int Y^2\,\widehat\delta_j V\,ds
    =2\sqrt3\, k_R^4 w(1) k_L^3\,\widehat\delta_j H .
\]
On the additional sheet \(X_j\tau_R=W_L X_jH\). The limit
\(W_R/W_L\to-k_R^3w(1)/k_L^3\) follows by the
[normalized mode continuation](../../../BIFURCATION.md).
Finally \(k_R^7w(1)^2=k_L^7\), since the potential (3) is even,
the regular mode has definite parity and its leading coefficients
at the axes are \((k_i/2)^{7/2}w(i)\) in inward proper distance.
This proves (4) without exchanging an integral and a singular limit.

## 3. A uniform bound on the cubic correction

We prove a bound that works even when the two slopes have very
different sizes. In this section \(s\) starts at the left axis and
the center is at \(S\). Work on \(0<s<S\), where \(z>0\).
Let \(\epsilon=(-1)^{n+1}\), \(d=\epsilon d_*\) and
\(H_z=\sqrt{z^4+2bz^2+d^2}\), so \(z'=-H_z\). By
[AFFINE_SIGN, (6)–(7)](../../../AFFINE_SIGN.md#3-removing-the-singular-terms-from-the-weight)
and its lobe comparison,
\[
 \sigma=\frac{2}{75\sqrt2\Delta}
       \left(\frac{u}{\sqrt{k_L}}+\epsilon\frac{v}{\sqrt{k_R}}\right)
       \frac{\int_0^S \mathcal W Y^3\,ds}{\int_0^S Y^2\,ds},
 \quad
 \mathcal W=-C_1 f'+C_2 z f,\quad
 f'/f=-(H_z-d)/(2z),\quad f\sim s^{-1/2}.
\]
The ratio of integrals is positive, including when the prefactor
vanishes. The cited estimates give \(0<b<2/5,\ 0<C_1,\ |C_2|<C_1/2\),
with \(C_2\) of the sign of \(d\). Also \(C_1\le65\) by its explicit
polynomial formula. We claim
\[
 \frac{\sup_{(0,S)}|\mathcal W Y|}{k_L^{7/2}}
       <\begin{cases}40& n\text{ even},\\65& n\text{ odd}.\end{cases}   \tag{5}
\]

**Gaussian comparison.** Set \(Y_0=Y/k_L^{7/2}\).
Since \(H_z\ge z\sqrt{z^2+2b}\), integration from the left gives
\(z\le\sqrt{2b}/\sinh(\sqrt{2b}s)\le1/s\).
The function \(x^2/3+x^2/\sinh^2 x\) increases on \(x>0\),
since \(x\cosh x-\sinh x\le\sinh^3 x/3\) by differentiating.
Thus
\[
 \frac{2b}3+z^2\le\frac4{15}+\frac{1}{s^2 T(s^2)^2},\qquad
 T(X)=1+\frac{4X/5}{6}+\frac{(4X/5)^2}{120},
\]
using \(b\le2/5\) and the series of \(\sinh\).
Put \(\alpha=4/25,\ F=(s/2)^{7/2}\exp(-\alpha s^2)\).
From (3), \(F''+VF>0\) up to \(s_*^2=175/16\) on this half.
Indeed a lower bound for \((F''+VF)T(s^2)^2/F\) is
\[
 (1-16\alpha+4\alpha^2 X)T(X)^2+\tfrac{35}4(T(X)^2-1)/X,
 \qquad X=s^2,
\]
a strictly positive polynomial by the Bernstein test on
\([0,175/16]\), checked in [jacobi_sign.py](jacobi_sign.py).

The derivative of \(Y_0'F-Y_0F'\) is negative while \(Y_0>0\)
and \(s\le s_*\). The ratio \(Y_0/F\) starts at 1. Hence the first
maximum of \(Y_0\) occurs no later than \(s_*\) and is bounded
by the value of \(F\) there. If \(S<s_*\), existence of a first
maximum by the center follows from the mode parity. At the first
maximum \(V>0\), since \(Y_0\) is strictly convex while \(V<0\)
on the initial positive segment. From then on \(V\) increases
to the center, so
\((Y_0^2+(Y_0')^2/V)'=-V'(Y_0')^2/V^2\le0\).
As \(F\) increases up to \(s_*\), we have on the entire half
\[
 |Y_0|\le \min\left((s/2)^{7/2},\,
                       (175/(64e))^{7/4}\right)
             \le \min\left((s/2)^{7/2},26/25\right).             \tag{6}
\]

**Bounding the weight.** Write \(\delta=d_*\) and
\(M=bz^2+\delta^2+\delta H_z\).
Solving the first-order equation for \(f\), or just differentiating
and checking the normalization, gives
\[
 f=\begin{cases}
      z((b+\delta)/M)^{1/4} & n\text{ even},\\
      (M/(b+\delta))^{1/4} & n\text{ odd}.
    \end{cases}
\]
In even order \(-f'\) increases in \(\delta\) at fixed \(z,b\),
because
\[
 4\partial_\delta\log(-f')=
      (2-z^4/M)/H_z+1/(b+\delta)>0
\]
by \(M\ge(b+\delta)z^2\) and \(H_z\ge z^2\). Use
\(\delta=b\) in this bound and \(C_2<0\). For odd order use
\(M\le(b+\delta)(z^2+\delta)\) and
\(H_z-\delta\le z\sqrt{z^2+2b}\). Consequently
\[
 0<\mathcal W/65\le
 \begin{cases}
  (z^2+2b)/(2(z^2+b)^{1/4}) & n\text{ even},\\
  (z^2+2b)^{1/2}(z^2+b)^{1/4} & n\text{ odd}.
 \end{cases}
\]
Each upper bound increases in \(z,b\), so replace these by
\(1/s,2/5\). For \(s\ge2\), use the value at 2 and
\(|Y_0|\le26/25\). For \(s\le2\) multiply by \((s/2)^{7/2}\)
instead. Each resulting function increases to 2 since the
logarithmic derivative of the weight in \(1/s\) is at most 2.
The rational comparisons in [jacobi_sign.py](jacobi_sign.py)
give (5).

## 4. Strict decrease of the two effective affine parameters

For the auxiliary changes of §2 put
\(A_j=(\Delta R/h_j)du,\ B_j=(\Delta R/h_j)dv\).
Direct differentiation gives
\[
 \begin{array}{c|cc}
  j&A_j&B_j\\ \hline
  p&u(1-u)R&v(1-u^2-v)\\
  D&-u(1-u)R&(1-u)(3u+2v)(1-v).
 \end{array}
\]
Both \(2A_j+B_j,\ A_j+2B_j\) are positive. In the only case
with \(A_j<0\),
\(2A_j+B_j=(1-u)(2u^2+uv+u+2v(1-v))>0\).
The desired logarithmic derivatives are
\[
 \begin{aligned}
 -\widehat\delta_j\log b
   &=\frac{h_j}{\Delta R}\frac{3(A_j+B_j)}{2b}+r_j,\\
 -\widehat\delta_j\log d_*
   &=\frac{h_j}{\Delta R}
        \left(\frac{2A_j+B_j}{2L}+\frac{A_j+2B_j}{2R}\right)+r_j.
 \end{aligned}
\]
Thus only negative \(r_j\) need control. By the sign of \(\sigma\)
in §3, \(r_p<0\) is possible only in even order with \(u<v\).
For \(j=D\) allow both parities and either orientation.

In those cases (5) and \(\sqrt{L/R}\le b/R\) give
\[
   |r_j|\le\frac{h_j}{\Delta R}E_j,\qquad
   E_p=\tfrac{21}4(1-u)(vb-uR),\qquad
   E_D=\tfrac{17}2(1-u)(vb+uR).
\]
Indeed multiply the formula for \(\sigma\) by
\(|\eta_j|/k_L^3\). The coefficient of
\(h_j(1-u)|u+\epsilon v\sqrt{L/R}|/\Delta\) is bounded by
\(8/(45\sqrt2)\) times the corresponding bound in (5).
In the adverse \(p\) case the absolute value is
\(v\sqrt{L/R}-u\).

It remains to check two explicit polynomial inequalities
\[
 \begin{aligned}
 3(A_j+B_j)-2bE_j&>0,\\
 R(2A_j+B_j)+L(A_j+2B_j)-2LRE_j&>0 .
 \end{aligned}
\]
Use \(u,v>0,\ L,R>0,\ u+v>2/5\), the last by \(b<2/5\).
For \(u<v\) the region is the open quadrilateral with vertices
\((1/5,1/5),(1/3,1/3),(0,1/2),(0,2/5)\).
Parametrize it by
\[
 a=\tfrac15+\tfrac2{15}r,\qquad c=\tfrac25+\tfrac1{10}r,\qquad
 (u,v)=((1-y)a,(1-y)a+yc),\quad 0<r,y<1 .
\]
The segments for each \(r\) connect the diagonal to the vertical
side and sweep the quadrilateral without crossings. For \(j=D\)
also swap \(u,v\) and include the common diagonal. Each resulting
polynomial has nonnegative tensor Bernstein coefficients and at
least one strictly positive coefficient. Since all Bernstein
basis functions are positive in the open square, this proves (2).
The [verifier](jacobi_sign.py) computes these coefficients with
exact rational arithmetic, with no numerical integration.

Thus (4) is strictly positive for both derivatives. Analyticity
of the divided angle, the nonzero limits of \(W_R/W_L\), and
reflection give the assertions of the theorem. In particular
\(X_pH,X_DH\) have the same nonzero sign at the seed. This gives
the local graph and the two opposite strict derivative signs by
the implicit function theorem.

## 5. Positive integrands on the non-affine neighborhoods

The adjustment in §2 also gives pointwise positive weights before
taking a limit. Use the analytic coordinates \((\mathfrak r,W_L)\)
on the additional sheet, with \(\mathfrak r=\log(k_R/k_L)\).
They are valid near the seed by the
[local charts](../../../AFFINE_SIGN.md), since \(W_L=k_L^3 W(-1)\)
and \(k_L>0\). Let \(E\) be the derivative on this sheet at fixed
\(\mathfrak r\) with \(E W_L=1\). Extend the adjustment at all
nearby matched points by
\[
             \widehat\delta_j=X_j-(X_j W_L)E .
\]
Use the potential in proper time centered at half the **total**
proper length, including for the nearby shots which need not return
regularly. Because \(E\tau_R=0\), the angle derivative is unchanged.
The argument for (1) now gives
\[
 \boxed{\displaystyle
       -\frac{M_j}{W_R}=
       \frac{1}{k_R^7 W(1)^2}\int Z^2\,\widehat\delta_j V\,ds,
       \qquad \widehat\delta_j V>0\quad(-S<s<S),}              \tag{7}
\]
where \(2S\) denotes the total proper length. Here the inequality
holds after shrinking the neighborhood as follows.

At the seed the centered coordinate agrees with (3). In particular
the adjusted derivative of \(V\) is strictly positive, and
the derivative of \(S\) is also strictly positive. Indeed
\[
 S=\int_0^\infty (z^4+2bz^2+d_*^2)^{-1/2}\,dz
\]
on the affine family, and (2) makes the derivative of the integrand
strictly positive and integrable. On the nearby shots \(S\) is
continuously differentiable by the cap estimates. Thus the adjusted
derivative of \(S\) stays bounded below by a positive constant.

To check uniformity up to either cap let \(\rho=S-|s|\) be the
remaining proper distance and \(z\) the inward volume distance.
In a small common neighborhood the
[cap estimates](../../../ADS_SPHERE.md#2-singular-cap-coordinates)
give \(Q=kz(1+O(z^\eta)),\ |Q_x|=k+O(z^\eta),\
G=O(z^{-1+\eta})\) for some \(\eta>0\), with parameter derivatives
on the remainders and one Euler derivative \(z\partial_z\).
Here \(k\) is the corresponding inward slope. Integrating for
\(\rho=2\sqrt{z/k}(1+O(z^\eta))\) and inverting gives
\[
 V=-\frac{35}{4\rho^2}+O(\rho^{-2+2\eta})
\]
with the analogous derivative bounds, decreasing \(\eta\) if
necessary. Differentiating at fixed centered \(s\) therefore gives
\[
 \widehat\delta_j V=
       \frac{35\,\widehat\delta_j S}{2\rho^3}
           +O(\rho^{-3+2\eta}).
\]
The leading term is uniformly positive near each cap. On the
remaining compact interval strict positivity follows by continuity
from the affine comparison. This completes the proof of (7).

Run the algebra and inequality checks from the project root with
SymPy and assertions enabled.

~~~sh
python3 -B research/detached/general/jacobi_sign.py
~~~

The differential equations, comparison arguments and global
identification of the integral are written proofs outside Lean.
