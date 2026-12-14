# An effective overlap threshold for connected angular caps

Work in the ordered negative-Λ normalization on \([-1,1]\), with
the affine resonances of the specified order included. Put
\[
 l=n+3,\qquad \lambda=l(l+1),\qquad b=10/(3\lambda-8),\qquad
 m=(1-b)/3,\qquad K_n=8m^3(1-m)^2(1-2m).
\]

**Theorem.** At every \(n\ge197\) the entire completed order surface
over
\[
             \boxed{\ K\ge K_n\exp(-10^{-5}b^2)\ }
\]
is a closed disk. Its only critical point of \(K\) is the known
nondegenerate maximum at \(M_n\). Every nonempty fiber strictly below
the maximum is a circle. Below \(K_n\) deletion of the two resonances
leaves one open arc of each sign, both attached to Kerr. The
[known cap cases](PHASE_COUNTS.md#counts-at-a-fixed-angular-constant)
at and above \(K_n\) are unchanged.

The logarithmic width **below the resonance** is ten million times
the [previous width](PHASE_BELOW.md). Thus whenever \(n\ge197\) and
\(K\ge K_n\), the angular table applies simultaneously at this \(K\)
to all orders
\[
       n,\ldots,n+\left\lfloor\frac{n+3}{1\,600\,000}\right\rfloor .
\]
Indeed [the resonance-spacing estimate](PHASE_BELOW.md#3-simultaneous-coverage-at-one-angular-level)
gives \(\log(K_{n+i}/K_n)\le16(i/l)b_{n+i}^2\) for
\(0\le i/l\le10^{-5}\). The same proof works since
\(15.1(1+3\cdot10^{-5})^2<16\). The first guaranteed extra
order in this bound is at \(l=1\,600\,000\), previously
\(16\,000\,000\,000\,000\).

This is a numerical threshold for **overlap of the upper caps**.
It leaves the order cutoff for [all-angle connectivity](FULL_PROJECTION.md)
unknown. In particular the onset \(197\) for these caps does not
give an all-angle onset. The [subsequent slope proof](OVERLAP_SLOPE.md)
extends the prescribed-ratio counts to this same interval.
The [exact neighboring threshold](FINITE_PROGRESS.md#exact-overlap-of-neighboring-intervals)
improves the first adjacent overlap to order 1,499,998. The proof uses analytic estimates and
rational checks outside Lean.

## 1. Sharper confinement with a shifted mean

Set \(k=\log(K/K_n)\), \(r=10^{-5}, z=r/3\), and
\(\varepsilon=b^2r\). We now assume \(k\ge-\varepsilon\)
and an order-\(n\) mode. Use the notation of
[shifted confinement](ODD_BELOW.md) and
[the two spectral comparisons](ODD_RIGIDITY.md#3-the-two-spectral-inequalities).
In volume coordinates put
\[
 f=\log(G/m),\quad e=e^f-1,\quad
 T=\langle e\rangle_x,\quad \sigma^2=T/b+z,\quad
 u=\log(G^2P/(m^3\alpha)),\quad v=u-3f,\quad j=3f-2u+k ,
\]
where \(\alpha=2(1-m),\ \beta=2(1-2m)\). In this and the next
section use \(R(y)=e^y-1-y\) and write the two flux remainders as
\[
 N=2mR(f)+\alpha R(v),\qquad
 D=6mR(f)+\alpha R(v)+\beta R(j)+\beta k.
\]
Averages are normalized to total mass one.

We claim
\[
 \boxed{\quad .59z<\sigma^2<1.14z,\qquad \sigma<.002 .\quad}       \tag{1}
\]
Here are the changes to the initial estimates. As in
[the shifted mean](ODD_BELOW.md#2-the-shifted-mean),
\(2.49<c_b=(4b+5)/((b+2)(2b+1))\le2.5\), and
\(a_0=1-bc_b\). The integrated identities give
\[
 \mathcal E=\langle3R(f)+2R(v)+R(j)\rangle_x=3bc_bT-k,\qquad
 \langle(1+e)^{-1}\rangle_x\le e^{\varepsilon/3}(1-a_0 T).
\]
Thus \(T/b\ge-r/(3c_b)\), giving the lower bound in (1),
\(|T|\le b\sigma^2,\ |k|\le7.5 b^2\sigma^2\), and
\(\mathcal E\le7.5 b^2\sigma^2\). The reciprocal mean is below
\(1.001\), and
\[
 \langle e^2/(1+e)\rangle_x\le bc_bT+.34\varepsilon
                                   \le2.5 b^2\sigma^2 .
\]
The first inequality uses
\((e^{\varepsilon/3}-1)(1-a_0T)\le.34\varepsilon\).

The same upper length and volume bounds still apply since
\(K_n(1-\varepsilon)>.043895589\). In particular the squared-mean
test with \(S_0\) in the cited proof gives
\[
 \langle S_0\rangle_x
 =3bc_bT+(e^{-k}-1)(1-4mT/\beta)
 \le3bc_bT+1.01\varepsilon\le7.5 b^2\sigma^2 .
\]
For \(D\) the bound is
\[
 \langle|D|\rangle_x\le(6-4m/\alpha)bT+2\beta\varepsilon
                                 \le6 b^2\sigma^2 ,
\]
using \(6\beta<5\le6-4m/\alpha<6\). Thus precisely the mean and
energy bounds of [the initial calculation](ODD_RIGIDITY.md#2-initial-estimates)
apply with \(|D|\) in the mean. In particular
\[
 \|e\|_{2,x}^2\le2.625 b^2\sigma^2,\quad
 \|f\|_{2,x}\le1.59b\sigma,\quad \|u\|_{1,x}\le8b\sigma,\qquad
 \langle N\rangle_x,\ \langle Q(1+e)f_x^2\rangle_x\le5.04 b^2\sigma^2 .
\]

Write \(H=(\pi/\int Q^{-1/2})^2,\ h=H/b=1-\delta\).
Exactly as in [the smoothed comparison](ODD_BELOW.md#3-recovering-the-spectral-comparison),
with \(T/b=\sigma^2-z\), one gets
\[
 h>.982,\qquad
 \delta\ge(1-b)(.76\sigma^2-z-1.73 b\sqrt{\log(1+4/b)}\sigma).
\]
It follows that \(\sigma<.155,\ h<1.0001\).
All the bounds on \(Q/(b(1-x^2))\), the phase density \(t\), and
the \(u\) flux follow by the same argument, giving
\[
 |\delta|,\ \|Q/(b(1-x^2))-1\|_\infty\le1.08\sigma,\quad
 \|t-1\|_\infty\le2.2\sigma,\quad .83<t<1.2,\quad
 \|Q u_x\|_\infty\le17b^2\sigma .
\]

Suppose now that \(\sigma^2\ge1.14z\). Then \(T\ge0\), so the
squared norm of the phase potential input \(a\) in the cited proof
has the same upper bound on the cross term, since \(h<1.0001\).
We get \(\|a\|_2\le2.17\sigma,\ \|F\|_2\le1.74\sigma\) for
\(F=f/b\) in the phase coordinate \(X\), and the same bounds
on \(g=t_\theta/t\) as there. Let \(Z=\langle F\eta\rangle\)
with \(\eta=\sqrt{2l+1}P_l(X)\).
Use the **lower** spectral estimate (5) there first, retaining
the shift as in ODD_BELOW §3. It uses only the above initial
bounds, giving
\[
 \delta\ge(1-b)(d_l\sigma^2-z+h_l Z)>0,
 \quad d_l>.98,\qquad |h_l|\le3/(l^2\sqrt{2l+1}).
\]
Indeed \((.98-1/1.14)\sqrt{1.14z}>1.74\cdot3/(200^2\cdot20)\).

Now the upper comparison needs no separate small-negative-shift
argument. All lower trial gaps \(E-E_j,\ j<n\), are at least
the reference gaps since \(E=E_n/h\ge E_n\). Thus (4) and (6)
of the cited spectral proof hold, using \(\langle|D|\rangle_x\)
when testing the second flux and \(T\le b\sigma^2\) in the first
mean. With [the exact cancellation](ODD_RIGIDITY.md#4-exact-cancellation-by-the-bifurcating-family)
and the same numerical coefficients as in ODD_BELOW we get
\[
 .90\sigma^2<C_l Z+(1+35/(6l^2))z,\qquad |C_l|\le4.55l^{-5/2}.
\]
At odd \(l\) the omitted linear terms vanish by parity.
The inequality contradicts \(\sigma^2\ge1.14z\) even with
\(|Z|\le1.74\sigma\). This proves (1).

## 2. Strong estimates before entering the chart

We have \(h,t,Q/(b(1-x^2))>.995=L_0\).
Bounding the cross term in \(\|ha\|_{2,x}^2\) by
\(2\cdot1.08\sigma^3\) now works for both signs of \(T\).
Consequently
\[
 \|a\|_2\le 2\sigma,\quad
 \|g\|_\infty\le1.7\sigma,\quad \|g/\sqrt d\|_2\le1.2\sigma ,
 \qquad d=1-X^2 ,
\]
using the [two-ended inverse](FINITE_EVEN.md#5-controlling-the-final-diagonal)
for \(t_\theta\) with source \(ta\).

We need uniform control when \(\sigma\) is much larger than in
the [original strong estimates](ODD_RIGIDITY.md#5-strong-norms-in-phase-coordinates).
Repeat their logarithmic argument with \(y=\operatorname{arctanh}|x|\).
The flux bounds and \(L_0=.995\) give
\[
 |u|\le30b\sigma(1+y),\quad \|u\|_{2,x}\le44 b\sigma,\qquad
 |f|\le18\sigma(1+y),\quad |v|,|j|\le55\sigma(1+y).
\]
Thus \(|D|,N\le10^4\sigma^2(1+y)^2 e^{55\sigma(1+y)}\).
The mean of \((1+y)^4 e^{.22(1+y)}\) is below 64, replacing
\(1+y\) by \(1.35-\tfrac12\log(1-|x|)\). Interpolating the
resulting \(L^2_x\) bounds \(80000\sigma^2\) with the \(L^1_x\)
bounds gives \(\|D\|_{4/3,x},\|N\|_{4/3,x}\le700b\sigma^{3/2}\).
The same integrated flux estimate with constant 14 then gives
\[
 \begin{aligned}
 \|u\|_\infty&\le[8b+14(88b+700\sqrt\sigma)]\sigma<.9,\\
 \|f\|_\infty&\le[1.59b+14(3.34\cdot1.59+1.334\cdot44+
                                   700\sqrt\sigma)]\sigma<2.75 .
 \end{aligned}
\]
These coarse bounds make \(|f|,|v|,|j|<10.1\). Thus
\(N,|D|<10^5\) and interpolation gives
\(\|N\|_{2,x},\|D\|_{2,x}\le800 b\sigma\).
For \((Q\phi_x)_x=q\) with zero endpoint fluxes use
\[
 \|\phi_x\|_{2,x}\le 2\|q\|_{2,x}/(L_0b),\qquad
 \|\phi\|_\infty^2\le\|\phi\|_{2,x}^2+
                       4\|\phi\|_{2,x}\|\phi_x\|_{2,x}
\]
as in the cited proof. The sources for \(f,u\) have norms at
most \((3.34\cdot1.59+1.334\cdot44+800)b\sigma\) and
\((88b+800)b\sigma\), respectively. Hence
\[
 \|f\|_\infty\le110\sqrt b\,\sigma,\qquad
 \|u\|_\infty\le600\sqrt b\,\sigma,\qquad |f|,|v|,|j|<.03 .
\]
On this range \(R(q)\ge.97q^2/2\). By \(\mathcal E\)
we have \(\|v\|_{2,x}\le2.8b\sigma,\ \|j\|_{2,x}\le4b\sigma\),
and \(2u=3f-j+k\) gives \(\|u\|_{2,x}\le4.5b\sigma\).
Integrating the second flux again now gives
\(\|Q u_x\|_\infty\le(9+6\sigma)b^2\sigma\).

## 3. Capturing the entire level range

From here on use [phase-chart notation](PHASE_CHART.md#1-variables-and-projected-equations)
including \(F=f/b,\ U=u/b,\ \kappa=k/b\). Thus \(v,j\) now
denote \(U-3F,3F-2U+\kappa\). We use the rescaled remainders
\(N,D,J,B\) of that chart and \(\mathcal R(y)=(e^{by}-1-by)/b^2\).
Means and norms without subscripts refer to \(dX/2\).
By §2 and its weighted energy estimate,
\[
 \begin{gathered}
 \|F\|_2\le1.6\sigma,\quad\|F_\theta\|_2\le2l\sigma,\qquad
 \|U\|_2\le4.6\sigma,\quad \|\sqrt d\,U_\theta\|_\infty\le10\sigma,\\
 \|v\|_2\le2.9\sigma,\qquad \|j\|_2\le4.1\sigma .
 \end{gathered}
\]
For the first derivative row use the energy in §1 with
\(H\ge3L_0/l^2,\ t\ge L_0,\ 1+e\ge1-110\sqrt b\,\sigma\).
The flux row uses \(Q u_x=Hdt u_X\).

Set \(R=.005,\ L=\log(3l)\). The real mode potential satisfies
\(\|V\|_2\le(35/6)\|a\|_2<7.2R\) by
[the Riccati contraction](EFFECTIVE_EVEN.md#the-mode).
Thus [the eigenvalue identification](PHASE_BELOW.md#2-capture-at-the-shifted-level)
applies by exact index, giving
\[
             |\delta|\le34.1\sqrt L R/l^2<.003R .
\]
Write \(M=\max(\sigma,\|F\|_\infty,\|U\|_\infty)\).
By §2 we have \(|\mathcal R(y)|\le1.04|y|^2/2\) for all the
needed inputs. Using \(|v|\le4M,\ |j|\le6.01M\) gives
\[
 \|N\|_2\le9\sigma M,\quad \|B\|_2\le19\sigma M,\quad
 \|D\|_2\le42\sigma M,\quad \|J\|_2\le10\sigma M+.011 l\sigma .
\]
In \(D\) use \(\|gU_\theta\|_2\le12\sigma^2\) and the coarser
\(|\delta|\le1.08\sigma\). In \(J\) use the stronger eigenvalue
bound and \(\|gF_\theta\|_2\le3.4 l\sigma^2\).

The [Legendre inverse bounds](PHASE_BELOW.md#improving-the-sup-norms)
and partial fractions give
\[
 \|U\|_\infty\le9.2\sigma+31.5\sigma M,\qquad
 \|F_\perp\|_\infty\le32\sigma M+.0143\sqrt l\,\sigma .
\]
Indeed for \(F_\perp\) the coefficient of \(\sigma M\) is at most
\(.401(.751+1.3/14)42+1.3\cdot10/14\).
Adjoin the orthogonal degrees \(0,1,l\) with evaluation norm
\(\sqrt{2l+5}\). Then \(M\le2.4\sqrt l\,\sigma+32\sigma M\),
so \(M<2.6\sqrt l\,\sigma\). All rows of the
[chart's input ball](PHASE_CHART.md#3-a-holomorphic-ball-with-an-explicit-radius)
now hold by (1), including the tightened eigenvalue bound.
Uniqueness of the projected fixed point captures the genuine
profile.

We need a sharper bound on the two coordinates \(s,Z\) of the
captured profile. From (1),
\[
 \mathcal E/b^2\le3c_b(\sigma^2-z)+r\le1.35r.
\]
Using the lower quadratic bound on \(\mathcal R\) and minimizing
the pointwise quadratic over \(U\) gives
\[
 \frac{\mathcal E}{.97b^2}
 \ge\left\langle t(3F^2-\kappa F+\kappa^2/6)\right\rangle .
\]
Since \(|\kappa|\le7.5 b\sigma^2\) and \(\langle t\rangle=1\),
we obtain
\[
 3\|F\|_2^2\le\frac{1.35r}{.97 L_0}+7.5 b\sigma^2\cdot1.6\sigma
 <3(.0022)^2 .
\]
In particular **every profile in the target range** has
\(\sqrt{s^2+Z^2}<.0022\). Conversely, every real point of the
parameter ball of radius \(R\) yields a profile of order \(n\)
by [analytic reconstruction](PHASE_CHART.md#4-why-this-chart-describes-genuine-solutions)
at [either parity](PHASE_BELOW.md#1-which-parts-of-the-chart-work-at-both-parities).
Thus the entire circle at radius .0022 lies below the cutoff.

## 4. A holomorphic estimate modulo quadratic polynomials

We prove that on the complex parameter ball of radius \(R\),
there exists a polynomial \(Q_2(s,Z)\) of degree at most two with
\[
 \boxed{\
       \left|\Gamma-Q_2\right|\le3R^2,\qquad
               \Gamma=\frac{\log(K/K_n)}{b^2}.
       \ }                                                       \tag{2}
\]
The [earlier estimate](PHASE_CHART.md#3-a-holomorphic-ball-with-an-explicit-radius)
is \(|\Gamma|\le70R^2\). Only Taylor degrees at least three
will enter the radial derivative error. Accordingly \(Q_2\) can
be any sufficiently good polynomial approximation. In particular
we need not estimate every Taylor coefficient separately.

### Leading approximations

Use the following linear polynomials in \((s,Z)\), with
\(p=\sqrt3X,\ w=4\sqrt d/\pi,\ E(y)=y+b\mathcal R(y)\):
\[
 \begin{aligned}
 F_0&=sp+Z\eta,& U_0&=(b/\alpha)(\lambda-2)sp,\\
 v_0&=U_0-3F_0,& j_0&=3F_0-2U_0,\qquad a_0=(1-b)F_0 .
 \end{aligned}
\]
Here \(a_0\) is local to this section. Both \(v_0,j_0\)
have norm at most \(3R\). For the remainder of this section
all bounds on complex profiles come from the **fixed point**
estimates of [the chart, §3](PHASE_CHART.md#3-a-holomorphic-ball-with-an-explicit-radius),
including its source, inverse and low coefficient estimates.

Write \(F=c+F_0+F_\perp\), with \(F_\perp\) orthogonal to the
three displayed degrees. The chart bounds give
\[
 |c|\le5R^2,\quad \|F_\perp\|_2\le9R^2,\quad
 \|F-F_0\|_2\le10.3R^2<.052R .
\]
Write \(U=U_0+(b\lambda/\alpha)c+U_\perp+U_e\), where
\(U_\perp=D_2^{-1}D\) has no constant or linear part. The
remaining low-degree error \(U_e\) has norm below \(.051R^2\)
from chart step 4, including the correction
\(2(b/\alpha)\delta sp\). Thus
\[
 \|U-U_0\|_2\le29.1R^2,\qquad
 \|\sqrt d\,(U-U_0)_\theta\|_\infty\le108R^2.
\]
Here \(\|U_\perp\|_2\le16R^2\) and its weighted derivative
has norm at most \(106R^2\).

We will use the exact partial fraction identity
\[
 F_\perp=C[(I-\Pi_l)U_\perp+R_lD]+R_lJ,\qquad
 C=\alpha/(bh(\lambda-2)),\qquad |C-.4|<.001.
\]
Indeed \(b(\lambda-2)=10/3+2b/3\), and
\(|\delta|\le.003R\). Here \(R_l\) denotes the complementary
Legendre inverse in PHASE_CHART. Since
\(\|D\|_2\le34\sqrt l R^2,\ \|J\|_2\le3.2l R^2\), one has
\[
 \|\Pi_l U_\perp\|_2\le.013R^2,\qquad
 \|F_\perp-.4U_\perp\|_2\le2.14R^2 .
\]
The second inequality uses
\(.001\cdot16+.401(.013+17/14)+1.6<2.14\).
After adding the low parts using \(|b\lambda/\alpha-2.5|<.01\),
\[
 \|(F-F_0)-.4(U-U_0)\|_2\le2.3R^2 .
\]
Hence
\[
 \|v-v_0\|_2\le.065R,\qquad
 \|j-j_0\|_2\le.162R
\]
by \(v=U-3F,\ j=3F-2U+\kappa,\ |\kappa|\le.01R\).

### Geometry and eigenvalue

Let \(g_0\) be the chart's two-ended linear inverse with source
the projection of \(a_0\) orthogonal to \(\sqrt d\).
Let \(t_0\) be its zero-mean primitive in \(\theta\).
Then \(\|g_0/\sqrt d\|_2\le R/\sqrt3\).
Using \(a=(1-b)E(F)-\delta+\delta a\) gives
\(\|a-a_0\|_2\le11R^2\). Thus the two-ended inverse yields
\[
 \|(g-g_0)/\sqrt d\|_2\le7R^2,\qquad
 \|t-1-t_0\|_2\le7R^2 .
\]
For the first use \(\|g\|_\infty\le1.02R\). For the second,
\(\|t-1\|_\infty\le\pi\|t\|_\infty\|g\|_\infty\le.017\),
so the derivative \(tg-g_0\) has norm bounded by
\(7R^2+.017\cdot.73R\). Divide by \(\sqrt2\) by the Legendre gap.

Take \(V_0=35(\mathcal T/2-I/6)a_0\), with the chart's
linear contraction \(\|\mathcal T/2-I/6\|\le1/6\). Then
\(\|V-V_0\|_2\le74 R^2\) by
\(35(11/6+1.02^2/4)<74\), using
\(\|I/4-\mathcal T/2\|\le1/4\).
For \(e_n,E_n\) in [the simple-eigenvalue argument](PHASE_CHART.md#2-the-simple-eigenvalue)
let \(\delta_0=\langle e_n^2 V_0\rangle/E_n\).
The complementary correction bound there gives
\[
 |\delta-\delta_0|\le.04 R^2 .
\]
Indeed after division by \(R^2\), the error is at most
\[
 \frac{4.5\sqrt L}{l^2}(74+7.2^2/.91)
          +2(34\sqrt L/l^2)^2 <.04 .
\]
The last term uses \(\delta=\tau/(E_n+\tau)\),
\(|\tau|\le34\sqrt L R\).

### Weighted mean and entropy

Define the quadratic approximation
\[
 D_q=g_0(U_0)_\theta-
                 (6m F_0^2+\alpha v_0^2+\beta j_0^2)/2 .
\]
We claim \(\|D-D_q\|_1\le1.3 R^2\).
In fact \(\|B\|_1\le16R^2\). Replacing it by the displayed
quadratic expression costs at most \(.75R^2\). To see this,
the exponential remainder differs from the square divided by
two by at most .0001 times the latter in modulus, since
\(|by|<.00007\). After division by \(R^2\) the total cost is
at most
\[
 [2\cdot.052(2+.052)+1.334\cdot.065(6+.065)
                   +.667\cdot.162(6+.162)]/2+.0001\cdot16 .
\]
The terms \(2\delta U/h\) and the factor \(1/h\) on \(B\)
add at most \(2\cdot.003\cdot3.2\cdot1.0001+.0001\cdot16\).
The product \(gU_\theta\) contributes at most
\((7\cdot5.5+.578\cdot108)R\) by the weighted derivative bounds.
These give the claim.

In the scalar mean we can exploit the smoother test \(w-1\).
We have
\[
 \|R_l(w-1)\|_2\le1.2/l^2 .
\]
Indeed \(\|w-1\|_2\le.29,\ \|w_\theta\|_2<.74\). On degrees
through \(l/2\) use the bound \(1.34/l^2\) for the inverse.
The remaining degrees have input norm at most \(2\cdot.74/l\)
by the derivative energy. On these use \(1/(2l)\).
By self-adjointness of this real multiplier, the partial
fraction identity and the \(L^1\) to \(L^2\) bound .75 on
\(D_2^{-1}\), we obtain
\[
 \left|\langle(w-1)(F_\perp-.4D_2^{-1}D_q)\rangle\right|
 \le.15R^2 .
\]
In units of \(R^2\) the bound is
\[
 .29[.001\cdot16+.401(.013+.75\cdot1.3)]
      +(1.2/l)(.401\cdot34/\sqrt l+3.2).
\]

Write \(T_*=\langle t E(F)\rangle\) so on real profiles
\(T_*=T/b\). The fixed point equation for the constant
coefficient of \(F\) gives
\[
 T_*=\frac{\delta+h\langle wg^2\rangle}{1-b}
 -\langle(w-1)(Z\eta+F_\perp)\rangle
 +\langle(t-1)F\rangle+b\langle(t-w)\mathcal R(F)\rangle .
\]
Form the polynomial \(T_q\) by replacing the four terms by
\[
 \frac{\delta_0+\langle wg_0^2\rangle}{1-b},\quad
 -\langle(w-1)(Z\eta+.4 D_2^{-1}D_q)\rangle,\quad
 \langle t_0 F_0\rangle,\quad 0 ,
\]
respectively. Then
\[
 |T_*-T_q|\le.33R^2 .
\]
Indeed \(|\langle w(hg^2-g_0^2)\rangle|/R^2\) is at most
\(1.28[7R(.73+.578)+.003 R\cdot.73^2]<.06\).
The third term costs at most \((.74\cdot.052+7R)R^2<.074R^2\);
the fourth costs at most \(b(1.02+1.28)1.0001\cdot1.2^2R^2/2\).
Combine with the \(\delta\) and \(F_\perp\) bounds above.

Finally put
\[
 S_*=\langle t[3\mathcal R(F)+2\mathcal R(v)+\mathcal R(j)]\rangle,
 \qquad S_q=\langle 3F_0^2+2v_0^2+j_0^2\rangle/2.
\]
We have \(|S_*-S_q|\le.45R^2\). First replacing \(t\) by one
and the remainders by half-squares costs at most
\((.017\cdot1.0001+.0001)24R^2\) by the chart's norm table.
The pure error squares cost at most
\((3\cdot.052^2+2\cdot.065^2+.162^2)R^2/2\).
In the cross products all pairings of \(F-F_0\) and \(\kappa\)
with the linear polynomials vanish by orthogonality.
The projection of \(U-U_0\) on \(p,\eta\) has norm at most
\((.051+.013)R^2\). Hence the remaining cross terms cost at most
\(12\cdot.065 R^3\), giving the asserted error.

The integrated equation of the chart reads
\(\Gamma=(\mathcal B/b)T_*-S_*\), with \(0<\mathcal B/b\le7.51\).
Taking \(Q_2=(\mathcal B/b)T_q-S_q\) proves (2) since
\(7.51\cdot.33+.45<3\).

## 5. Radial transversality and topology

Along any real unit direction \(e\), write
\(\Gamma(\rho e)=\sum_{j\ge0} c_j\rho^j\).
Averaging the squared modulus of (2) on complex circles on
this line and increasing their radii to \(R\) gives
\[
                  \sum_{j\ge3}|c_j|^2 R^{2j-4}\le9.
\]
This uses only orthogonality on circles. The coefficients of the
approximating polynomial itself disappear. By Cauchy–Schwarz with
\(x=\rho/R\),
\[
 \left|\frac{\partial_\rho\Gamma(\rho e)}{\rho}
                  -\frac{c_1}{\rho}-2c_2\right|
 \le3\left(\sum_{j\ge3}j^2 x^{2j-4}\right)^{1/2}
 =3x\sqrt{\frac{9-11x^2+4x^4}{(1-x^2)^3}}.
\]
The [central estimates](PHASE_CHART.md#5-uniform-strict-concavity-on-the-captured-disk)
at both parities give \(2c_2<-6.56\),
\(|c_1|\le7.51\cdot4.55l^{-5/2}<.000062\).
The factor following 3 on the right is increasing, below .31
at \(x=.1\) and below 1.62 at \(x=.44\). Thus the radial
derivative is strictly negative throughout
\[
                   .000029\le\rho\le.0022 .
\]
On the part through \(\rho=.0005\) use
\(.000062/.000029+3\cdot.31<6.56\), and thereafter use
\(.000062/.0005+3\cdot1.62<6.56\).

On the inner disk \(\rho\le.000029\), the
[known strict Hessian bound](PHASE_BELOW.md#1-which-parts-of-the-chart-work-at-both-parities)
and interior maximizer give a single critical point. The new
annular argument requires no assertion of strict concavity on
the larger disk. All profiles above and including the new cutoff
lie strictly inside that larger disk by §3. Every level from the
cutoff up to but excluding the maximum is therefore regular.
In the chart the compact superlevel set has one disk near the
maximum by nondegeneracy and uniqueness. Between regular levels
the flow of \(\nabla\Gamma/|\nabla\Gamma|^2\) gives a product
since each closed intervening band is compact. Thus there is a
single disk down to the cutoff, with one circle at each regular
level. Reconstruction and its inverse are continuous in the
profile topology. Below \(K_n\) the [two marked resonances](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
are transverse, and deleting them gives one arc of each sign as
claimed. In particular a component missing Kerr in closure must
lie entirely below the new cutoff at these orders.

## Verification

Run from this directory with Python 3.9 or later and assertions
enabled.

~~~sh
python3 -B threshold_overlap.py
~~~

The [driver](threshold_overlap.py) runs the earlier spectral
and chart checks, then the new rational comparisons.
The [saved output](threshold_overlap_replay.txt) records the run.
The bounds use \(l\ge200,\ b\le1/12000,\ \sqrt{\log(600)}<2.53\)
and monotonic decrease of \(\sqrt{\log(3l)}/l\). The exponential
upper estimates use a finite Taylor sum with a geometric tail
bound. The comparisons supplement the written analysis and
the prior results cited here. They do not check the analytic
proof by formal deduction.
