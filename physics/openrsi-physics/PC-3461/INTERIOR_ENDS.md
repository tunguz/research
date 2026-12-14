# Separation from the affine profiles down to zero angular constant

Work at \(\Lambda=-1,\ c=1\) on \([0,1]\) with ordered ends and
write \(W=G'''/G\). A field here is a **nonzero smooth regular
first variation fixing \(K\), the interval and both slopes of \(Q\)**.
Define
\[
 m=\int_0^1G\,dx,\qquad a=3\int_0^1(2x-1)G\,dx,\qquad
 G_{\rm aff}=m+a(2x-1),\qquad d_G=\int_0^1|G-G_{\rm aff}|\,dx .
\]
The affine profile has the same inward slopes. Its angular constant is
\[
 K_{\rm aff}=8m(m^2-a^2)(1-2m)((1-m)^2-a^2).
\]

**Two results.** First, at every order the quantitative inequality
\[
 \boxed{\displaystyle K\le
      \frac{K_{\rm aff}}{(1+2d_G^2)^3}}                          \tag{1}
\]
holds for all regular solutions. Second, for each fixed finite order
\(n\) there is a number \(\eta_n>0\) such that **every non-affine
profile of this order admitting a field** satisfies
\[
         \min\{|W(0)|,|W(1)|,d_G\}\ \ge\ \eta_n .                \tag{2}
\]
In particular every compact detached component in the open angular
range contains a profile with
\(K/K_{\rm aff}\le(1+2\eta_n^2)^{-3}\), by the
[support theorem](INTERIOR_SUPPORT.md#6-an-unconditional-regular-variation-fixing-both-slopes).
There is no lower cutoff on \(K\) in (2). The proof gives no
computable value of \(\eta_n\) and does not exclude components
well separated from the affine family.

## 1. Quantitative stability of the angular inequality

Use \(s=2x-1\) and brackets for uniform averages on \([-1,1]\).
In this section \(G(s)\) denotes the warp factor in this coordinate.
Write
\[
 \rho=(K/K_{\rm aff})^{1/3},\qquad \Delta=1/\rho-1.
\]
By [the angular inequality](ADS_ANGULAR.md), \(0<\rho\le1\).
For \(a=0\), with \(L=P/G,\ J=K/(GP^2)\), Hölder gives
\[
 \left\langle\frac mG\right\rangle
 \le m\left(\frac{\langle L\rangle^2\langle J\rangle}K\right)^{1/3}
 =1/\rho ,
\]
since the log fluxes give
\(\langle L\rangle=2-2m,\ \langle J\rangle=2-4m\).
Thus \(d_G^2\le m\langle(G-m)^2/G\rangle\le m^2\Delta\)
and \(m<1/3\).

Otherwise reflect so \(a>0\). In the notation of
[the affine length argument](ADS_ANGULAR.md#2-maximizing-the-affine-length),
put \(l=m-a,\ r=m+a,\ z=1/H(t)\). This is an increasing coordinate
from \(l\) to \(r\). On this interval use the uniform expectation
\(\mathbf E\) and set
\[
 u(z)=\left(\frac{U(1/z)}{2z^3}\right)^{1/3},
 \qquad V(s)=\rho\,z(s)/G(s).
\]
Then
\[
 \left\langle\frac Gz\right\rangle=1,\qquad
 \mathbf E u^3=1,\qquad
           u\,\frac{dz}{2a}=V\,\frac{ds}{2}.                    \tag{3}
\]
Indeed \(pH\,dt=6aG\,ds/z\) and \(\int pH\,dt=12a\).
The second equality is the fixed integral of \(yU(y)\) in that
argument, with \(y=1/z\). For the last equality use
\[
 q^{1/3}dt/H=K_{\rm aff}^{1/3}u\,dz
            =K^{1/3} a z\,ds/G ,
\]
by \(H''=2q/K_{\rm aff}\), \(U=-D'\), \(D=-dt/dy\),
\(q=K/P^3\) and \(dt=aL\,ds\).

Let \(\mu=\mathbf E u=\langle V\rangle\le1\) and \(B=1-\mu\).
From (3), Cauchy–Schwarz and \(\langle 1/V\rangle=1/\rho\),
\[
 \begin{aligned}
 \langle |G-z|\rangle^2
 &\le mr\left(\langle G/z+z/G\rangle-2\right)
 =mr(\mu/\rho-1)\le mr(\Delta-B),\\
 \langle|V-1|\rangle^2
 &\le \mu\langle (V-1)^2/V\rangle
 =\mu(\Delta-B),\\
 (\mathbf E|u-1|)^2
 &\le \mathbf E (u-1)^2\le 3B/2 .
 \end{aligned}
\]
The last step uses \((u-1)^2(u+2)=u^3-3u+2\).
Compare the cumulative masses of the two sides of (3) up to
corresponding points \(s,z(s)\). Their uniform masses differ by
\((G_{\rm aff}(s)-z(s))/(2a)\). The same estimate on the complementary
interval gives
\[
 \|z-G_{\rm aff}\|_\infty
 \le a(\langle |V-1|\rangle+\mathbf E|u-1|).
\]
In detail, the absolute difference of the uniform masses on either
piece is bounded by the sum of the two integrals of the absolute
deviations on that piece. The two differences have equal magnitudes,
so adding yields the displayed factor \(a\). Hence
\[
 d_G^2\le\big[(\sqrt{mr}+a)^2+3a^2/2\big]\Delta
            \le\tfrac12\Delta ,
\]
since \(a<\min(m,1-3m)\le1/4\) and
\(mr<m(1-2m)\le1/8\). This proves (1).

## 2. What happens when an end slope degenerates

We first show that, at fixed order, **the absolute value of
\(W\) at a degenerating end tends to infinity**. The argument
does not require a field. Place this end at zero and write
\(k=Q'(0)\to0\). Use the
[rescaling theorem](ADS_COMPONENTS.md#7-the-end-rescaling-and-a-second-finiteness-theorem).
On passing to subsequences, the unit-slope limit at \(x=ky\)
has either \(G\equiv1\) or a nonconstant \(G\) vanishing to
order one or two and tending to one at infinity. In the latter
two cases the limiting inward mode at zero is nonzero. Otherwise
endpoint uniqueness would force the mode to vanish, and the
limit would be affine, impossible for that bounded nonconstant
function on a half-line. Since this rescaled mode is
\(k^3 W(ky)\), the claim follows in both cases.

In the constant case set \(V=28G-6,\ R=Q'\). On a fixed small
interval \([0,\epsilon]\), for all sufficiently far members of
the subsequence,
\[
 V>0,\qquad 7RV+QV'>0 .
\]
Indeed for any \(x_j\to0\), pass further so \(x_j/k_j\) has
a finite or infinite limit. In the first case smooth inner
convergence gives \(G\to1,\ R/k_j\to1+4\lim(x_j/k_j)\) and
\(QG'/k_j\to0\). In the second, the intermediate rescaling by
\(x_j\) gives \(G\to1,\ R/x_j\to4,\ QG'/x_j\to0\).
This proves the inequalities by contradiction. The mode equation
now gives
\[
 \left(W^2+\frac QV(W')^2\right)'
          =-\frac{7RV+QV'}{V^2}(W')^2\le0 .
\]
If \(|W(0)|\) were bounded along a subsequence, the unscaled
exterior limit would have bounded \(G'''=GW\) near zero and
therefore \(1-G=O(x)\), since its limiting value is one.
This contradicts [the exterior estimate](ADS_COMPONENTS.md#6-which-components-contain-these-two-sectors).
Briefly, \(H=-\log G\ge0\) would be \(O(x)\) and
\((QH')'\le2H,\ QH'\to0,\ Q/x^2\to2\). For small \(y\),
\(H'(t)\le\tfrac23\sup_{0<x\le y}H(x)/x\) on \(0<t\le y\).
Integration forces \(H=0\) there, inconsistent with \(L>0\)
on the exterior. The same argument shows that the exterior
cannot be affine. In particular its mode at the opposite simple
axis is nonzero by endpoint uniqueness and smooth convergence
there, as in [the node argument](ADS_COMPONENTS.md#8-the-node-count-at-a-degenerating-end).

## 3. The only remaining possible limits

Suppose (2) fails. Choose profiles with a field for which the
minimum tends to zero. By §2 and smooth interior convergence
a degenerating end is impossible. In fact the exterior is
non-affine, so even \(d_G\to0\) would contradict convergence on
compact interior intervals after taking limits of the bounded
coefficients \(m,a\). With slopes bounded below, the
[compactness of the regular jets](ADS_COMPONENTS.md#3-finite-topology-all-the-way-to-zero-with-comparable-slopes)
gives smooth convergence of \(Q,G,W\), with \(Q\) positive inside
and \(G\) positive there as well. At either simple axis
\(W=0\) forces \(W\equiv0\), so the limit must be affine in
every case. Positive limiting \(K\) is excluded by
[the affine field theorem](INTERIOR_AFFINE.md).

At \(K\to0\) the limit must have one zero of \(G\) at an axis.
Indeed the affine formula for \(K\) continues to the limit by
evaluating the reconstruction on the interior, or by continuity
of the endpoint jets. Since \(m>0,\ |a|\le m,\ 3m+|a|<1\),
its vanishing implies \(|a|=m\). Reflect so that
\[
 G_*(x)=h x,\qquad h>0,\qquad P_*(x)=G_*(x)\quad(x>0).
\]
The formula for \(P_*\) follows from
\(P=2G(1-G)+(QG')'-Q(G')^2/G\).
Here and below the star denotes the limit. The normalized modes
\(W/W(0)\) converge smoothly to a regular order-\(n\) mode \(w_*\)
with \(w_*(0)=1\), by the two simple-end mode formulas in the
regular jet construction. Interior mode zeros are simple and
the endpoint values nonzero. Hence this is the endpoint
of the [order-\(n\) affine resonance curve](BIFURCATION.md#4-the-admissible-part-of-each-curve).
Indeed its tilt has absolute value strictly less than one by
positivity of the two slopes. The affine mode condition and
\(|a|=m\) give the unique threshold equation for that tilt.

Normalize the field by the sum of squares of the six variations
of \((G,G',G'')\) at the two axes being one. This is possible
by uniqueness in the scalar jet construction, which also gives
smooth subsequential convergence of \(\delta Q,\delta G,\delta W\).
For clarity, the analytic contraction there determines the
linearized solution by its initial jets even at a vanishing
limiting \(G\), since the formula for \(W\) uses only \(G''\)
and \(Q/x\). On each original profile these are the linearized
scalar equations, and the variations of \(P\) are then determined
by reconstruction. At the affine limit the first variation
\(\delta W_*\) solves the homogeneous mode equation. If it were
zero then \(\delta G_*''=0\) by the first mode equation, and
\(\delta Q_*''=6\delta G_*\) with clamped boundary data would
give zero limiting jets. Thus we may rescale to
\(\delta W(0)=1\) with bounded data and
\(\delta W_*=w_*\).

## 4. Control of the moment at the vanishing axis

Use the notation of [the affine field theorem](INTERIOR_AFFINE.md#1-a-moment-for-fields-with-variable-angular-constant),
in particular
\[
 v=\int_0^x L,\qquad q=K/P^3,\qquad B_{vv}=\delta q\big|_v,
 \qquad \beta=\frac{G^2P B}{KQ^2},\qquad y=\frac{\beta'}{6G}.
\]
By (3) of that theorem, since the field fixes \(K\),
\[
                 0=\int_0^1 Q^3\frac{W}{W(0)} y\,dx .          \tag{4}
\]
We justify passage to the limit despite both \(G\to0\) near
the left cap and the factor \(1/K\) in \(\beta\).

Write \(d=G(0)\to0,\ k=Q'(0)\to k_*>0\). The
[jet identity](ADS_COMPONENTS.md#6-which-components-contain-these-two-sectors)
is
\[
 K=2dpD,\quad p=kG'(0)+2d(1-d),\quad
 D=k^2G''(0)+2(1-d)(p-d).
\]
Both \(p,D\) have strictly positive limits and their variations
are bounded. Thus \(\delta K=0\) gives \(\delta d=O(d)\).
All variations in the next estimates are at fixed \(x\) unless
marked otherwise. Put \(\Gamma=GP\). On a fixed small interval
at the left,
\[
 \begin{array}{ll}
 G\asymp d+x,& |\delta G|\le C(d+x),\\
 \Gamma\asymp d+x^2,& |\delta\Gamma|\le C(d+x^2),\qquad
                        |\Gamma'|\le C(d+x).
 \end{array}                                                    \tag{5}
\]
Here the constants are uniform. Indeed
\[
 \Gamma=2G^2(1-G)+RGG'+QGG''-Q(G')^2
\]
is smooth in the scalar jets. Its value at zero is \(dp\),
its derivative there is \(2d(G'(0)+kG''(0))\), and both variations
are \(O(d)\). Its limiting second derivative is \(2h^2\).
Taylor's theorem proves (5). The comparison for \(G,\Gamma\)
and the upper bounds on their variations extend to the whole
interval by convergence away from zero.

In particular \(|(\log P)'|\le C/(d+x)\) near zero and
\(|\delta\log P|\le C\). We also need the latter estimate at
fixed \(v\). Using \(F=QG'/G\),
\[
 \delta v=\delta F-2\int_0^x\delta G,\qquad
 \delta F=\delta Q\,G'/G+Q(G\delta G'-G'\delta G)/G^2 .
\]
The numerator \(G\delta G'-G'\delta G\) is \(O(d+x^2)\)
by its initial value and its derivative
\(G\delta G''-G''\delta G=O(d+x)\). Since
\(\delta Q=O(x^2)\), it follows that
\[
 |\delta v|\le C\frac{d+x^2}{d+x},\qquad
 |\delta x|_v=|\delta v|/L\le C(d+x),
\]
using \(L=\Gamma/G^2\). Thus \(|\delta\log P|_v\le C\) globally.

The primitive \(B\) has zero value and derivative at the right
end, so integrate from there. Since
\(\delta q|_v=-3q\,\delta\log P|_v\),
\[
 \frac{|B_v(x)|}{K}\le C\int_x^1\frac{G}{\Gamma^2}\,ds
       \le\frac C{d+x^2},\qquad
 \frac{|B(x)|}{K}\le C\int_x^1\frac{L(s)}{d+s^2}\,ds
       \le\frac C{d+x}.
\]
The first integral is bounded by integrating
\((d+s)/(d+s^2)^2\), with the numerator term \(d\) bounded
using \(d/(d+s^2)\le1\). Near zero,
\(|B'|/K\le C/(d+x)^2\) and \(Q\asymp x\). Differentiating
\(\beta=G\Gamma B/(KQ^2)\) then gives
\[
 |\beta'|\le C\frac{d+x^2}{x^3},\qquad
            |Q^3 y|\le C\frac{d+x^2}{d+x}\le C.                 \tag{6}
\]
These bounds suffice for dominated convergence.

## 5. Identification away from the vanishing axis

For every \(x_0>0\), the limit of \(y\) on \([x_0,1]\)
depends only on the limiting scalar solution and its limiting
field. Indeed \(\delta v(x)=-\int_x^1\delta L\) by stationarity
of \(v_*\), and \(B/K\) is obtained by two right-hand integrations
of \(-3P^{-3}\delta\log P|_v\) in \(v\). These expressions converge
smoothly on that interval. Division by \(Q^2\) at the right
axis is continuous there by the double vanishing of \(B/K\).

Now approach the same limiting affine profile along its **affine
resonances** with positive \(K\). Take their fixed-slope fields
normalized by \(\delta W(0)=1\). They also fix \(K\) by the
moment identity, since \(W=0\) on affine profiles. Their scalar
fields converge to precisely the same limiting field as in §3.
Indeed the regular mode with value one is unique,
\(\delta G''=-(Qw'+3Rw)/10\) for \(w=\delta W\), and the clamped problem for
\(\delta Q\) fixes the two remaining affine constants. Therefore
the explicit [affine formula](INTERIOR_AFFINE.md#2-an-explicit-affine-lift)
identifies the limit on each \([x_0,1]\) as
\[
 y_*=w_* /(4C_*),\qquad
 C_*=4G_*^3-11G_*^2+6G_*+(3-2G_*)h Q_*'+2h^2 Q_* >0 .
\]
For example \(C_*=3h k_*\) at zero. By (6) and smooth convergence
away from the left, the right side of (4) tends to
\(\int_0^1 Q_*^3 w_*^2\,dx/(4C_*)>0\). This contradiction
excludes the last possible limit and proves (2).

[Symbolic checks](interior_ends.py) verify the coordinate factors,
numerical inequality, mode energy and endpoint identities.
The compactness, estimates and limiting arguments are analytic,
outside Lean.
