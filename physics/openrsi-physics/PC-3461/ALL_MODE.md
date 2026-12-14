# A uniform small-mode exclusion at every angular constant

Take the nonconstant regular stable shots of the
[projected discriminant](D_TURNS.md), with unit inward slope. Use
\[
 1/3<m<1/2,\quad a=3m-1,\quad K=k(m),\quad
 k(s)=8s^3(1-s)^2(1-2s),\quad g=G(0),\quad v=G_x(0),\quad
 \lambda=G_{xx}(0).
\]
Let \(V=\log(m^3(2-2m)/(g^2P_i))\), and let \(c\) be the reciprocal
direction, so \(|c|V=|h_i-h_{\rm aff}|\).

**Computer-assisted theorem.** At any stationary point of the
projection to \(c\) on the limiting stable section,
\[
 \boxed{\quad
 |c|V>10^{-47},\qquad
 |\lambda|>10^{-45}\ \text{if }g\le3/5,\qquad
 |\lambda|>10^{-45}\sqrt K\ \text{in all cases}.
 \quad}                                                       \tag{1}
\]
In particular, at every fixed \(K\), for each signed
\[
             0<|c|\le \frac{10^{-47}}{2\log(80/K)}
\]
there is exactly one regular stable shot in the whole plane. It is
simple and on the arc from the double end \(D\).
The constants are conservative. The new finite-cut test in §1
is uniform up to both angular limits. Section 2 reaches that cut from
a neighborhood of \(D\). Section 3 handles the other jets with small
mode. The proof uses two interval calculations outside Lean.

This improves the [previous uniform mode bound](POLAR_STABLE.md)
and extends the [small-direction calculation](SMALL_DIRECTION.md)
to all angles. There is no claim here that all intermediate modes
are regular, or that the finite-order solution sets are connected.

## 1. A transverse cone with decreasing radial allowance

Use the [canonical variables and equations](ALL_CONE.md#1-stable-states)
with \(z=a=d^2\), \(M=-U\), \(\Omega^2=6-8m\). Write
\[
 \begin{gathered}
 h=m(1-m)/(2-m),\quad f=\sqrt{1-hM},\quad L=(1-1.5hM)/f,\\
 H=\sqrt{\Omega^2-zR^2/4},\quad B=Z+dRE/2,\quad
 X=U+.75zE^2,\quad Y=p+1.5dEB,\quad D_1=\delta Y+L\delta X.
 \end{gathered}
\]
At any cut of a nonconstant regular stable shot, suppose
\[
      M\le.04,\quad p\le.05,\quad |E|\le.25,\quad R\le1.03.
                                                                  \tag{2}
\]
A sufficient condition for transversality at fixed \(m\) is
\[
 \begin{aligned}
 &D_1\ne0,\quad |\delta X|\le .8|D_1|,\quad
   |Y\delta R|\le A_*|D_1|,\quad
   A_*=1.12-.4\sqrt M-.4(1+R),\\
 &M(H^2(\delta E)^2+(\delta B)^2)\le .25D_1^2 .
 \end{aligned}                                                    \tag{3}
\]
The change with \(R\) allows a large radial variation near \(R=-1\)
and restricts that variation as the orbit approaches \(R=1\).

Here are the modifications to the proof of
[the earlier cone](ALL_CONE.md#2-the-cone).
For \(0\le d\le.71,\ 0\le M\le.05,\ |E|\le.25\), the
[interval calculation](all_mode.py) gives, in the same notation,
\[
 \begin{gathered}
 F<1.06,\qquad A>.20,\qquad b_0>.28,\qquad |b_1|<1,\qquad
 b_2>2.3\Omega^2,\qquad \Omega^2>1.98,\quad .75d/\Omega<.38,\\
 D=-2M+M^2(b_0+b_1E)+b_2E^2\ \ge-2M+2.3\Omega^2 E^2 .
 \end{gathered}
\]
Since \(R'=F-R^2,\ M'=-p,\ p'\le Rp\) and \(p>0\), we retain
\(M\le.04,\ R\le1.03,\ p\le.05+1.03(.04)\).
At \(|E|=.25\) we would have
\(2Rp=D+3Z^2\ge-.08+2.3(1.98)(.25)^2>2(1.03)(.05+1.03(.04))\).
This proves continuation. Also \(R>-1\) by the
[global radial comparison](MID_RADIAL.md#4-a-global-bound-in-canonical-coordinates).

Use asymmetric barriers
\[
      -.13\le w=\frac{Y-Mf+.75zLE^2}{zM}\le .73 .
\]
In the late-time argument of the earlier cone, the lower boundary
is negative and the upper one exceeds \(1/\Omega^2\).
At either contact or between them, the angular radius
\(t^2=(\Omega^2 E^2+Z^2)/M\) satisfies
\[
 t^2\le \frac{2+2(1.03)(1+.505(.73))}{2.3-2(1.03)(.38)}
       <1.875^2 .
\]
Indeed \(2Rp/M\ge-2+2.3t^2\), and for \(R\ge0\),
\(p/M\le 1+.505(.73)+.38t^2\) by the cross term in \(Y\).
Use the same exact energy substitution and contact expressions as in
the earlier cone. The checker gives both strict contact signs,
\(Y/M>.25\) and \(p/M>.005\).

For the variational faces of the cone use the widths \(K=.8,\ C=.5\)
in that calculation, with \(A_*\) above in place of the old \(a_*\).
Only the radial face has an extra derivative. In the expression
\((1+R)c_1+t^2c_2+\sqrt M\, c_3\) there, replace
\[
 c_1\longmapsto c_1-.4(1-R),\qquad
 c_3\longmapsto c_3+.4\sqrt M(3h-zF_1/2).
\]
This adds exactly \(-.4R'\) since \(F=1-3hM+zMF_1/2\).
The interval checker verifies all the strict signs, including
\(D_1'/D_1>.10\). Thus (3) persists and a tangent vector to the
stable manifold, which would decay, cannot satisfy it.

## 2. Direct transfer from the ordinary axis jets

The [large angular strip](ALL_CONE.md#7-a-larger-strip-with-no-projected-critical-points)
already treats \(a\le(19/64)^4\). In the rest of the proof take
\(m\ge11007/32768\), hence \(a>.0077\), and \(V>2a\) by the
[uniform projection theorem](UNIFORM_FLOW.md). We prove transversality
under the hypotheses
\[
 \left|\frac{g-(1-2m)}a\right|\le10^{-8},\qquad
 \left|\frac{v-a^2}{a^2}\right|\le4\cdot10^{-8},\qquad
 |\lambda|\le10^{-45}.                                         \tag{4}
\]

### Axis derivative

Set \(P_i=v+2g(1-g)\). Use the jet relation
\[
 \mathcal F(g,v,\lambda)=2gP_i[\lambda+2(1-g)(P_i-g)]=K,\qquad
 N=\mathcal F_g-3a\mathcal F_v .
\]
On (4) the checker gives \(N>.1a,\ 1<\mathcal F_v/g<20\)
by polynomial evaluation, without dividing by a small \(g\).
The [fixed-direction derivative argument](POLAR_STABLE.md#1-a-direction-in-the-axis-plane)
therefore applies. To detail the size bounds, on (4) we have
\(0<g<.334,\ .249<P_i<.446\).
On the \(h_i\)-interval of radius \(10^{-10}\) at fixed axis log
volume \(\mathcal U_i\), the formula
\(\lambda=K/(2gP_i)-2(1-g)(P_i-g)\) gives \(\lambda_{h_i}>1/2\).
Indeed \(g=e^{\mathcal U_i/2+h_i}, P_i=e^{-2h_i}\), so the
derivative equals
\(K/(2gP_i)+2g(P_i-g)+2(1-g)(2P_i+g)\).
The first and second partials are bounded by 100 since \(K/(2gP_i)\)
is below 2 throughout this segment.
Hence \(|h_i-h_{\rm aff}|\le2|\lambda|\). Along fixed \(c\),
the \(h_i\) derivative with respect to \(\mathcal U_i\) is
\(h'_{\rm aff}+c\). Thus \(g_c\ge g/5\) and
\(|\lambda_c|\le10^5|\lambda|\), where subscript \(c\) denotes
differentiation in \(\mathcal U_i\) at fixed \(c\). For the latter
subtract the zero derivative along the affine graph and use
\(|h'_{\rm aff}|\le1/4,\ |c|\le2|\lambda|/a\).

Consequently \(v_c+3ag_c=-(N g_c+2gP_i\lambda_c)/\mathcal F_v
<-10^{-5}a\). Normalize by \(\delta v+3a\delta g=a^2\). Then
\[
 |\delta\lambda|\le10^{10}|\lambda|,\qquad
 \eta=\delta g/a=-\frac{a^2\mathcal F_v+2gP_i\delta\lambda}{a N},
 \qquad |\eta|<70.                                              \tag{5}
\]

### A bound on the perturbed scalar mode

Use \(w=ax,\ z_0=1-w,\ w_*=255/256,\ D=aQ\), and now use
\(Y=G_{xx},\ W=G_{xxx}/G\) **including** the factor \(\lambda\).
Let \(H_j\) denote the \(j\)-fold integral of \(Y\) from zero
in \(w\). With \(b=(g-(1-2m))/a,\ u=(v-a^2)/a^2\), the
[recentered formulas](SMALL_MODE.md#1-the-axis-and-the-reference-polynomial)
are
\[
 \begin{aligned}
 G&=m+a(-z_0+b+uw)+H_2/a^2,& G_x&=a^2(1+u)+H_1/a,\\
 D&=w(z_0^2+3bw+uw^2)+6H_4/a^3,&
 D_w&=z_0(3z_0-2)+6bw+3uw^2+6H_3/a^3,\\
 Y_w&=GW/a,& DW_w&=-10Y-3D_wW .
 \end{aligned}                                                  \tag{6}
\]
We have \(\delta b=\eta,\ \delta u=1-3\eta\).
Bootstrap \(|Y|,|\delta Y|\le2\cdot10^{-17}\) through \(w_*\).
All four integrals and their variations are bounded by
\(2\cdot10^{-17}w^j/j!\). Substitution gives
\[
 \begin{gathered}
 .99a<G_w<1.01a,\quad .99wz_0^2<D<1.01wz_0^2\quad(w>0),\qquad
 |D_w-z_0(3z_0-2)|<2\cdot10^{-7},\\
 |\delta G|,\ |\delta G_w|<500,\quad
 |\delta D|\le500w^2,\quad |\delta D_w|\le2000w .
 \end{gathered}
\]
For \(w\le.001\), the identity \(W=-10D^{-3}\int_0^w D^2Y\)
and \(|\delta D/D|\le1\) give
\[
 \|W\|_\infty\le4\|Y\|_\infty,\qquad
 \|\delta W\|_\infty\le4(\|\delta Y\|_\infty+5\|Y\|_\infty).
\]
Integrate \(Y_w\) and its variation using \(G<1,\ .004/a<.52\)
to obtain \(|Y|\le3|\lambda|,\ |\delta Y|\le3\cdot10^{10}|\lambda|\).

On \([.001,w_*]\) put
\[
 S=(Y,\sqrt{DG/(10a)}\,W),\quad
 \omega=\sqrt{10G/(aD)},\qquad
 \sigma=G_w/(2G)-5D_w/(2D).
\]
Then \(S_w=(\omega S_2,-\omega S_1+\sigma S_2)\).
Here \(G>7\cdot10^{-6},\ 10^{-5}<D<1,\ |D_w|<2\).
The growth bound is
\[
 \int \sigma_+ \le \tfrac12\log(1/(7\cdot10^{-6}))
             +\tfrac52(\log(10^5)+.02),\qquad
 \exp\!\left(\int \sigma_+\right)<10^{16}.
\]
Indeed \(G\) increases. For the negative part of \(D_w/D\),
integrate \(-D_w/D\) on \(w>1/3\), paying at most
\(2\cdot10^{-7}/10^{-5}\) for departures from the reference sign.

For the variation, keep the cancellation
\(\delta D=w^3+3\eta w^2z_0+6\delta H_4/a^3\). Thus
\[
 |\delta D/D|\le(1.01+210z_0)/(.99z_0^2)<1.3\cdot10^5,\qquad
 |\delta G/G|<3\cdot10^5
\]
using \(|\delta G|\le282a,\ G\ge.99aw\).
The integral of \(\omega\) is at most
\(37\int_0^{w_*}dw/(\sqrt w(1-w))<260\).
The integrals of \(G_w/G\) and \(|D_w|/D\) are below 12 and
30 respectively by the preceding growth calculation, using
\(D(w_*)<D(.001)\). Furthermore
\[
 \int |\delta G_w|/G\le220\log(1000)<1600,\qquad
 \int |\delta D_w|/D\le(2000/.99)\int_0^{w_*} z_0^{-2}dw<520000 ,
\]
since \(|\delta G_w|<212a\).
Differentiating the formulas for \(\omega,\sigma\) and substituting
these integral bounds gives \(\int(|\delta\omega|+|\delta\sigma|)<10^8\).

At \(w=.001\) the bounds on \(Y,W\) and their variations give
\(|S|\le100|\lambda|,\ |\delta S|\le10^{12}|\lambda|\).
For the varying weight use
\(\delta\log\sqrt{DG/(10a)}=(\delta D/D+\delta G/G)/2\).
Multiply both norm inequalities by \(\exp(-\int\sigma_+)\).
This bounds the weighted norm of \(S\) by \(100|\lambda|\)
and leaves an extra source in the variation bounded in weighted
norm by \((|\delta\omega|+|\delta\sigma|)100|\lambda|\). Thus
\[
 |S|\le10^{18}|\lambda|,\qquad
 |\delta S|\le10^{16}(10^{12}+100\cdot10^8)|\lambda| .
\]
This closes the bootstrap. At \(w_*\) undoing the weight gives
\(|W|<10^{-20},\ |\delta W|<10^{-12}\) since \(G>.33\) there.
In (6) the four integrals contribute errors below \(10^{-16}\)
in value and \(10^{-10}\) in variation, using
\(|Y|\le10^{-27},\ |\delta Y|\le2\cdot10^{-17}\).

### Conversion at the cut

For clarity use subscript \(\mathrm c\) for canonical variables.
Write \(t_*=\sqrt D,\ R=D_w/(2t_*),\ H=t_*G_x/(aG)\) and
\[
 \begin{aligned}
 B&=DY/(a^2G),\qquad C=(4R-H)B+D^{3/2}W/a^3,\\
 L&=2-2G+a(B+2RH-H^2),\qquad p=((L+2)H+aC)/(aL).
 \end{aligned}
\]
These are the [physical identities](D_TRANSFER.md#interval-propagation-and-replay)
with \(p\) equal to half the variable in that transfer.
Set \(\alpha=3m/(4-2m),\ \beta=\alpha^2/6+1/8,\ \rho=.5-\alpha/3\).
The [canonical change](ADS_CANONICAL.md#1-coordinates-and-criterion) gives
\[
 \begin{aligned}
 U&=(3\log(G/m)+\log(L/(2-2m)))/a,& E&=\log(G/m)/a-\rho U,\\
 h_*&=\exp(a(\beta U-\alpha E)),& e_1&=H-\rho ap,\\
 Z&=h_*e_1/\sqrt a,\quad p_{\rm c}=h_*p,&
 R_{\rm c}&=h_*(R+\alpha e_1-\beta ap).
 \end{aligned}
\]
Differentiate these formulas along (5), (6). For precision use
\(\delta D=w^3+3\eta w^2(1-w)+6\delta H_4/a^3\).
The interval calculation verifies (2), (3), using
\(H_{\rm c}^2\le6-8m\) in the angular norm. At fixed \(w\)
the change in the time of the cut adds only a tangent flow vector.
This proves the assertion under (4).

## 3. Locating a stable shot with small mode

Assume \(g\le3/5,\ |\lambda|\le\epsilon=10^{-45}\).
The [jet inequalities](SMALL_DIRECTION.md#1-a-small-mode-controls-the-initial-slope)
give \(v\ge-\epsilon,\ P_i\le16/3\).
Since \(\mathcal F(g,0,0)=k(g)\) and
\(\mathcal F_v(g,v,0)=4g(1-g)(2P_i-g)\) is nonnegative for
\(v\ge0,\ g\le3/5\), we have
\[
                          k(g)\le K+30\epsilon.                \tag{7}
\]
Here the possible negative interval of \(v\) has length at most
\(\epsilon\), and the \(\lambda\) term is \(2gP_i\lambda\).

Put \(f(t)=2t^3(1-t)\). The volume inequality implies
\(f(g)\le f(m)e^{-2a}+\epsilon\le f(m)(1-a)+\epsilon\).
If \(g\ge1/3\), monotonicity and \(f'<2\) up to \(3/5\)
give \(m-g>.02a\) since \(f(m)\ge4/81\). But
\[
 -k'(t)=C(t)(3t-1),\qquad C(t)=8t^2(1-t)(3-4t)\ge.44
                   \quad(1/3\le t\le1/2).
\]
Integration gives \(k(g)-K\ge.44(a/2)(m-g)\), contradicting (7).
Thus \(r=(1-3g)/2>0\). In fact \(r>a/5\). Otherwise
\(g\ge.26\), and \(C(t)\le2\) between \(g\) and \(1/3\) gives
\[
 k(1/3)-k(g)\le2(2r)^2/6<.44a^2/6\le k(1/3)-K
\]
with a gap of at least \(.12a^2/6\), again contradicting (7).

### A polynomial comparison up to the possible minimum

Use
\[
 X=1/r<650,\qquad \theta=10^{-10},\qquad
 \widehat G=g+vx,\qquad
 \widehat Q=x(1-2rx+vx^2).
\]
Stop at \(X\) or the first \(Q=\theta\) after \(x=.1\).
The point of stopping this early is that the integration kernels
vanish at the endpoint. These kernels offset the growth of the
mode near a small \(Q\).

Use \(Y=G_{xx}/\lambda,\ W=G_{xxx}/(G\lambda)\) in the coordinate
\(x\). The affine exclusion ensures \(\lambda\ne0\).
On \([0,.1]\) the same integral formula as before gives
\(.3\le Y\le1,\ |W|\le7\) using \(.9x\le Q\le1.2x\).
First, either \(g\ge.001\) or \(v\ge.01\). Indeed, on \([0,.95]\)
put \(\widetilde E=Y^2+QW^2/10\), with initial value one.
The equations give
\[
 (\log\widetilde E)_x\le \sqrt{10/Q}+5(Q_x)_-/Q.
\]
Use \(Q\ge x(1-x),\ Q_x\ge1-2x\). Integration gives
\(\log\widetilde E\le\sqrt{10}\pi+5\log(.25/.0475)<20\).
Thus \(|G_{xx}|<3\cdot10^4\epsilon\) there. If both axis bounds
failed, integrating \(Q_{xx}=6G-2\) would give
\(Q(.95)<.061,\ Q_x(.95)<-.85\) from the reference polynomial.
This violates \(Q_x\ge-\sqrt{8Q}\). The latter follows from
\((Q_x/(2\sqrt Q))_s=3G-1-(Q_x/(2\sqrt Q))^2\) in proper time,
\(G<1\) and future regularity.

Bootstrap up to the stopping point with
\[
 \begin{aligned}
 |G_x-v|&\le10^{-9},& |G-\widehat G|&\le10^{-14},\\
 |Q_x-\widehat Q_x|&\le10^{-16},& |Q-\widehat Q|&\le10^{-12}.
 \end{aligned}                                                   \tag{8}
\]
In particular \(G\ge.0009\) for \(x\ge.1\) by the alternatives
above and \(v\ge-\epsilon\). As in the
[small-direction argument](SMALL_DIRECTION.md), with
\(E=Y^2+QGW^2/10\) we have \(E(.1)<10\) and
\[
             (\log E)_x\le(G_x)_+/G+5(Q_x)_-/Q .
\]
The first integral is at most \(\log(1/.0009)+.001\) by
\(G_x\ge-\epsilon-10^{-9}\).
For each \(y\) between \(.1\) and the stop, estimate the second
integral up to \(y\). Integrate \(-Q_x/Q\) where
\(\widehat Q_x<0\), paying an error at most
\(650\cdot10^{-16}/\theta<.001\) before multiplication by 5.
The reference derivative is negative on at most one interval
and there \(3vx^2<4rx-1\), hence \(\widehat Q\le x\).
Thus \(Q\le651\) at its start.

If the negative interval has ended at a point \(t<y\), this
second root of \(1-4rt+3vt^2=0\) satisfies \(rt\ge1/2\)
by the nonnegative derivative there. We have \(v\ge r^2\), because
\((4rt-1)/(3r^2t^2)\ge1\) on \(1/2\le rt\le1\).
Writing \(\widehat Q=x((1-rx)^2+(v-r^2)x^2)\), we have
\(\widehat Q(y)\le(y/t)^3\widehat Q(t)\). In particular
\(Q(y)\le9 Q(t)\). If the interval runs to \(y\), the endpoint
denominator is simply \(Q(y)\).

Combining these estimates, including the case of no negative
interval, gives
\[
 |Y(y)|\le200+4\cdot10^{11}Q(y)^{-5/2}.
\]
Indeed \(\sqrt{10/.0009}\exp(.003)(9\cdot651)^{5/2}<4\cdot10^{11}\).

### Using the integration kernel

For \(.1\le y\le x\) up to the stop, positivity of
\(\widehat Q(x)\) implies
\[
 \widehat Q(y)\ge y\left((1-y/x)^2+
                    2(1-rx)(y/x)(1-y/x)\right)
               \ge y(1-y/x)^2 .
\]
Consequently \(Q(y)\ge.024\) on \([.1,x/2]\). On the remaining
part \(y\ge\max(.1,x/2)\), average \(Q(y)\ge\theta\) and
\(Q(y)\ge(x-y)^2/(2x)-10^{-12}\) to get
\(Q(y)\ge.4(\theta+(x-y)^2/(2x))\). For \(0\le j\le3\) this gives
\[
 \int_{.1}^x\frac{(x-y)^j}{Q(y)^{5/2}}dy
 \le\frac{12000\cdot650^{j+1}}{j+1}
     +10(1300\theta)^{(j+1)/2}\theta^{-5/2}.
\]
For the second term use \(\int_0^\infty u^j(1+u^2)^{-5/2}du\le1\),
by \(u=\tan t\).
Multiplying this estimate by \(4\cdot10^{11}\epsilon\), and adding
\(200\epsilon X^{j+1}/(j+1)\), bounds the integrals of
\((x-y)^j|G_{xx}|\) over \([0,x]\), including \([0,.1]\).
The four bounds in order are \(2\cdot10^{-11},6\cdot10^{-15},
2\cdot10^{-18},3\cdot10^{-19}\).
Integrating \(Q_{xx}=6G-2\) and \(G_{xx}\), the errors in
\(G_x,G,Q_x,Q\) are bounded by these numbers times \(1,1,3,1\)
respectively. This closes (8).

### Localization at the stopping point

In either stopping case we claim \(|v-r^2|\le5\theta r^2\).

If the first cut \(Q=\theta\) occurs, then \(x>.9\) by \(Q\ge x-x^2\)
and \(-\sqrt{8\theta}\le Q_x\le0\). Thus for \(H=\widehat Q/x\),
\[
 |H|<1.2\theta,\quad |\widehat Q_x|<3\sqrt\theta,\quad
 vx^2=1+\widehat Q_x-2H,\quad 2rx=1+vx^2-H .
\]
In particular \(|rx-1|<3\sqrt\theta\). The identity
\[
 v-r^2=vH-\frac{(\widehat Q_x-H)^2}{4x^2}
\]
gives \(|v-r^2|<4\theta/x^2<5\theta r^2\).

Otherwise at \(X=1/r\), (8) and \(Q\ge\theta\) imply
\(v=r^2(1+\xi)\) with \(\xi>0\). Suppose \(\xi>5\theta\).
Put \(s=(1-g)/2=(1+r)/3\).
Monotonicity in slope gives
\(K\ge\mathcal F(g,r^2,0)-7\epsilon=k(s)-7\epsilon\),
so \(s\ge m-10^{-40}\) by the derivative bound following (7).
We have
\[
  \widehat G=s+\xi r,\quad \widehat Q=\xi/r,\quad
  \widehat Q_x=3\xi,\qquad G>m
\]
since \(\xi r>7\cdot10^{-13}\).
For the [physical field identity](SMALL_MODE.md),
\[
 L=2-2G+J_*/G,\qquad
 J_*=Q_xG_x+Q(G_{xx}-G_x^2/G),
\]
the estimates give \(J_*>1.8\xi v\).
Indeed
\[
 Q_x>2.99\xi,\quad Q<1.01\xi/r,\quad
 .999v<G_x<1.001v,\quad v/(rG)<1.001,
\]
using \(v>2\cdot10^{-6}\) and \(v/r=\widehat G-g\).
Also \(Q|G_{xx}|<5\cdot10^{-19}\) by the preceding \(Y\) estimate
with \(\theta\le Q\le X+2X^2\), whereas \(\xi v>10^{-15}\).

If \(G\le.75\), monotonicity gives \(G^3L>f(G)>f(m)\).
If \(.75<G\le.8\), then \(G^3L>2(.75)^3(.2)>1/8\).
If \(G>.8\), then
\(\xi r=\widehat G-s>.299,\ v/r=\widehat G-g>.466\), so
\(G^3L>1.8 G^2(.299)(.466)>1/8\).
All contradict \(G^3L\le f(m)\le1/8\), proving the claim.

Set \(s=(1-g)/2=(1+r)/3\). We have \(\mathcal F(g,r^2,0)=k(s)\).
On the short intervening segment \(P_i\le.46\) since at slope
\(r^2\) it equals \((1-s)^2\). Thus \(|\mathcal F_v(g,\cdot,0)|\le4g\)
and
\[
 .22(a+r)|s-m|\le |k(s)-k(m)|\le20g\theta r^2+g\epsilon .
\]
This gives \(|g-(1-2m)|=2|s-m|<70\theta r\), using \(g<1/3\).
Since \(2|r-a|=3|g-(1-2m)|\), we obtain
\(|g-(1-2m)|<80\theta a,\ |v-a^2|<250\theta a^2\).
These bounds imply (4), proving the small-mode exclusion.

## 4. Consequences and replay

If \(g>3/5\), then \(P_i\le1/(8g^2)\) by volume. Hence
\(g-P_i>.25\). The positive jet \(D_i=K/(2gP_i)\)
satisfies \(0<D_i=\lambda+2(1-g)(P_i-g)<\lambda\) and
\(1-g<2\lambda\). The initial bound \(Y>0\) through \(x=.1\)
gives \(v<10(1-g)\) by \(G<1\). Thus \(P_i<12(1-g)\)
and \(K<48\lambda^2\). This proves the global mode claim.

If \(|c|V\le10^{-47}\), the affine jet at equal volume has
\(\widehat g\le m\) and the entire intervening \(h_i\) segment
has \(g<.6,\ P_i<5.34,\ K/(2gP_i)<49\) by the axis bounds and
their exponential scalings. The derivative in §2 has magnitude
below 100. Starting from the affine jet, this gives
\(|\lambda|\le10^{-45}\), proving (1). For the stated full count
use \(V\le2\log(80/K)\) by the
[search bound](PROJECTED_STRIP.md#4-explicit-search-domain-at-the-remaining-levels).
At fixed \(K\) the projection is proper over compact nonzero
direction intervals. Its multiplicity near zero is one on each
sign by the [pole graphs](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole).
The [continuation argument](SMALL_DIRECTION.md#4-counting-the-whole-direction)
keeps the multiplicity one throughout the claimed range.

Run the two interval calculations with

~~~sh
python3 -B all_mode.py
~~~

The [driver](all_mode.py) checks numerical margins in the two
continuation arguments by exact rational arithmetic and pins the
inputs by SHA-256. It uses the
[axis arithmetic](d_next_axis.cpp) for (4)–(6) and the conversion at
\(w_*\). There are 21,508 consecutive bins of width \(2^{-17}\).
The value and variation errors in (6), including the unnormalized
\(Y,W\), are enlarged to \(10^{-16},10^{-10}\), respectively.
For \(|x|<.02\) use the series for
\(\log(1+x)=2\operatorname{atanh}(x/(2+x))\) through degree 7
in the transformed argument, with error \(10^{-17}\), and for
\(e^x\) through degree 8 with error \(10^{-18}\). These dominate
the geometric and Taylor remainders. Use the exact derivative
formulas for the variations.

For §1 the driver reuses the [canonical checker](all_cone.cpp)
and its [interval primitives](mid_cone.cpp). The state bounds
use 80 bins in \(d\), 16 in \(M\) and 32 in \(E\). The cone
cover passed with 1,807,009 leaves and 3,613,954 cells. Both
calculations assume IEEE binary64 round-to-nearest with correctly
rounded basic operations and square roots, following the rounding
arguments of [the axis transfer](D_TRANSFER.md#interval-propagation-and-replay)
and [the canonical proof](ALL_CONE.md#3-replay).
