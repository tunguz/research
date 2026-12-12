# The sharp angular bound at fixed endpoint slopes

Use \([-1,1]\) and uniform averages. For any regular AdS profile put
\[
 m=\langle G\rangle,\qquad a=3\langle xG\rangle,\qquad
 K_{\rm hom}(m)=8m^3(1-m)^2(1-2m).
\]
These two numbers are equivalent to specifying the two inward
slopes of \(Q\), since \(Q''=6G-2\) and \(Q(\pm1)=0\) give
\[
          \alpha=2(1-3m+a),\qquad \beta=2(1-3m-a).
\]
The [spectral slope bounds](ADS_PENCIL.md) give \(|a|<m\), and
positive slopes give \(3m+|a|<1\). In particular
\(G_0=m+ax,\ Q_0=(1-x^2)(1-3m-a x)\) is a regular affine profile
with these slopes.

**Theorem.** At the prescribed slopes,
\[
 \boxed{\displaystyle
 K\le K_{\rm aff}(m,a)=8m(m^2-a^2)(1-2m)((1-m)^2-a^2).} \tag{1}
\]
Equality holds exactly for the affine profile. At every regular
affine resonance the gap \(K_{\rm aff}-K\) on the additional
solution sheet has a strictly positive transverse quadratic
coefficient. Thus in the full slope and angular variables every
additional sheet enters the strict side of the bound with quadratic
contact. At fixed \(K\), every non-affine profile has both inward
slopes strictly smaller than those of the affine profile with the
same slope difference.

The proof uses a cubic polynomial whose coefficients describe a
curve of constant equi-affine speed. Both endpoint positions and
the directions of its first two derivatives, in the sense of
osculating flags, are prescribed by the slopes. A change to a
monotone coordinate converts the extremal problem into two
integral inequalities with exact nonnegative remainders. The
[symbolic checks](verify_ads_angular.py) cover the algebra.

## 1. The six fixed integrals

If \(a=0\), (1) is the
[homogeneous mean bound](MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
with its equality case. For \(a\ne0\), reflect if necessary so
\(a>0\). Write \(L=P/G,\ J=K/(GP^2)\). Use the polynomials
\(u,u_1,u_2\) of [the cubic pencil](ADS_PENCIL.md#2-the-cubic-pencil-and-its-roots).
They are monic of degrees \(3,2,1\) respectively in the auxiliary
variable \(\lambda\), with equations
\[
          u'=6G u_1,\qquad u_1'=L u_2,\qquad u_2'=J. \tag{2}
\]
The values of all three polynomials at both ends are fixed by
the slopes. The pencil note uses left position 0, which merely
translates \(\lambda\) by a constant when applied to this interval.
For clarity these polynomial facts can be used directly. Put
\[
 \begin{aligned}
 A&=Q(\log G)',\qquad d=Q(\log(GP))',\qquad R=Q',\\
 H_1&=(4R+2x)/3-A,\qquad H_2=(R+2x)/3+A-d,\\
 H_3&=(-2R+2x)/3+d .
 \end{aligned}
\]
Then \(u_2=\lambda+H_3,\ u_1=(\lambda+H_2)u_2-QJ\),
and \(u=(\lambda+H_1)u_1-QLu_2\). Differentiation gives (2)
by the log equations. At each end \(Q=A=d=0\).
In the basis of descending powers, the determinant of the
coefficient rows \(u,u',u'',u'''\) is
\((6G)^3 L^2 J=216 K\).

Put
\[
 l=m-a,\qquad r=m+a,\qquad c=lr(1-l-r),\qquad z=m+ax .
\]
Direct reconstruction at the affine reference gives
\[
 P_0=z+c/z,\qquad L_0=(z^2+c)/z^2,\qquad
 J_0=K_{\rm aff} z/(z^2+c)^2 .
\]
For both the actual and affine profiles, take the increasing
independent variable
\[
     t=l-c/l+a\int_{-1}^x L(\xi)\,d\xi .
\]
The range is the same fixed interval \([t_-,t_+]\) for both,
since \(\langle L\rangle=2(1-m)\). In the affine case
\(t=z-c/z\), so \(t_+=r-c/r\). On this interval set
\[
                 p=6G/L,\qquad q=J/L .
\]
Equations (2) become
\[
 \partial_t u=p u_1/a,\quad
 \partial_t u_1=u_2/a,\quad \partial_t u_2=q/a.
\]

The following six quantities, all integrated over this \(t\)
interval, agree with their affine values:
\[
 \int 1,\quad \int q,\quad \int t q,\quad
 \int p,\quad \int t p,\quad
 \int p(t)\int_{t_-}^t(t-s)q(s)\,ds\,dt . \tag{3}
\]
Indeed the first is the interval length and the second follows
from \(u_2\) at the ends. Next, writing \(u_{i,-}=u_i(t_-)\),
\[
 u_1(t)=u_{1,-}+\frac{t-t_-}{a}u_{2,-}
           +\frac1{a^2}\int_{t_-}^t(t-s)q(s)\,ds .
\]
Evaluation at \(t_+\) gives the third equality. Finally integrate
\(p u_1/a\) and compare the coefficients in the fixed polynomial
basis \(u_{1,-},u_{2,-},1\), which is independent since its
degrees are \(2,1,0\). This proves the last three equalities.

## 2. Maximizing the affine length

In the common coordinate \(t\), the reference densities are
\[
 p_0=\frac{6z^3}{z^2+c},\qquad
 q_0=\frac{K_{\rm aff}z^3}{(z^2+c)^3},\qquad t=z-c/z .
\]
Use the auxiliary positive function \(H_0(t)=1/z\). Then
\[
          H_0'=-\frac1{z^2+c},\qquad
          H_0''=\frac{2q_0}{K_{\rm aff}},
\]
where now derivatives are in \(t\). For the given profile define
\(H\) by
\[
 H''=\frac{2q}{K_{\rm aff}},\qquad
 (H,H')(t_-)=(H_0,H_0')(t_-).
\]
By the two moments of \(q\) in (3), \(H,H'\) agree with \(H_0,H_0'\)
also at \(t_+\). Since \(H''>0\) and \(H'(t_+)<0\), \(H\) is
strictly decreasing and strictly positive throughout. The last
three moments in (3) now give
\[
             S=\int pH\,dt=\int p_0 H_0\,dt>0. \tag{4}
\]

Write \(\mathcal L=\int p^{1/2}q^{1/6}\,dt\).
Since \(G^3 L^2 J=K\), this satisfies
\[
 \mathcal L=2a\sqrt6\,K^{1/6},\qquad
 \mathcal L^2\le S I,\qquad I=\int\frac{q^{1/3}}{H}\,dt , \tag{5}
\]
by Cauchy–Schwarz applied to \(\sqrt{pH}\) and \(q^{1/6}/\sqrt H\).
There is equality at the affine reference, since
\(p_0H_0=6z^2/(z^2+c)\) and
\(q_0^{1/3}/H_0=K_{\rm aff}^{1/3}z^2/(z^2+c)\).

Finally use \(y=H(t)\) as decreasing variable and set
\[
 D(y)=-\frac{dt}{dy}>0,\qquad y\in[1/r,1/l].
\]
We have \(H''=-D'/D^3\), with this prime taken in \(y\).
The function \(D\) has prescribed endpoint values and prescribed
integral \(t_+-t_-\), by the common endpoints and first derivatives
of \(H\). Also \(D'<0\). With \(U=-D'\) this gives
\[
 I=\left(\frac{K_{\rm aff}}2\right)^{1/3}
               \int_{1/r}^{1/l}\frac{U^{1/3}}{y}\,dy,\qquad
             \int_{1/r}^{1/l} y U\,dy=\text{fixed}. \tag{6}
\]
The last identity is integration by parts. For the affine profile,
\(t=1/y-cy\), hence \(D_0=1/y^2+c\) and \(U_0=2/y^3\).
The derivative of \(U^{1/3}/y\) in \(U\) at this reference is
exactly \(y/(3\cdot 2^{2/3})\). Strict concavity and the fixed
last moment in (6) prove \(I\le I_0\). This proves (1).

If equality holds, then \(U=U_0\). Integration with the fixed
endpoint data gives \(D=D_0\), then \(H=H_0\) and \(q=q_0\).
Equality in (5), using (4), gives \(p=p_0\). Finally
\(p^3q=216K/L^6\) fixes \(L\) in the \(t\) variable, and
\(dx/dt=1/(aL)\) recovers the original coordinate with its
prescribed first endpoint. Therefore \(G,P,Q\) are exactly their
affine values.

## 3. Exact gap and transverse nondegeneracy

For \(a>0\), (4)–(6) give the identity
\[
 \begin{aligned}
 24a^2(K_{\rm aff}^{1/3}-K^{1/3})
 &= S\left(\frac{K_{\rm aff}}2\right)^{1/3}
     \int_{1/r}^{1/l}
     \frac{U_0^{1/3}+\frac13 U_0^{-2/3}(U-U_0)-U^{1/3}}{y}\,dy\\
 &\quad+S\int_{t_-}^{t_+}
       \left(\frac{q^{1/6}}{\sqrt H}
              -\frac{\mathcal L}{S}\sqrt{pH}\right)^2dt .
 \end{aligned} \tag{7}
\]
Both integrands are nonnegative. Their second-order terms at
an affine profile give a positive transverse quadratic form.
Here is the precise argument allowing variation of \(m,a\).
Take any smooth family through that profile and at every parameter
use its current affine comparison. In all first variations below
subtract the variation of the comparison quantity. When the two
functions agree at the base parameter the first relative variation
is unaffected by the common reparameterization to a fixed interval.
All the changes of variable above are smooth diffeomorphisms on
the closed intervals, so these derivatives exist.

If the quadratic coefficient in (7) vanishes, strict negativity
of the second derivative of \(U^{1/3}\) forces \(\delta U=0\).
The same fixed-data integrations as in the equality argument
give \(\delta D=\delta H=\delta q=0\). Vanishing of the second
square to quadratic order implies \(\delta p=0\), since
\(S\) agrees identically with the reference and
\(\delta\mathcal L=0\) by stationarity in (7). Thus
\(\delta L=0\) from \(p^3 q=216K/L^6\), and recovery of \(x\)
gives \(\delta G=0\). In other words the original first variation
of \(G\) was affine. Any tangent with non-affine warp variation
therefore has strictly positive quadratic gap. The case \(a<0\)
is obtained by reflection.

## 4. The symmetric reference and the local sheets

There is another exact remainder, valid also at \(a=0\), useful
for computing the Hessian at a homogeneous reference. Set
\[
 Y=G/m,\quad s=a/m,\quad C=1+s^2/3,\quad
 E=(1-2s x+s^2)^{1/2},\quad
 w=\frac{C P}{2m(1-m)},\quad h=K/K_{\rm hom}(m).
\]
Then
\[
 h^{-1}-C^3=C^2\left\langle
 \frac{(w-1)^2(2w+1)}{Y w^2}
        +3\frac{(E Y-1)^2}{Y}\right\rangle . \tag{8}
\]
Indeed \(\langle Y\rangle=1,\ \langle xY\rangle=s/3\), so
\(\langle E^2 Y\rangle=C\). Direct integration using \(|s|<1\)
gives \(\langle E\rangle=C\), also valid by continuity at zero.
By the integrated logarithmic equations
\(\langle w/Y\rangle=C,\ \langle1/(Yw^2)\rangle=h^{-1}/C^2\).
Now use \((w-1)^2(2w+1)/w^2=w^{-2}+2w-3\) and expand.

Fix a homogeneous profile of warp value \(m_0\) and write
\[
 b=1-3m_0,\qquad P_0=2m_0(1-m_0),\qquad
 \mathcal T u=b\big((1-x^2)u'\big)'+2(1-2m_0)u .
\]
For a variation in parameter \(\sigma\), put
\[
 g_1=\left.\partial_\sigma G\right|_{0}
     =m_1+a_1x+f,\qquad
 m_1=\langle g_1\rangle,\qquad a_1=3\langle x g_1\rangle .
\]
Thus \(f\) is orthogonal to \(1,x\). Linearization of
\(P=G(Q(\log G)')'+2G(1-G)\) gives
\(\partial_\sigma P|_0=\mathcal T g_1\).
The operator preserves the orthogonal complement of \(1,x\)
by integration by parts, and
\(\mathcal T1=2(1-2m_0),\ \mathcal T x=2m_0 x\). Hence
\[
 \partial_\sigma(EY)|_0=f/m_0,\qquad
 \partial_\sigma w|_0=a_1 x/(1-m_0)+\mathcal T f/P_0 .
\]
Use these in (8). The quadratic corrections involving \(a_1\)
are exactly those in \(K_{\rm hom}/K_{\rm aff}\), since
\(3\langle x^2\rangle=1\). It follows that
\[
 \frac{K_{\rm aff}-K}{K_{\rm hom}(m_0)}
 =3\sigma^2\left\langle\frac{f^2}{m_0^2}
                +\frac{(\mathcal T f)^2}{P_0^2}\right\rangle
          +o(\sigma^2). \tag{9}
\]
This completes positivity of the quadratic gap for every
non-affine warp tangent to any regular affine profile.

In the [locally complete analytic sheet](BIFURCATION.md) at a
resonance use coordinates \((\tau,\epsilon)\) with
\(\epsilon=W(-1)\) and the affine attachments \(\epsilon=0\).
The gap \(K_{\rm aff}-K\) is analytic on this sheet. Its
nonnegativity and vanishing at the attachments imply analytic
divisibility by \(\epsilon^2\). The quotient is strictly positive
at each attachment by (7) or (9), since
\(\partial_\epsilon G'''(-1)=G(-1)\ne0\) there. Hence
\(K_{\rm aff}-K=\epsilon^2 H_*\) with \(H_*>0\) analytic near
each attachment.

## 5. Consequences for the slope projection

At fixed \(a\), \(K_{\rm aff}(m,a)\) increases strictly on its
admissible interval. Indeed \(K_{\rm hom}(m)\) is strictly
increasing and the logarithmic derivative in \(m\) of the two
remaining factors is
\[
 2a^2\left[\frac1{m(m^2-a^2)}
        -\frac1{(1-m)((1-m)^2-a^2)}\right]\ge0 .
\]
At \(m=|a|\) the affine value tends to zero. Thus at prescribed
\(K>0\) and \(a\) realized by a profile there is a unique
affine profile with that \(K,a\), of mean \(m_*(K,a)\le m\).
A non-affine profile satisfies strict inequality, so both of
its slopes are strictly smaller than those of this affine profile.

The allowable ordered slope pairs at fixed \(K\) therefore lie
in the superlevel set \(K_{\rm aff}\ge K\) in the positive slope
chamber, with equality only on the affine arc. This superlevel
set is convex since the logarithm of the product in (1) is a
sum of logs of positive affine factors in \(m,a\), and \((m,a)\)
depend affinely on the two slopes. The logarithm is strictly
concave because the linear parts of those factors span the
two-dimensional dual space. For fixed \(K\) at a transverse
resonance the additional curve has exactly quadratic contact
in its intrinsic amplitude with this boundary by section 4.
The conclusion restricts possible other components to the strict
interior. It does not by itself exclude them.
