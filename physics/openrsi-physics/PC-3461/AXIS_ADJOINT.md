# A regular equation for the volume during axis initialization

Work in the [scalar axis chart](FLOOR.md#2-a-polynomial-flow-from-the-first-cut)
with unit inward slope and \((g,P,D)=(G(0),P_i,D_i)\).
Use \(x\) for inward distance in this chart and primes for its
derivatives. Write
\[
 F=G',\qquad Y=G'',\qquad W=G'''/G,\qquad
 L=P(x)/G,\qquad B(x)=G^3L,\qquad K=2gPD .
\]
Here \(P\) without an argument always means the axis value.
This note derives a regular way to compute the initial state and its
fixed-direction variation even as two axis jets vanish. In particular
it avoids cancellation of the two terms in \(L=2(1-G)+(QF/G)'\)
when \(L\) is small. This is an initialization result. It does not
exclude stationary points or certify continuation past a vertex.

## 1. The adjoint equation

Set \(b=B/G=G^2L\). The following identities hold wherever the scalar
equations hold, with analytic continuation through the regular axis.
\[
 \begin{aligned}
 b&=2G^2(1-G)+Q(GY-F^2)+Q'GF,\\
 b'&=2GF+2Q'GY+Q(G^2W-FY),\\
 G b''-F b'+Y b&=0,\qquad b'''=-Wb.                         \tag{1}
 \end{aligned}
\]
Indeed the first identity is the [volume formula](FLOOR.md#3-three-tests-at-interior-cuts).
Differentiate using
\(Q''=6G-2,\ Y'=GW,\ QW'=-3Q'W-10Y\).
This gives the second line and the first identity of the last line.
Differentiating the latter gives \(G(b'''+Wb)=0\). On a positive
shot \(G>0\), and the linear equation for \(b\) itself has regular
coefficients on the axis. Equivalently it is the formal adjoint
of \(G'''=WG\) with the same given \(W\).

Use \(Q(0)=0,\ Q'(0)=1,\ F(0)=P-2g(1-g)\) and
\(Y(0)=D-2(1-g)(P-g)\). In factored form (1) gives
\[
 \begin{aligned}
 b(0)&=gP,\\
 b'(0)&=2[(2g-1)gP+gD],\\
 b''(0)&=PD-4(1-g)gD+2[P+(1-g)(1-4g)]gP.                 \tag{2}
 \end{aligned}
\]
The last line follows also by substituting the first two into
\(g b''(0)=F(0)b'(0)-Y(0)b(0)\) before cancelling \(g\).

For any positive scale \(r\) constant in \(x\), put
\[
        a=b/r,\qquad (u,v,w)=(gP,gD,PD)/r,\qquad k=gPD/r^2 .
\]
Then \(a'''=-Wa\), with the three data in (2) obtained by replacing
\(gP,gD,PD\) by \(u,v,w\), respectively. For \(G>0,\ a>0\) the
proper-time state at a positive cut is
\[
 \begin{aligned}
 C&=\sqrt{Q/2},& R&=Q'/(4C),& L&=ra/G^2,& J&=2kG/a^2,\\
 p&=C(F/G+a'/a), &&& H&=C(a'/a-2F/G).                     \tag{3}
 \end{aligned}
\]
These are the [physical variables](MIDDLE_FLOW.md#2-what-is-propagated)
with \(dx/dT=C\), since \(B=rGa\) and \(J=K/(G^3L^2)\).
No quotient in (3) divides by \(r\) or \(L\).

## 2. Two vertex charts

Let \(\lambda\in[0,1]\) denote the share of the small sum contributed
by \(g\). The table gives formulas for all required scaled inputs.

| Jets tending to zero | \(r\) | \(g\) | Second jet | \(u\) | \(v\) | \(w\) | \(k\) |
|---|---|---|---|---|---|---|---|
| \(g,P\) | \(g+P\) | \(r\lambda\) | \(P=r(1-\lambda)\) | \(r\lambda(1-\lambda)\) | \(\lambda D\) | \((1-\lambda)D\) | \(\lambda(1-\lambda)D\) |
| \(g,D\) | \(g+D\) | \(r\lambda\) | \(D=r(1-\lambda)\) | \(\lambda P\) | \(r\lambda(1-\lambda)\) | \((1-\lambda)P\) | \(\lambda(1-\lambda)P\) |

Thus at \(r=0\), for fixed positive remaining jet, the scalar
initialization and the linear equation for \(a\) have analytic
extensions in the variables \(r,\lambda\) and the remaining jet.
At a cut where \(Q,G,a\) stay positive, (3) has the same property.
At \(r=0\) the formulas are understood by continuation from \(r>0\).
For example \(J\) need not tend to zero even though \(K\) does.

A symmetric alternative on the positive octant is
\(\rho=gP+gD+PD,\ r=\rho\). Then \(u+v+w=1\) and
\[
                    k=uv/g=uw/P=vw/D .
\]
Use the quotient whose denominator stays away from zero. In the two
charts above \(\rho/r\) is the remaining jet plus \(r\lambda(1-\lambda)\).
Thus results about \(b/\rho\) convert directly to either chart.

## 3. A uniform lower bound at a positive cut

For a stable shot in the domain of [the jet bounds](VOLUME_CUT.md)
we have \(0<g<1,\ 0<P<11/4,\ 0<D<4\).
For this section let \(r=\rho\), and write
\[
 Z(x)=u+2xv+x^2w/2,\qquad
 T(x)=a(0)+xa'(0)+x^2a''(0)/2 .
\]
For every \(0<x\le1/4\),
\[
           Z(x)/4\ \le\ a(x)\ \le\ 2Z(x).                     \tag{4}
\]
For \(0<x\le1/8\) the factors improve to \(7/10\) and \(3/2\).
In particular \(Z(x)\ge x^2/2\). On either vertex chart at
\(x=1/8\) one gets \(b/r\ge7M/1280\) where \(M\) is the remaining
jet. The bound applies to the true stable subset, without requiring
positivity on every nonphysical point of an enclosing rectangle.

To prove this, use \(0<h\le1/4\) and
\(-9/16\le(1-g)(1-4g)\le1\) in (2). For \(0\le x\le h\),
\[
 \begin{aligned}
 T(x)&=u[1+2(2g-1)x+(P+(1-g)(1-4g))x^2]
                 +2xv[1-(1-g)x]+x^2w/2,\\
 l_h Z(x)&\le T(x)\le H_h Z(x),\\
 l_h&=1-2h-h^2,\qquad H_h=1+2h+15h^2/4 .
 \end{aligned}
\]
The [normalized scalar estimate](TAIL_FACES.md#1-the-finite-domain)
gives \(|W(x)|\le(10/3+10h)|Y(0)|\). It also applies when
\(Y(0)=0\) since then \(W=0\). The jet bounds yield
\(-11/2\le Y(0)\le4+1/2\).
By (1),
\[
     a(x)=T(x)-\tfrac12\int_0^x(x-y)^2 W(y)a(y)\,dy .
\]
Put \(\theta=(10/3+10h)(11/2)h^3/6<1\).
The maximum of \(|a|\) through \(x\) is at most
\(H_h Z(x)/(1-\theta)\), since \(Z\) increases.
Thus \(a(x)\ge[l_h-\theta H_h/(1-\theta)]Z(x)\).
Taking \(h=1/4,1/8\) gives the asserted bounds.

The other denominators at the same cuts also have direct bounds
\[
 Q(x)\ge x(1-x),\quad
 G(x)\ge(1-2x)g+(x-x^2)P+x^2 D/3
                   \qquad (0<x\le1/4).
\]
Indeed \(Q''\ge-2\). In the same normalized scalar comparison
\(Y=Y(0)\widetilde Y\), where
\(1-10x/3-5x^2\le\widetilde Y\le1\) on the interval. Thus
\(G=g+xF(0)+c_x Y(0)\), where
\[
 x^2/3\le x^2(1/2-5x/9-5x^2/12)\le c_x\le x^2/2 .
\]
Substitute the axis data and bound the positive and negative
terms separately. If \(Y(0)=0\), the choice of \(c_x\) is immaterial.
In particular \(G(x)\ge x^2 M/3\) in both vertex charts. For a
sequence of stable shots approaching either vertex with the
remaining jet bounded away from zero, all denominators in (3)
therefore have uniform positive margins at any fixed such cut.

## 4. Fixed-direction variation

Use a dot for variation at \(\dot U=1,\dot K=\dot c=0\), where
\(U=\log B(0)\). The [fixed-direction formulas](NEGATIVE_JETS.md#3-direction-and-coordinate-change)
give
\[
 \sigma=\chi+c,\qquad
 \dot g=g\sigma,\qquad \dot P=P(1-2\sigma),\qquad
 \dot D=D(\sigma-1).
\]
In a vertex chart take \(s=1-2\sigma\) for the first row and
\(s=\sigma-1\) for the second. Then
\[
 \dot r=r[\lambda\sigma+(1-\lambda)s],\qquad
 \dot\lambda=\lambda(1-\lambda)(\sigma-s).
\]
In either row use the unaltered rate for the remaining jet. The
scaled input derivatives follow by differentiating the polynomial
table. For the symmetric normalization instead use
\[
 \begin{aligned}
 \mu&=(1-\sigma)u+(2\sigma-1)v-\sigma w,\qquad \dot\rho=\mu\rho,\\
 \dot u&=(1-\sigma-\mu)u,\qquad
 \dot v=(2\sigma-1-\mu)v,\qquad
 \dot w=(-\sigma-\mu)w,\qquad \dot k=-2\mu k.
 \end{aligned}
\]
The signs follow from the three product rules. In particular the
variation is not a radial derivative at fixed \(\lambda\).

These formulas require an enclosure of \(\sigma\), which can be
supplied separately. At a positive shot let \(v_*=\widehat g\)
be the affine jet for \(B(0),K\), and \(V=-\log t>0\). Then
\[
 T_*=\frac{2g(1-v_*)}{2g(1-v_*)+D},\quad
 \chi=\frac{2-T_*}{3+v_*(1-T_*)/(1-v_*)},\qquad
 c=\frac1{3V}\log\frac{P}{g+D/[2(1-v_*)]} .
\]
The last equality follows from \(v_*^3=B(0)T_*\). For \(g,D\)
small, \(T_*\) can be evaluated by substituting
\(g=r\lambda,\ D=r(1-\lambda)\) and cancelling \(r\).
These log formulas need positive endpoints. If \(t\) or a log
argument reaches zero in a box, an independent outer bound for
\(c\) or an appropriate limiting estimate is needed. There is
no claim of an analytic extension of \(\sigma\) at \(r=0\).

Carry the same variation into \(a'''=-Wa\) and (3), keeping the
cut \(x\) fixed. In particular \(\dot a'''=-\dot W a-W\dot a\).
Use the product rule in \(L=ra/G^2,\ J=2kG/a^2\), so no
division by \(\lambda,1-\lambda,r\) or \(k\) is needed.

## 5. Quantitative signs of the dominant jet variations

The dominant jets in the two charts satisfy
\[
 \begin{array}{ll}
 D\ge 2P &\Longrightarrow\quad -\dot D\ge D/3,\\[2mm]
 P\ge9/16,\quad g+D\le1/128
       &\Longrightarrow\quad -\dot P>P/(10V).
 \end{array}                                                  \tag{5}
\]
For comparison, the [limiting vertex bound](ALL_D.md#4-tangents-near-a-vertex)
uses \(P_*\ge5/8\). The second conclusion of (5) concerns
positive jets in an explicit neighborhood. Both conclusions only
control the input variation. Neither implies a sign of the
projected derivative at the far end.

For the first line \(c\le0\), so \(\sigma\le\chi\le2/3\).
For the second line set \(r=g+D,\ \lambda=g/r,\ A=2m^3(1-m)\).
The bounds \(P<11/4,\ 4/81<A<1/8\) give
\[
 v_*^3\le g^2P<10^{-3},\qquad
 e^V=A/(g^2P)>3^5,\qquad V>5 .
\]
Put \(\alpha=\lambda+(1-\lambda)/[2(1-v_*)]\le1\).
Since \(r\alpha<P\) we have \(c>0\). Also
\(T_*\le2\lambda/(1+\lambda)\).
When \(\lambda\le1/4\), this gives
\(\chi\ge(8/5)/(3+1/9)>51/100\), proving
\(\sigma>1/2+1/(20V)\).
For \(\lambda\ge1/4\),
\[
 \begin{aligned}
 \chi-1/3
 &=\frac{(1-T_*)[3-v_* /(1-v_*)]}
           {3[3+v_* (1-T_*)/(1-v_*)]}
      \ \ge\ (1-\lambda)/7,\\
 3V(c-1/6)
 &=\log\frac{\lambda P^{3/2}}{\alpha\sqrt A}
      \ \ge\ \log\lambda+\tfrac32\log(9/8).
 \end{aligned}
\]
Here \(\log\lambda\ge-2(1-\lambda)\) by concavity and
\(\log4<3/2\), and \(\log(9/8)>1/9\) by integration.
Thus
\[
 \sigma-1/2\ \ge\ (1-\lambda)(1/7-2/(3V))+1/(18V)>1/(20V).
\]
The variation of \(P\) now gives (5).

### Bounded tangent inputs after normalizing the dominant jet

Scale the entire variation by a constant \(\Gamma>0\) along the
individual orbit, writing \(\Delta f=\Gamma\dot f\). The test for
a tangent is unchanged. The signs in (5) allow the normalization
\(\Delta M=-M\), even when \(\dot P\) is small.

* For \(M=D\), take \(\Gamma=1/(1-\sigma)\).
  Both \(\sigma/(1-\sigma)\) and \((1-2\sigma)/(1-\sigma)\)
  belong to \([-1,2]\) for \(\sigma\le2/3\). Hence
  \(|\Delta r|\le2r,\ |\Delta\lambda|\le3/4\).
* For \(M=P\), take \(\Gamma=1/(2\sigma-1)\). Then
  \[
      \Delta\lambda=\Gamma\lambda(1-\lambda),\qquad
      \Delta r=r[1/2+\Gamma(\lambda-1/2)] .
  \]
  At \(\lambda\le1/4\), \(\chi\ge18/35\) gives
  \(\Gamma\le35\). At \(\lambda\ge1/4\), the proof of (5)
  gives \(2\sigma-1\ge2(1-\lambda)/105+1/(9V)\) and
  \(V\le\log(4/r^2)\). Thus over the entire chart
  \[
    0\le\Delta\lambda\le105/2,\qquad
        |\Delta r|\le\tfrac r2[1+9\log(4/r^2)] .
  \]
  Here \(9\log(4/r^2)>35\) at \(r\le1/128\). The last bound
  increases with \(r\) and tends to zero as \(r\downarrow0\),
  so it works on a box touching zero using only the upper end.

These bounds are in the chart coordinates. They do not give a
uniform bound for \(\Delta\log L\).

## 6. Taylor coefficients and explicit remainder

Let the axis cut be \(x=X_0>0\) and use \(y=x/X_0\).
Write \(a=\sum A_n y^n,\ W=\sum W_n y^n\).
Given the [axis coefficients for \(W\)](TAIL_FACES.md#4-reaching-the-first-cut-from-the-axis)
through \(N\), keep the coefficients of \(a\) through \(N+3\) using
\[
 A_0=a(0),\quad A_1=X_0a'(0),\quad A_2=X_0^2a''(0)/2,
 \qquad A_{n+3}=-\frac{X_0^3\sum_{i+j=n} W_iA_j}
                         {(n+1)(n+2)(n+3)}\quad(0\le n\le N).
\]
Use a submultiplicative absolute norm. For simultaneous transport of
a variation use \(\|f\|=\sup|f|+\gamma\sup|\dot f|\), for example
\(\gamma=1/4096\) as in the [axis program](thirteen_x.py).
Assume \(R_W\ge\sum_{i>N}\|W_i\|\), and put
\[
 \begin{aligned}
 M_W&=\sum_{i=0}^N\|W_i\|+R_W,\qquad S_A=\sum_{j=0}^{N+3}\|A_j\|,\\
 E&=R_W S_A+\sum_{\substack{0\le i\le N,\;0\le j\le N+3\\i+j\ge N+1}}
                            \|W_i\|\|A_j\|,\qquad
 d=(N+2)(N+3)(N+4).
 \end{aligned}
\]
If \(d>X_0^3M_W\), use
\[
 R_a=\frac{X_0^3 E}{d-X_0^3M_W},\qquad
 R_{a'}=\frac{X_0^2(E+M_WR_a)}{(N+2)(N+3)},\qquad
 R_{a''}=\frac{X_0(E+M_WR_a)}{N+2}.                         \tag{6}
\]
These enclose the absolute tails in \(a,a',a''\) on \(0\le y\le1\).
Indeed any partial sum \(S\) of the norm tail from \(A_{N+4}\)
through \(A_m\) is bounded by \(X_0^3(E+M_WS)/d\). This uses
only coefficients through \(A_{m-3}\) in the products. The first
bound in (6) follows and proves convergence. Differentiating once
or twice cancels the last one or two denominator factors, yielding
the other bounds. For the variation divide each bound by \(\gamma\).
For the unscaled \(b,b'\) either use \(r=1\) from the outset or
multiply the scaled tail bounds by \(\|r\|\).

In an interval implementation use upper bounds for nonnegative sums,
a positive lower bound for the denominator and outward arithmetic
throughout. Reaching a cut with positive \(G,Q,a\), bounding
\(\sigma\) on the intended set, and the subsequent physical transport
and cone tests remain separate proof obligations.

Run the [algebra checks](verify_axis_adjoint.py) with Python 3,
assertions enabled and SymPy.

~~~sh
python3 -B verify_axis_adjoint.py
~~~
