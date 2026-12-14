# A full count for small reciprocal directions in the interior

Fix \(.42\le m\le.45\) and \(K=k(m)\) with
\(k(s)=8s^3(1-s)^2(1-2s)\). Use the stable plane and the
[reciprocal direction](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole)
\[
 c=(h_{\rm aff}(\mathcal U_i)-h_i)/(\mathcal U_A-\mathcal U_i).
\]

**Theorem.** Every \(0<|c|\le10^{-84}\) gives exactly one nonconstant
regular stable shot in the whole plane. It is simple in \(\mathcal U_i\)
at fixed \(c\), on the arc approaching \(D\). More generally a
stationary point of this projection requires
\[
                    |G_{xx}(0)|>10^{-80}.
\]
These conservative constants use the [finite double-end
transfer](D_TRANSFER.md#3-an-exclusion-in-ordinary-axis-data) and
a scalar energy estimate. The point of this step is to remove the
extra assumption on the distance in \(g\) from the double end.
The [earlier mode bound](POLAR_STABLE.md#6-a-lower-bound-on-the-initial-mode)
was \(10^{-3000}\) on a much larger angular range.
In the smaller band \(|m-7/16|\le1/1024\), the
[quantitative mode exclusion](SMALL_MODE.md) and
[enlarged transfer](D_ENLARGED.md) extend the small-direction count
to \(1/600{,}000\). The [intermediate proof](INTERMEDIATE.md) also
treats the opposite end. The [full count](TUBE.md) now covers
every nonzero signed direction on that smaller band.

## 1. A small mode controls the initial slope

Normalize \(Q(0)=0,\ Q_x(0)=1\) and set
\[
 g=G(0),\quad v=G_x(0),\quad \lambda=G_{xx}(0),\quad
 P=v+2g(1-g),\quad D_0=\lambda+2(1-g)(P-g),\quad
 F(g,v,\lambda)=2gP D_0=K .
\]
Here \(P\) denotes the axis value. Suppose a nonconstant stable
shot has \(|\lambda|\le10^{-80}\). The affine exclusion gives
\(\lambda\ne0\). By [the jet bounds](MIDDLE_FLOW.md#2-what-is-propagated)
and \(.022<K<.032\), we have \(0<G<1,\ P\le16/3,\ D_0\le48\),
\(g\ge K/512>1/25000\), and \(D_0\ge3K/32>\lambda\), so \(P>g\).
A useful identity at the axis is
\[
 0\le6g+P/g+2D_0/P-4
      = (1/g+2/P)v+2\lambda/P .
\]
Thus \(v\ge-|\lambda|\). This permits a positive energy weight \(G\)
without a regularizing constant.

With \(Y=G_{xx}/\lambda,\ W=G_{xxx}/(G\lambda)\),
\(Y_x=GW,\ QW_x=-10Y-3Q_xW\). Put
\[
 E=Y^2+QGW^2/10,\quad E(0)=1,\qquad
 E_x=(QG_x-5Q_xG)W^2/10 .
\]
The energy is positive by uniqueness. Hence
\[
 \log E(x)\le \log(G(x)/g)+
     \int_0^x (G_x)_-/G+5\int_0^x (Q_x)_-/Q ,                 \tag{1}
\]
where \(r_-=\max(-r,0)\). The last integrand vanishes near zero.

## 2. The increasing-volume side

If \(g\ge.37\), continue to \(x=10^{10}\) while
\(|G_{xx}|\le10^{-40}\). Then \(G>.36\) by the slope bound, so
\(Q_{xx}=6G-2>0\). The first integral in (1) is smaller than 1,
since \((G_x)_-\le10^{-80}+10^{-30}\). Consequently \(E<10\),
closing the continuation strictly. At the far cut \(G<1\) gives
\(|v|<1.1\cdot10^{-10}\). Since \(P>g\), this implies \(g<.501\).

Now \(F(g,0,0)=k(g)\) and \(|k(g)-K|<10^{-9}\) by the jet
formula (the two partial derivatives in \(v,\lambda\) are below
4 in magnitude on this segment). On \([.37,.501]\),
\[
 -k'(s)=8s^2(1-s)(3-4s)(3s-1)>.05 .
\]
It follows that \(|g-m|<2\cdot10^{-8}\) and
\(|P-2m(1-m)|<5\cdot10^{-8}\).
Since \(g,P\ge.37\), the log volume deficit is below \(10^{-6}\),
so the [upper theorem](UPPER_DISCRIMINANT.md) excludes a stationary
point.

## 3. The polynomial near a possible small value of \(Q\)

Suppose \(g<.37\). Take \(\theta=10^{-12}\). Stop at \(x=1000\)
or the first \(Q=\theta\) after \(x=.1\), whichever comes first.
Compare to
\[
 \widehat G=g+vx,\qquad \widehat Q=x+(3g-1)x^2+v x^3 .
\]
Up to this stop continue while \(|G_{xx}|\le10^{-30}\). Then
\[
 |G-\widehat G|\le 10^{-24},\qquad
 |Q-\widehat Q|\le10^{-18},\qquad
 |Q_x-\widehat Q_x|\le10^{-21}
\]
by integration. Also \(G\ge g/2\) and the first integral of (1)
is below 1. Before \(x=.1\) we have \(Q_x\ge1-2x>0\).
Afterwards \(\theta\le Q<3\cdot10^6\). On the positive axis
\(\widehat Q_x\) is negative on at most one interval, since it is
a quadratic starting at 1. Integrate \(-Q_x/Q\) on that interval
intersected with the segment after .1. The cost of replacing
\(\mathbf 1_{\widehat Q_x<0}(-Q_x)\) by \((Q_x)_-\) after division
by \(Q\) and integration is at most \(1000\cdot10^{-21}/\theta<1\).
Thus
\[
 E<3^6\cdot25000\cdot(3\cdot10^{18})^5<10^{100}.
\]
This closes the bound on \(G_{xx}\) strictly.

If we reach \(1000\) with no such cut, then \(|v|<.0011\) from
\(G<1\). At \(x=10\), positivity of \(Q\) now forces \(g>.296\).
On \([.296,.37]\), \(k(g)>.041\) by the two endpoint values and
the derivative formula. But \(|k(g)-K|<.005\) by the jet formula
with the same derivative bounds of 4, contradicting \(K<.032\).

At the first cut \(Q=\theta\) we have \(x>.9\) by \(Q\ge x-x^2\).
Moreover \(-3\sqrt\theta\le Q_x\le0\) since
\(Q_x/(2\sqrt{2Q})\ge-1\) by the radial comparison.
Put \(A=3g-1,\ H=\widehat Q/x\). Then
\[
 |H|<2\cdot10^{-12},\quad |\widehat Q_x|<4\cdot10^{-6},
 \qquad vx^2=1+\widehat Q_x-2H.
\]
Thus \(|v|<1.3\), and \(Ax=H-1-vx^2<0\). The cancellation
\[
 v-A^2/4 = vH-\frac{(\widehat Q_x-H)^2}{4x^2}
\]
gives \(|v-A^2/4|<10^{-11}\). Write \(s=(1-g)/2\in(1/3,1/2)\).
Now \(F(g,A^2/4,0)=k(s)\). The derivatives of \(F\) in \(v,\lambda\)
on the intervening segment are below 10 in magnitude, so
\(|k(s)-k(m)|<2\cdot10^{-10}\). The mean of \(3r-1\) between
\(s\) and \(m\) is at least .13, hence the derivative formula
gives \(|k(s)-k(m)|\ge .05|s-m|\).
We obtain \(|g-(1-2m)|<10^{-8}\).
Together with the mode bound this lies inside the [axis box at
the double end](D_TRANSFER.md#3-an-exclusion-in-ordinary-axis-data),
which proves the required transversality.

## 4. Counting the whole direction

By [the general search bound](PROJECTED_STRIP.md#4-explicit-search-domain-at-the-remaining-levels)
the volume deficit \(V\) is at most \(2\log(80/K)<17\). This upper
bound uses only the jet inequalities and holds without stationarity.
For \(|c|\le10^{-84}\), \(|h_i-h_{\rm aff}|=|c|V\le17\cdot10^{-84}\).
Along the segment to the affine jet at fixed log volume,
\(g<.6,\ P<7,\ D_0<54\), by their exponential dependence on \(h\)
and the axis bounds. In particular \(\widehat g\le m\le.45\)
and the ratio to the affine value is between
\(\exp(-17\cdot10^{-84})\) and \(\exp(17\cdot10^{-84})\). Hence
\[
 |\lambda_h|=|D_0+2g(P-g)+2(1-g)(2P+g)|<100.
\]
Thus \(|\lambda|<10^{-80}\). The projection is regular at every
such nonconstant stable point.

On each sign the projection to \(|c|\) is proper over compact
subintervals of \((0,10^{-84}]\). Indeed the [compactified
section](ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines)
has only \(A,D\) on the affine graph. The [local graphs at these
points](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole)
give \(|c|\to\infty\) at \(A\) and a simple zero at \(D\).
Consequently the multiplicity is one near zero by compactness
and stays one throughout by local invertibility.

The argument uses the computer-assisted axis theorem and is outside
Lean. Run `python3 -B small_direction.py` with SymPy to check the
[identities and numerical margins](small_direction.py). It gives
no information about turns of the original volume
projection arbitrarily close to \(D\).

