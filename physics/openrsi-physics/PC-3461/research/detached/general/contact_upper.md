# The varying angular constant on the extended upper strip

In the [contact test](slope_contact.md), use
\(K=8m^3(1-m)^2(1-2m),\ d=\sqrt{3m-1},\ 1/3<m<1/2\).
Here and below the sign refers to the incoming residual, actual
minus stable log-volume velocity.

**Computer-assisted theorem.** On every regular stable half-line,
\[
 0<d\le81/1024\quad\Longrightarrow\quad
 X\Phi>0,\qquad X=\partial_P+2(1-g)\partial_D .
\]
Thus both signs are free of simultaneous contact for
\(K_e\le K<32/729\), where \(K_e=0.04388928436294655\ldots\)
is the value at the displayed upper bound on \(d\). This covers
about \(0.014724\%\) of the angular interval, a factor of 51.54
in width over the [previous test](halfline_comparison.md#5-the-whole-upper-strip).
For each prescribed \(g,S=-G_{xx}(0)\) there is at most one
solution in this strip, since \(XK>0\) and every crossing is upward
by [the global residual](halfline_order.md). The previous
[fixed angular theorem](../../../PROJECTED_STRIP.md) on this strip
used a different direction. The present proof is outside Lean.

## 1. Forced variation

Use [the canonical equations](halfline_comparison.md#5-the-whole-upper-strip)
with \(z=d^2,\ L_0=2-2m,\ J_0=2-4m,\ a=3m/(4-2m),\
 b=a^2/6+1/8,\ \rho=1/2-a/3\). Thus
\[
 u=\log(G^2P(x)/(m^3L_0)),\quad e=-\tfrac12\log(P(x)/(mL_0))+au/3,
 \quad \chi=ae-bu,\quad U=u/z,\quad E=e/z,\quad M=-U .
\]
For \(dt=d\,e^\chi ds,\ dx/ds=\sqrt Q\), put
\(R=(\log(e^\chi\sqrt Q))',\ p=U',\ Z=dE'\) with primes in \(t\).
Distinguish the potential \(\mathcal D\) from the jet \(D\):
\[
 \mathcal D=z^{-2} e^{-2\chi}(6G+P(x)/G+K/(GP(x)^2)-4).
\]
The equations include
\[
 R'=\mathcal D_U/2-R^2,\quad p'=Rp-3Z^2,\quad
 Z'=-RZ-\mathcal D_E/(6d),\quad 2Rp=\mathcal D+3 Z^2.
\]
By [the stable corridor](../../../STABLE_CORRIDOR.md) and
[its extension](../../../EXTENDED_STRIP.md), \(0\le M\le10,\ |e|\le.056\).
At the axis \(\mu=U_i,\ \nu=\sqrt d E_i\) have
\(-10\le\mu\le0,\ |\nu|\le7/4\) for \(d\le1/16\),
and the same \(\mu\) bound with \(|\nu|\le2\) above that cut.

Use \(\delta=z^2PX/\eta\), where \(P=P(0)\) and
\[
  \eta=J_0+4(1-g)e^{(2-3\rho)u_i-3e_i},\qquad
  g=m e^{\rho u_i+e_i}.
\]
Freeze the chart, including \(m,d\), while varying the physical
angular constant. Then \(\delta K=z^2 m^3 L_0^2\),
\(\delta\mu=z/\eta,\ \delta\nu=-\rho\sqrt d\,\delta\mu\).
The explicit term in \(\delta\mathcal D\) is
\[
 \mathcal W=e^{cu+fe},\qquad c=3\rho-2+2b,\quad f=3-2a .
\]
The [rational checks](contact_upper.py) give
\(1/\eta\in[.241,.419],\ -.53\le c\le-.51,\ 2\le f\le2.4,\
 .855\le\mathcal W\le1.22\) using \(1+x\le e^x\le1/(1-x)\)
for \(x<1\).

## 2. Computing the axis variation in the Taylor series

Use the [regular series](../../../ADS_INNER.md) through
\(\sigma=t/d=B_0=3/2\), \(h=d^{3/2},\ V=\sqrt d E,\ W=\sqrt d Z\),
\(dR=1/\sigma+z\sigma r_*\). Add a fourth derivative column
to the three used for the box mean value estimate. Only this column
has the extra forcing. For the exponential containing the angular
constant, write
\[
 l=c\sqrt d\,U+fV,\quad A_J=(e^{hl}-1-hl)/h^2,\qquad
 T=d(1+h(l+h A_J))=d\mathcal W.
\]
In the fourth column add the **value** of \(T\) to the variation
of \(d\mathcal D\) both at the axis and when recomputing \(p\)
by energy at the end. Add \(cT,fT\) to the two moments
\(\langle c,A\rangle,\langle f,A\rangle\) in the recurrences for
\(r_*,w_*=W/\sigma\) at every index. Indeed the changes in
\(\mathcal D_U,\partial_V(d\mathcal D)\) are respectively
\(dcT,hfT\). Only index zero gets the constant term of \(T\).
There is no explicit change in \(p'=Rp-3Z^2\).

The same submultiplicative coefficient norm, value plus \(1/64\)
times the sum of first derivative magnitudes, applies to four
columns. For tails of positive index the added column of \(T\)
costs at most
\[
 \frac{dh}{64}\big(|c|\sqrt d\,{\rm tail}_U+
                |f|\,{\rm tail}_V+h\,{\rm tail}_{A_J}\big)
\]
in that norm. The checker includes this majorant in the two
recurrences. Exponential remainders use weight \(1/32\), as in
[the extended solver](../../../EXTENDED_STRIP.md).
The values and original three derivatives still give the ordinary
midpoint enclosure. The fourth column is enclosed on the entire box.

## 3. Propagation and orientation

Write \(\mathcal X=U+.75z E^2,\ B=Z+dRE/2,\ Y=p+1.5dEB,\ S_t=R-1/t\).
Use the differential inclusions of [the inner test](../../../ADS_INNER.md#4-differential-enclosures)
with the changes in [the extended strip](../../../EXTENDED_STRIP.md).
For \(\Omega=\sqrt{6-8m}\), the angular norm
\(A_*=\sqrt t\,|(\Omega\delta E,\delta Z+dR\delta E/2)|\)
starts at most
\(\sqrt{B_0}\,|(1.83\delta V,\delta W+dR\delta V/2)|\).
The extra terms in \(\delta S_t'\) and the upper bound for \(A_*'\)
are \(zc\mathcal W/2\in z[-.43,-.21]\) and
\(df\mathcal W\sqrt t/6\le.50d\sqrt t\).

The extra term in \(\delta Y'\) is
\[
 \mathcal W(1-fe/2+.75ce^2)/2
\]
by \(Y'=\mathcal D/2-E\mathcal D_E/4+.75z R'E^2\).
With \(m_0\) an upper bound on \(M\), let
\(e_0=\min(.056,d_{\max}^{3/2}\sqrt{\alpha}\,f_0)\)
where \(\alpha\ge d/t,\ f_0\ge\sqrt t|E|\).
Then \(|e|\le e_0\). Put \(q=2.4e_0,\ b_0=.67z m_0+q\).
The term lies in
\[
 \left[\tfrac12(1-q)(1+q/2-.51e_0^2),\
       \tfrac12(1-q/2)/(1-b_0)\right]\subset[.44,.61].
\]
Indeed \(e^y(1-y/2-r)\) is increasing for \(|y|\le q,\ 0\le r\le.51e_0^2\)
and \(0\le cu\le.67z m_0\). Use this range on the whole step
and for the forcing integral in the midpoint update.

At a cut use the first row of [the uniform cone](../../../ALL_CONE.md).
In particular \(M\le2,\ p\le2,\ |E|\le1.5,\ R\le1.2\). Set
\[
 h_*=m(1-m)/(2-m),\quad L=(1-1.5h_*M)/\sqrt{1-h_*M},\quad
 D_1=\delta Y+L\delta\mathcal X.
\]
The denominator is in \([.85,1]\). Require \(D_1>0\) and
\[
 |\delta\mathcal X|<8.49D_1,\quad
 |Y\delta R|<(25.09-14.90\sqrt{m_0})D_1,\quad
 \sqrt{m_0}(A_*/\sqrt t+.75d|E\delta R|)<19.49D_1 .
\]
These suffice for that row. The added forcing improves \(D_1'\)
by at least .44. The \(Y\delta R\) equation gains
\(Yzc\mathcal W/2\) of magnitude below .01 by (2) there,
which gives \(0<Y\le3\). The angular vector gains
\((0,\sqrt M d\mathcal W(-f/6+zcE/4))\) of norm below .06.
These are strictly dominated by the corresponding cone widths
times .44. Thus the cone and positive exponential growth persist.
As in [the previous orientation proof](halfline_comparison.md#5-the-whole-upper-strip),
a tangent to the union of stable leaves stays bounded. The growing
normal has \(D_1\) positive on the positively oriented unstable
eigenvector. This proves \(X\Phi>0\). Constant shots are also
covered by the small volume-gap theorem there.

## Replay

From the repository root with Python 3, SymPy and Clang C++20 run

~~~sh
python3 -B research/detached/general/contact_upper.py
~~~

The script checks the digest of the earlier generated source and
applies the changes above. Use the option --source to see the full
translation unit. The same floating point and subdivision conventions
as in [the projected calculation](../../../PROJECTED_STRIP.md#2-the-calculation)
apply. All 18 consecutive intervals of width \(1/64\) in \(\sqrt d\),
each split at \(\nu=0\), passed with maximum subdivision depth 15.

~~~text
PASS regular forcing and cone margins
PASS positive varying-K cone, 6814 tangent tests, 4338 exclusions, 3318098 trial steps
~~~

A tangent test means an accepted cone on a full subbox. An exclusion
means the subbox contains no stable cap. Trial steps include retries.
