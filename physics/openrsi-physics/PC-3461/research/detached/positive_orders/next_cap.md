# Right cap test without cut-size restrictions for positive order one

Use the [regular right cap equations](../zero_interval.md#a-right-end-test-well-before-the-standard-return-section).
This test applies when the **right inward curvature** is negative,
in particular at either end of a positive-sign order-one match.
It requires neither an upper bound on the two return jets at the cut
nor a numerical estimate of the opposing axis data.

For \(b=-Q'/\sqrt Q\ge 4\), set
\[
 t=b^{-2},\quad C=6G-2,\quad H=1-2Ct,\quad
 a=-bA,\quad d=b^2 QG_{xx},\quad h=bv/u .
\]
Every regular right variation at fixed \(b\) satisfies
\[
             |\delta h|\le 12 Z,\qquad
 Z=\max\{ |\delta G|, |\delta a|/12, |\delta d|/30\}.       \tag{1}
\]
The mode coordinates here may both be divided by the same input
amplitude. The physical variable \(d\) always uses the actual curvature.

## Size bounds from the axis

Denote the right axis values by \(g,p,D\) in unit inward slope.
Right regularity gives
\[
 G(0)=g,\qquad a(0)=p-2g(1-g),\qquad
 d(0)=D-2(1-g)(p-g)<0.
\]
In particular \(p>g\), and the [jet and energy inequalities](README.md#2-the-test-at-a-return)
give \(0<g<1/2\), \(p\le16/3\) and \(p\le1/(8g^2)\).
The cap barriers give \(-4\le h\le-3\) and \(d<0\) up to \(t=1/16\).

We first prove \(G<3/4\). Until a first contact,
\(C\le 5/2\) and \(H\ge11/16\). Since
\(Ha_t=Ca+d\), we have
\(a\le p\exp(40t/11)\). Integrating \(HG_t=a\) gives
\[
 G\le g+\frac{2p}{5}\big(\exp(5/22)-1\big)
   <g+\frac{2p}{5}\frac{32}{125}.
\]
The three upper bounds on \((g,p)\) to use are
\((1/5,16/3),(1/4,25/8),(1/2,2)\), respectively for
\(g\le1/5,\ 1/5<g\le1/4,\ g>1/4\).
All give a strict value below \(3/4\), which precludes contact.

Thus \(-4\le2C+Gh\le 11/4\). In fact
\(|2C+Gh|/H\le4\). For the upper bound use \(H\ge11/16\).
For the lower bound use \(2C+Gh\ge8G-4\) together with \(H\ge1\)
when \(G\le1/3\), and \(H\ge11/16\) otherwise. Integration of
\(Hd_t=(2C+Gh)d\) gives
\[
 |d|\le (32/3)\exp(1/4)<14.
\]
The bound on the positive part of \(a\) is less than 7.
For the negative part use \((-a)(0)\le1/2\) and
\(-Ha_t=C(-a)-d\) to bound it by
\((1/2+14/11)\exp(5/22)<7\).

## Variation estimate

With \(y=-\log t\) the differentiated equations take the form
\[
\begin{aligned}
 \delta G_y &=-\frac tH\delta a-\frac{12t^2a}{H^2}\delta G,\\
 \delta a_y &=-\frac tH(C\delta a+\delta d)
           -\frac{t(6a+12td)}{H^2}\delta G,\\
 \delta d_y &=-\frac tH((2C+Gh)\delta d+Gd\delta h)
           -\frac{td(12+h+4th)}{H^2}\delta G,\\
 \delta h_y &=\alpha\delta h+\beta\delta G,\\
 \alpha &=3+\frac{t(5C+2Gh)}H,\qquad
 \beta=\frac{t(120+30h+h^2+4th^2)}{H^2}.
\end{aligned}
\]
Here \(\alpha\ge 3+t(22G-10)/H\ge5/2\), since the lower
bound increases with \(G\) at fixed \(t\). Further
\(0\le\beta\le43t/H^2\le 688/121\), so
\(\alpha-\beta/12>2\).

On the cone boundary \(|\delta h|=12Z\), the three upper derivative
bounds for the weighted coordinates, as multiples of \(Z\), are
\[
 \frac{12}{11}+\frac{84}{121},\qquad
 \frac1{12}\left(\frac{60}{11}+\frac{16(42+12\cdot14/16)}{121}\right),
 \qquad
 \frac1{30}\left(\frac{120+126}{11}+\frac{16\cdot14\cdot9}{121}\right).
\]
They are all below 2. Thus strict violation of (1) persists towards
the axis with \(|\delta h|\) growing faster than \(e^{2y}\).
Regular cap variations are bounded there, proving (1).

For a tested fixed-\(K\) direction, nonzero initial curvature and
vanishing of the divided shot derivative would imply a regular
variation by [the right inverse jet argument](README.md#2-the-test-at-a-return).
Consequently the strict interval check
\[
        |b\,\delta v-h\,\delta u|>12\,|u|Z
\]
certifies angular regularity without the old jet guards. As before
the implementation converts each variation to fixed \(b\) before
computing this inequality.
