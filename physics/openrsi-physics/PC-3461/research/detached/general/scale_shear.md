# A continuous block with a quadratic change of the transverse coordinate

Use the regular stable half-lines and the jet band (1) of
[the projected curvature criterion](bend_normal.md). In this note
enlarge only its upper bound on \(S\) from .268 to .28. The
enlargement lets the positive graph continue across a corner of
the rectangle. Set
\[
  \mathcal B=[1/8,11/64]\times[3/8,7/16],\qquad
  S=2(1-g)(P-g)-D,\qquad K=2gPD.
\]
Write \(\nu\) for the unit normal oriented by the signed residual,
\(w=2(1-g)\) and \(\mu=\nu\cdot(0,1,w)/\sqrt{1+w^2}\).

**Computer-assisted result.** At every \((g,P)\in\mathcal B\) there
is exactly one regular stable half-line in the enlarged band.
These solutions form a smooth graph \(D(g,P)\) with \(S>0\),
\(\mu>.9\), and \(dK/dg>0\) at fixed \(P\). On this graph
\((g,P)\mapsto(K,S)\) is one-to-one with nonsingular derivative
everywhere. In particular,
\[
                   .08<\frac{dK}{dg}\Big|_S<.20 .
\]
The graph in Euclidean \(y=(2\log g,P,D)\) coordinates satisfies
\[
             |\mathrm{II}(\xi,\xi)|\le109.837
             \quad\text{for every unit tangent }\xi .
\]
This clears the entire rectangle for the curvature witness
\(1/16<\mu<.245,\ k>120\). Its area is \(3/1024\) in \(g,P\).
The ratio to the area of the surrounding rectangle
\((.0312,.3335)\times(.248,.5)\) is about 3.85%. This single block
has over 269 times the [previous upper bound on total area](finite_transport.md#5-additional-rectangles-in-34-tiles)
of the direct curvature checks. This is a coordinate area comparison
only. The constraints on the witnesses can cut the surrounding
rectangle substantially.

By the [necessary localization](slope_contact.md#7-inside-the-polynomial-band),
any nonpositive orientation would belong to the original band.
Hence all regular stable shots over \(\mathcal B\) have strict
orientation, even without the band restriction. The graph
uniqueness at fixed \(g,P\) is asserted only in the enlarged band.

Three consequences have different quantifiers.

* At fixed \(g\in[1/8,11/64]\), each prescribed \(S\) with
  \(.329\le S+3g/2\le .458\) has **exactly one** regular stable
  half-line over the entire range \(0<K<32/729\).
* At fixed \(P\in[3/8,7/16]\), the graph in the block crosses each
  prescribed \(K\in[.0297,.0342]\) exactly once. This count applies
  only to the graph in the block.
* Prescribe **both** \(S\in[.1415,.2001875]\) and
  \(K\in[.0297,.0342]\). In \(1/8\le g\le11/64\) there is exactly
  one regular stable half-line, including slopes outside the block
  in this count. Other values of \(g\) are outside this assertion.

## 1. Tracking a curved graph

In [the finite transport proof](finite_transport.md) replace the
affine transverse shift by
\[
  g=g_0(1+x/2),\qquad P=P_0+y_1,\qquad D=H(x,y_1)+t,
\]
\[
  H=d_0+b x+c y_1+C_1 x^2+C_2 x y_1+C_3 y_1^2.
\]
In the predictor, first select the affine part as before. Use the
three purely horizontal quadratic coefficients of the finite
volume velocity \(F_f\) at elapsed time \(\tau=31\), divide by
\(-\partial_tF_f\), and use the resulting numbers for \(C_1,C_2,C_3\).
This cancels the quadratic terms of the *predicted* velocity.
Nothing depends on how accurately this forecasts the stable graph.
For the proof, the chosen binary64 coefficients are exact inputs
to new interval solves.

A base cell has width \(6/16384\) in \(g\) and \(3/2048\) in
\(P\), except that the last pressure interval has width \(2/2048\).
There are \(128\cdot43=5504\) closed base cells. A refinement
halves \(P\) first, then \(g\), alternating. At depth \(d\) and with
current widths \(w_g,w_P\) use the midpoints \(g_0,P_0\) and
\[
 r_x=2^{-20}\left\lceil 2^{20}w_g/g_0\right\rceil,\quad
 r_y=w_P/2,\quad l=2^{-22-d}.
\]
Thus the real box of radii \(r_x,r_y,l\) covers the entire base
cell and a core in \(t\). The checker verifies all initial bounds
of the enlarged band on that box. On each overlapping polynomial
tile expand \(f_{ij}(g,P)-H\) **before** interval evaluation,
so the linear coefficients are
\(g_0(\partial_g f_{ij})(g_0,P_0)/2-b\) and
\((\partial_P f_{ij})(g_0,P_0)-c\). The check
\[
             |f_{ij}-H|+l<5/8192
\]
places the core in the polynomial band and ensures that every
band value has \(|t|<2^{-9}\).

As in [the bracketing proof](finite_transport.md#1-charts-and-the-two-sides-of-the-graph),
throughout \(|t|\le2^{-9}\) check \(D>0,\ S>0,\ K<.043,\ g^2P<4/81\).
Cover the two sides \(l\le |t|\le2^{-9}\) by closed subintervals
and use the [finite sign witnesses](halfline_order.md#3-finite-witnesses-without-computing-the-limiting-graph).
The positive side requires volume above the upper limiting value.
The negative side allows negative volume velocity or
\(R_f<-.75\), which implies \(Q_x/\sqrt Q<-2\).
Only the exterior solves change the step from \(1/8\) to \(1/4\)
after 16 steps. Both steps use the same degree-12 tail test. The
strict signs exclude all exterior band roots and give at least
one core root for every base point.

## 2. Cubic Taylor models

Use the original analytic axis and time series with all 19
nonconstant monomials of degrees one through three in \(x,y_1,t\).
For the interior the larger complex radii are
\[
 \left(r_x+2^{-11-\lfloor d/2\rfloor},\
 r_y+2^{-12-\lfloor d/2\rfloor},\ 4l\right).
\]
The product rule for the cubic columns retains all linear times
quadratic terms, in both orders. Write \(Y_j,W_j,V_j\) for the
sum of the magnitudes of terms of degree at least one, two and
three, respectively, each including all remainders and weighted
by the monomial radii. In the code these are
the fields yr, ql and wr. With centers \(a_i\) and local
remainder radii \(r_i\), charge the product remainder
\[
 |a_i|r_j+|a_j|r_i+Y_iV_j+V_iY_j+W_iW_j.
\]
The omitted products have degrees at least \(1+3,3+1\) or
\(2+2\), or involve a remainder. The linear images of the
incoming frame errors are transported separately as before.
The two analytic powers of the axis calculation use one more
Taylor coefficient, \(k(k-1)(k-2)C^{k-3}/6\) for \(k=-1,1/2\)
at positive center \(C\). For displacement of magnitude at most
\(b<C\), charge
\[
  |k(k-1)(k-2)(k-3)|(C-b)^{k-4} b^4/24.
\]
This holds along every complex radial segment as well. Only
the value bounds are used from the polynomial arithmetic.
The auxiliary derivative fields play no role in certifying
derivatives. Their nonnegative contributions in the axis
tail tests can only increase the absolute majorants.

The [binary64 assumptions and padding](finite_transport.md#2-enclosing-the-two-derivatives-of-the-finite-flow)
are unchanged. The new mixed cubic column has at most three
pairs per product, formed with a multiplication and at most
three additions on any one path, prior to addition into the
accumulator. Each convolution has at most 31 terms. Including
the constant times cubic updates, scaling, and addition into a
second accumulator, the number of successive rounding operations
on a signed path stays below 200. The \(2^{-44}\) allowance
times the positive product majorant still suffices.
The checker also tests all 400 pairs of monomials, including
the constant, in the generated C++ product, scalar accumulation
and rescaling. Omitted pairs must be covered by the remainder.
This test catches dropped columns in any of these operations.

## 3. The second derivative correction

At a successful finite cut, recover the first and second derivatives
from the cubic polynomials and the complex remainder by
[the same Cauchy estimates](finite_transport.md#2-enclosing-the-two-derivatives-of-the-finite-flow).
Use the two derivatives of the full \(K=2gPD\), including those
of \(H\), with chart coefficients frozen at the reference \(m\).
Apply the [early stable graph estimates](finite_tail.md) at each
stable point of the core. In
[the notation of the tangent bound](finite_transport.md#3-a-bound-for-every-tangent-and-the-normal)
the proof of \(B>0\) and \(|a_3|\le C\) is unchanged since
\(\partial_tD=1\). Thus each core crossing is upward and unique.
The graphs agree on overlaps by the common enlarged band.

For a unit tangent, use \(a_1=(1+x/2)\xi_0,\ a_2=\xi_P\) and take
\(x,y_1\) affine along the curve. Its acceleration is now
\[
  \big(-\xi_0^2/2,\ 0,\ t''+2(C_1a_1^2+C_2a_1a_2+C_3a_2^2)\big).
\]
Add the absolute bound for the last quadratic term to the previous
estimate for \(1/2+|t''|\). This accounts for the change in the
embedding as well as the change in the finite flow derivatives.
In the normal calculation use
\[
 n_0=(1+x/2)(b+2C_1x+C_2y_1+t_x),\quad
 n_1=c+C_2x+2C_3y_1+t_{y_1}.
\]
The same comparisons with \(2(1-g)-n_1\) and \(D+2n_0\)
give \(\mu>.9\) and strict increase of \(K\) at fixed pressure.

Put \(w=2(1-g)\) and \(M=2g(P+1-2g)\). In the original \(g,P\)
variables the derivatives on the graph satisfy
\[
 S_g=-(M+2n_0)/g<0,\qquad S_P=w-n_1>0,
 \qquad K_g=2P(D+2n_0)>0,\qquad K_P=2g(D+Pn_1)>0.
\]
All four signs are checked. At fixed \(S\), cancel the mixed
\(n_0 n_1\) terms before interval evaluation to get
\[
 \frac{dK}{dg}\Big|_S
 =K_g-\frac{K_PS_g}{S_P}
 =\frac{2[D(wP+M)+2n_0(Pw+D)+P n_1(M-D)]}{w-n_1}.
\]
The checker bounds this expression strictly between .08 and .20.
For any prescribed \(S\), the set of \(g\) in the block satisfying
\(S(g,3/8)\le S\le S(g,7/16)\) is an interval, possibly empty,
since both endpoint functions decrease. At each such \(g\)
the pressure on the graph is unique. Strict increase of \(K\)
along this interval proves global injectivity on the block.
The positive derivative at fixed \(S\) and \(S_P>0\) give the
positive Jacobian.

## 4. Counts

For fixed \(g\) use
\(T_j(P)=2(1-g)(P-g)-f_{ij}(g,P)+3g/2\). Subdivide the warp
interval into 256 equal parts and use each overlapping tile
row \(i=4,5\). For \(j=4,\ldots,7\) the checker proves \(T'_j>0\).
On the portion \(P\le3/8\) the right endpoint satisfies
\(T_j+5/8192<.329\). On the portion \(P\ge7/16\) the left endpoint
satisfies \(T_j-5/8192>.458\). These checks include both sides of
each relevant pressure seam. The stable graph therefore attains
the claimed \(S\) interval by continuity. Any nonpositive
crossing for the same \(g,S\) would have \(1/4<P<1/2\) and
\(|S+3g/2-T_j|<1/2048\) by the
[inner band estimate](band_width.md#1-two-successive-enclosures).
Hence it would lie in the block, contradicting strict orientation.
All crossings on the
[single admissible slope interval](halfline_order.md#1-a-global-signed-residual-and-its-terminal-sign)
are strictly upward, giving uniqueness over all angular levels.

For the fixed-\(P\) claim, subdivide the pressure interval into
256 equal pieces. The interval \(f_{i6}\pm5/8192\) for \(D\) at
the endpoints \(g=1/8,11/64\), respectively, gives \(K<.0297\)
at the former and \(K>.0342\) at the latter. The conclusion
follows by strict increase along the graph.

Finally, \(.1415=.329-3/16\) and
\(.2001875=.458-33/128\). Every \(S\) in this interval lies in
the shifted strip for every \(g\) in the block. At each \(g\),
the unique solution with that \(S\) has \(3/8<P<7/16\) by the
strict endpoint tests. Its angular constant \(\mathcal K(g,S)\)
increases strictly in \(g\) by §3. At fixed \(S,K\) as prescribed
above, \(\mathcal K(g,S)-K\) has opposite strict endpoint signs
by the uniform angular bounds for all pressures in the block.
This gives the unique root in the third assertion.

## Replay

Use Python 3.9+, python-flint, SymPy and Clang C++20. The solver is
[scale_shear.py](scale_shear.py). Run from the problem root with
assertions enabled.

~~~sh
python3 -B research/detached/general/finite_tail.py
python3 -B research/detached/general/scale_shear.py --jobs 4
~~~

The `--algebra` option runs the exact monomial test and interval
endpoint comparisons. The `--sample` option covers a subset of
63 base cells. Neither suffices for the continuous block.

The replay checks a SHA-256 digest of the generated solver before
compilation. An early experimental version omitted the ten cubic
coefficients in the scalar accumulation loop. That version is
discarded. The corrected loop passes the monomial test, and the
full replay below uses the corrected version throughout.

The complete run with six workers covered all 5,504 base cells.
It retained 4,637 cells at depth zero. The other 867 were split
once in pressure to give 1,734 children. All 6,371 accepted
cells passed the curvature and monotonicity checks. The largest
reported bound on absolute normal curvature, rounded upwards to
a thousandth, was **109.837**. The accepted cuts were

| Elapsed time after axis initialization | Cells |
|---|---:|
| 24 | 1,776 |
| 25 | 21 |
| 26 | 4,574 |

The successful exterior covers used 13,764,291 trial steps, including
attempts before bisection within each accepted cell. These counts
measure work. The result uses interval arithmetic and the analytic
stable graph estimates outside Lean. It does not cover the rest of
the positive-angle region or settle general connectivity.
