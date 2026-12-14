# A quantitative small-mode exclusion in the interior

Fix \(447/1024\le m\le449/1024\), \(K=8m^3(1-m)^2(1-2m)\).
Use the regular stable shots, unit initial slope, axis volume ratio
\(t\), log volume deficit \(V=-\log t\) and reciprocal direction \(c\)
of [the interior count](MIDDLE_FLOW.md). Put
\[
    g=G(0),\quad g_D=1-2m,\quad d=g-g_D,\qquad
    v=G_x(0),\quad \lambda=G_{xx}(0),\quad a=3m-1.
\]

**Computer-assisted theorem.** On every regular stable shot with
\(0<t\le1/2\) the following implications hold.
\[
 \begin{array}{rcl}
   |\lambda|\le.0012 &\Longrightarrow& |d|<.005,\\
   2^{-20}\le |d| &\Longrightarrow&
                |\lambda|>\min(10^{-5},|d|/4),\\
   0<|c|\le 2\cdot10^{-6} &\Longrightarrow& |\lambda|<6|c| .
 \end{array}                                                     \tag{1}
\]
The first two conclusions use only the axis inequalities and
finite-time tests on the ordinary differential equations. Neither
needs the count at larger \(t\).

**Consequence for the entire plane.** For
\(0<|c|\le 1/600{,}000\) there is exactly one regular stable
shot at each prescribed signed \(c\). It is on the arc from \(D\)
and is simple at fixed \(c\). More generally, given an axis theorem
excluding stationarity in
\(|d|\le d_*,\ |\lambda|\le\lambda_*\), with \(d_*\ge2^{-20}\),
the same conclusion holds for
\[
   0<|c|\le \frac16\min(10^{-5},d_*/4,\lambda_*).                \tag{2}
\]
The numerical consequence uses \(d_*=4\cdot10^{-5}\) and
\(\lambda_*=10^{-5}\) from [the enlarged transfer](D_ENLARGED.md).
Indeed, if \(|\lambda|\le10^{-5}\) at \(t\le1/2\), then
\(|d|\ge4\cdot10^{-5}\) would contradict the second implication
in (1). Thus the projected derivative is nonzero throughout this
small-mode region, regardless of direction. With just the
[earlier axis transfer](D_TRANSFER.md#3-an-exclusion-in-ordinary-axis-data)
one obtains \(0<|c|\le1/24{,}000{,}000\).
For this band (2) improves the [earlier small-direction count](SMALL_DIRECTION.md).
This is outside Lean.

## 1. The axis and the reference polynomial

The bound \(0.026<K<0.027\) follows from the endpoints by
monotonicity. Also \(m^3L_0<.095\), \(L_0=2-2m\).
Write \(P=P_i\), \(D_0=K/(2gP)\). By
[the axis bounds](SMALL_DIRECTION.md#1-a-small-mode-controls-the-initial-slope),
\[
 0<g<1,\qquad P\le16/3,\qquad D_0\le48,\qquad
 g\ge K/512,\qquad v\ge-|\lambda|.
\]
Throughout the two exclusions \(|\lambda|\le.0012\). Since
\(D_0\ge3K/32>|\lambda|\), we have \(P>g\). Also
\(2g^2P\le m^3L_0\) since \(t\le1/2\).
Consequently \(.00004<g<.375\).

Use \(P=v+2g(1-g)\), \(D_0=\lambda+2(1-g)(P-g)\), hence
\[
 f=\lambda/(2(1-g))-g,\qquad
 P=\big(\sqrt{f^2+K/(g(1-g))}-f\big)/2 .
\]
Write \(P_D=(1-m)^2,\ j=g(1-g)\).
Subtracting the quadratic identity at \(D\) gives the secant formula
\[
 P-P_D=
 -\frac{4P_Dd((1-g-g_D)(P_D-g_D)-j)+2gP\lambda}
             {4j(P+P_D-g)}.
\]
Thus \(v-a^2=(P-P_D)-2d(1-g-g_D)\).
Use both this formula and the direct formula for \(v\), intersecting
the two enclosures. This avoids losing the small departure from the
reference slope to the interval width of \(m\).

Use the [recentered equations](D_TRANSFER.md#3-an-exclusion-in-ordinary-axis-data)
in the coordinate \(w=ax\). Define
\[
 z=1-w,\quad \mu=\frac{v-a^2+3ad}{a^2},\quad
 D=aQ,\qquad Y=G_{xx}/\lambda,\qquad W=G_{xxx}/(G\lambda).
\]
A nonconstant regular stable shot has \(\lambda\ne0\) by
the affine exclusion. The normalized linear equations also make
sense at zero mode. Put \(H_0=Y,\ H_i(w)=\int_0^w H_{i-1}\).
In the notation of [the checker](small_mode.cpp), the fields
`Q,R` of a cut are \(D,D_w\) respectively. The exact equations are
\[
 \begin{aligned}
 G-m&=-az+d(1-3w)+a\mu w+\lambda H_2/a^2,&
 G_x&=v+\lambda H_1/a,\\
 D&=w(z^2+3dwz/a+\mu w^2)+6\lambda H_4/a^3,\\
 D_w&=z(3z-2)+3dw(2-3w)/a+3\mu w^2+6\lambda H_3/a^3,\\
 Y_w&=GW/a,& W_w&=(-10Y-3D_wW)/D .
 \end{aligned}                                                  \tag{3}
\]
At the axis \(Y=1,\ W=-10/3\).
The checker intersects the implied enclosure of \(G\) with that
from \(G=g+vw/a+\lambda H_2/a^2\).

## 2. Controlling the oscillation without following the phase

The key step is to change the quadratic form used for the angular
mode as \(Q\) shrinks. Define for \(w>0\)
\[
 Z=\sqrt{DG/(10a)}\,W,\qquad
 \omega=\sqrt{10G/(aD)},\qquad
 \sigma=\frac{G_x}{2aG}-\frac{5D_w}{2D}.
\]
Then \(Y_w=\omega Z,\ Z_w=-\omega Y+\sigma Z\). On one short
step choose a constant \(0\le b<1\) and use
\[
 E_b=Y^2+Z^2-2bYZ,\qquad
 (E_b)_w=\sigma E_b+(\sigma-2b\omega)(Z^2-Y^2).
\]
Since \(E_b^2-(1-b^2)(Z^2-Y^2)^2=(2YZ-b(Y^2+Z^2))^2\),
\[
 (E_b)_w\le
   \left(\sigma+\frac{|\sigma-2b\omega|}{\sqrt{1-b^2}}\right)E_b .       \tag{4}
\]
Thus where \(\sigma>0\), a choice near \(\sigma/(2\omega)\)
can reduce the growth exponent from \(2\sigma\) to near \(\sigma\).
This is useful on the approach to the small minimum of \(Q\).
Changing from \(b\) to \(b_1\) costs at most
\[
 \max\left(\frac{1+b_1}{1+b},\frac{1-b_1}{1-b}\right)
\]
in energy by diagonalizing in \(Y\pm Z\). Start at \(b=0,E_0=1\).

Here are the enclosure details for a step of length \(h\).
Let \(B_j\) bound \(|H_j|\) at its start. Given a proposed bound
\(A\) on \(|Y|\), use the following bounds throughout the step
and also at its endpoint.
\[
 B_j^+=\sum_{i=0}^{j-1}B_{j-i}\frac{h^i}{i!}
                   + A\frac{h^j}{j!},\qquad 1\le j\le4.
\]
This follows by repeated integration. Evaluate (3) on these
bounds and the entire \(w\) interval, requiring \(G>0\).
If \(G_xD-5D_w aG\le0\), take \(b_1=0\) and no energy growth
after the norm change. This test only uses \(D>0\) on the actual
shot for \(w>0\) and works from the singular axis by continuity.
Otherwise require a positive lower bound for \(D\), choose \(b_1\)
from the interval midpoints and evaluate (4). The actual choice
is held fixed and only its checked range \(0\le b_1<1\) matters.

Let \(s\) be the maximum of zero and the upper bound of the right
side coefficient in (4) times \(h\). Require \(s<.101\).
Then \(e^s\le1+s+(9/16)s^2\) by Taylor's theorem and
\(e^s\le1/(1-s)<9/8\). Multiplying by this factor and the norm
change gives a bound \(e_1\) for \(E_{b_1}\) throughout the step.
Accept only if \(A^2(1-b_1)>e_1\). This proves the proposed bound
by continuation and justifies using \(B_j^+\) for the next step.
Both \(|Y|\) and \(|Z|\) at the endpoint are bounded by
\(\sqrt{e_1/(1-b_1)}\).

## 3. Contradictions on a finite segment

Use \(T=\sqrt2 s\) for proper distance \(s\), and now denote
\(T\)-derivatives by primes. Put
\[
 r=\frac{D_w}{2}\sqrt{\frac{a}{2D}},\qquad
 u=(\log G)'=\sqrt{\frac D{2a}}\frac{G_x}G,\qquad
 p=(\log(G^3L))',\quad L=P(x)/G .
\]
On the open half-line \(0<G<1,\ D>0,\ r\ge-1,\ L>0\), and
\(\Delta=G^3L-m^3L_0\le0\). The
[volume identities](ADS_EXTERIOR.md#2-returning-to-a-fixed-volume-cut)
give
\[
 \begin{aligned}
 J_*&=D_w G_x+\frac D a(\lambda Y-G_x^2/G),\\
 L-L_0&=-2(G-m)+J_*/G,\\
 \Delta&=(G-m)[(G^2+mG+m^2)L_0-2G^3]+G^2J_*,\\
 p&=\frac{(L+2)u+\lambda(D/a)[(4r-u)Y/G+\sqrt{5/G}\, Z]}{L}.
 \end{aligned}                                                   \tag{5}
\]
In fact the last line follows by differentiating \(L\), using
\(p=3u+L'/L\).

There are two additional necessary tests.

* With \(B=3m/(2-m)\) the [global radial comparison](MID_RADIAL.md#4-a-global-bound-in-canonical-coordinates)
  implies
  \[
   r+\frac B2u+\sqrt{a/2}\left(
        1+\frac{3-B}{4}\frac{G-m}m+
          \frac{1-B}{4}\frac{L-L_0}{L_0}\right)>0 .
  \]
  Here \((\log L)'=p-3u\), and dropping the negative multiple
  of \(p\ge0\) in that comparison gives this inequality.
* Whenever \(r\le1\), put \(k=81/64\). Then
  \[
        p+k\frac{\Delta}{G^3 L}\le0 .                           \tag{6}
  \]
  To see this, \(r'=(3G-1)/2-r^2\) and \(G<1\) keep \(r\le1\)
  in the future. Write \(v_*=\log(m^3L_0/(G^3 L))\).
  The tangent-plane bound at the homogeneous solution gives
  \(6G+L+K/(G^3L^2)-4\ge-2a v_*\).
  Thus the volume equation gives \(p'\ge-a v_*-p\).
  Since \(v_*'=-p\) and \(k(k-1)>a\), the difference
  \(p-kv_*\) has positive derivative whenever positive. Its
  limit is zero, so \(p\le k v_*\). Now use \(\log x\le x-1\).

A box is excluded only by a contradiction on the axis or at an
enclosed cut. The cuts have \(0<w\le1\). In particular the checker
does not have to follow the orbit back out of the small minimum.

## 4. Direction count

The axis inequalities \(gP\ge K/96,\ P\le16/3\) imply
\(V\le 2\log(80/K)<17\).
Suppose \(0<|c|\le2\cdot10^{-6}\), and use the segment in \(h_i\)
at fixed log volume between the affine jet and the actual one.
Its length is \(\ell=|c|V\le.000034\). Along this segment,
\(g\) scales as \(e^{h_i}\), \(P\) as \(e^{-2h_i}\), and \(D_0\)
as \(e^{h_i}\). Hence the jet formula gives exactly
\[
                   \lambda_{h_i}-\lambda=(6-4g)P-2g^2 .        \tag{7}
\]
Since the affine jet has \(g\le m\), on the segment \(g<.45\)
and \(P\le(16/3)e^{2\ell}<5.34\). The right hand side of (7)
has magnitude below 33. Integrating from \(\lambda=0\) gives
\(|\lambda|\le33 e^\ell\ell<.0012\).

At \(t\le1/2\) the first exclusion of (1) now gives \(|d|<.005\).
Thus \(.118<g<.132\), and the positive root in §1 with
\(|\lambda|<.0012\) gives \(.30<P<.33\). In particular
\(V<\log(.095/(.118^2\cdot.30))<3.2\). On the segment we now have
\(g>.117,\ P<.331\). The right hand side of (7) has magnitude
at most \(1.84\), giving \(|\lambda|\le1.84 e^\ell\ell<6|c|\).

For a direction satisfying (2) at \(t\le1/2\), this proves
\(|\lambda|<\lambda_*\) and \(|d|<d_*\) by (1). The stipulated
axis theorem then gives simplicity. For \(t\ge1/2\) use
[the upper half of the interior count](MIDDLE_FLOW.md).
The properness and local graph argument in
[the small-direction proof](SMALL_DIRECTION.md#4-counting-the-whole-direction)
now applies unchanged. There is exactly one simple shot of the
prescribed sign near zero direction. The number is locally constant
throughout (2).

## 5. Replay

~~~sh
clang++ -std=c++20 -O3 -Wall -Wextra -Werror -ffp-contract=off -fno-fast-math -frounding-math small_mode.cpp -o /tmp/pc3461-small-mode
/tmp/pc3461-small-mode
~~~

The checker uses IEEE binary64 with round-to-nearest, gradual
underflow and correctly rounded square root. Each interval
operation expands both rounded endpoints by \(2^{-48}\) times the
larger absolute value plus \(2^{-240}\). This dominates rounding
of the operation and of the expansion, each costing at most
\(2^{-53}\) in relative error plus one minimum subnormal.
Reciprocals and products in division are expanded separately.
All regular subdivisions share the split endpoint. Integration
steps are exact dyadics of size at least \(2^{-25}\) with an
asserted exact sum. A failed step leads to refinement. Exhausted
budgets, disjoint enclosures and arithmetic exceptions cannot
certify a box.

For each sign, initial boxes double the magnitude of \(d\) from
a lower enclosure of \(.005\) in the first test and from \(2^{-20}\)
in the second. They extend beyond the possible range from §1.
In the second test, each new box also intersects the mode range
with \([-\max|d|/4,\max|d|/4]\). The choices of subdivision,
proposed step sizes and approximate energy weights affect only
efficiency. Every retained leaf must have a contradiction.

| Test | Cells | Steps including retries on parent boxes | Leaves |
|---|---:|---:|---:|
| First exclusion | 773 | 553,138 | 392 |
| Second exclusion | 2,665 | 4,663,854 | 1,351 |

The seven leaf counters are axis exclusions, failures of the basic
\(G,D\) bounds, failures of the basic \(r\) bound, volume or \(L\)
exclusions, the radial comparison, (6), and empty mode intervals.
The replay proves only the two exclusions. The full direction
count also uses the cited results on the upper region and at \(D\).
