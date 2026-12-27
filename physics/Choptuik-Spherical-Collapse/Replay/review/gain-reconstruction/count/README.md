# Exact winding of the finite determinant

[Program](wind.py) · [Controls](test_wind.py) · [Certificate](certificate.json)

## Result

The finite signed comparison has **78 interior and three exterior
roots** relative to radius \(0.9\), with multiplicity. The three
exterior roots are simple and real. Bounds on the signed finite
multiplier \(z\), with endpoints rounded outwards, are

| Lower | Upper |
|---:|---:|
| 1.00000000004485790318625632 | 1.00000000004485790318625633 |
| 2.87917721929120123685569814 | 2.87917721929120123685569815 |
| 100.15346556411826871940652262 | 100.15346556411826871940652263 |

These numerical intervals do not enclose the corresponding continuum
multipliers. The contour proof transfers the count. Identifying and
estimating the continuum multipliers requires further arguments.

## Input and normalization

Assume the upstream coefficient enclosures for
\[
  p(u)=\det(uI+qF/r),\qquad r=9/10.
\]
Here \(F\) is the finite weighted transition over one period and
\(-qF\) is the signed finite return. Its characteristic polynomial at
\(z=ru\) is \(r^{81}p(u)\). The input field named p is a list of 82
pairs of signed integers in ascending degree, with the two endpoints
of each interval in units \(1/S=2^{-128}\). The program checks that the
leading interval is positive and contains one. It computes the winding
number directly on these boxes. The rounded polynomial in the
[paper](../../../paper/four_stage_review/spectrum.tex) is checked
separately. The only arithmetic here is Python integers and rational
fractions. The upstream coefficient proof carries its own assumptions.

## Direct count

For each allowed polynomial set
\[
 R(w)=w^{81}p(1/w),\quad
 a_j=l_j+h_j,\quad
 C(w)=\frac1{2S}\sum_{j=0}^{81}a_jw^{81-j},
\]
where \(l_j,h_j\) are the integer endpoints. On the unit circle
\[
 |R-C|\le E=\frac{\sum_j(h_j-l_j)}{2S},\qquad
 |C'|\le K=\frac{\sum_j(81-j)|a_j|}{2S}.
\]
The nonzero constant term of \(R\) ensures that its interior zeros
correspond to the exterior zeros of \(p\), preserving multiplicities.
This holds even if \(p(0)=0\).

Use four charts in counterclockwise order,
\[
 w_k(t)=i^k\frac{1-t^2+2it}{1+t^2},
 \quad k=0,1,2,3,\quad 0\le t\le 1.
\]
Each chart has speed \(2/(1+t^2)\le 2\) and goes from \(i^k\) to
\(i^{k+1}\). Use \(n=256\) equal subintervals in each chart. Their left
endpoints are the 1,024 distinct rational Gaussian vertices
\[
 i^k(n^2-j^2+2inj)/(n^2+j^2),\qquad j=0,\dots,n-1.
\]
Evaluate \(C\) there by integer Horner steps with a shared positive
denominator. On every subinterval starting at \(v\), the entire
actual image under \(R\) lies in the disk around \(C(v)\) of radius
\(E+2K/n\). The straight edge between the two consecutive values of
\(C\) lies in this disk too, by convexity. Round the radius upward
and \(\max(|\Re C(v)|,|\Im C(v)|)\) downward in units of \(1/(2S)\).
Strict separation proves that the disk excludes zero. Thus the
pointwise straight-line homotopy from the actual curve to the polygon
never meets zero. The last edge closes the loop by the same argument.

Multiply the whole polygon by \(2+i\), preserving winding and avoiding
vertices on the horizontal axis. For consecutive coordinates
\((x,y),(a,b)\) with opposite vertical signs, the crossing abscissa
is \((xb-ay)/(b-y)\). Count \(+1\) for an upward crossing of the
positive ray and \(-1\) for a downward one. The signs of the vertical
coordinates and of the determinant are unchanged by discarding the
positive vertex denominators. Every vertex is checked off the axis and
every vertical sign change is checked to have nonzero determinant.
This crossing sum gives the winding by tracking the jumps of a branch
of the argument cut along the positive ray. The argument principle
for polynomials therefore counts all zeros with algebraic multiplicity.

The calculation gives \(E<2.531\cdot10^{-31}\), \(K<2245.248\) and
upward-rounded displacement below \(17.541\). The smallest remaining
clearance exceeds \(13.1795\), on edge 1008. The only crossings of
the positive ray are on edges 54, 455 and 887, all with sign \(+1\).
Edges are numbered by the zero-based index of the left endpoint.

For an additional check, test real arguments \(u=z/r>0\) using
interval Horner evaluation after clearing the positive rational
denominator. Start with \(z\) in \((19/20,3/2),(2,5),(90,120)\).
Require certified opposite endpoint signs. At each refinement first
try the midpoint and then the two quarter points if necessary. Only
discard a part after verifying the sign. The three disjoint final
brackets lie outside \(|z|=r\). The winding count forces exactly one
simple real zero in each. These brackets concern the **finite**
comparison alone. A continuum homotopy preserves the total count
under its own hypotheses and does not preserve these brackets.

## A lower bound on the whole circle

Write
\[
 D(\theta)=|p(e^{i\theta})|^2=\sum_{j=0}^{81} c_j\cos(j\theta),\qquad
 c_j=(2-[j=0])\sum_{k=0}^{81-j}p_kp_{k+j}.
\]
For every product take the minimum and maximum of its four signed
corner products. This gives valid intervals for \(c_j\), including
squares of uncertain entries. Let \(\overline c_j\) denote the upper
endpoints. The geometric sum formula bounds
\(\lvert1-e^{ij\theta}\rvert\le j\lvert1-e^{i\theta}\rvert\), hence
\(1-\cos(j\theta)\le j^2(1-\cos\theta)\). Therefore
\[
 D(\theta)-D(0)\ge
 \left(-\overline c_1-\sum_{j=2}^{81}
        j^2\max(0,\overline c_j)\right)(1-\cos\theta).
\]
The code checks a strictly positive factor. The minimum is attained
at \(u=1\), and \(D(0)=p(1)^2\) is bounded below by summing the
coefficient boxes first. This works directly for all phases without
any interpolation.

The paper also states a deflated bound on the grid of 8,192 points.
For any angular subinterval of length \(2\pi/8192\), the linear
interpolation fee is at most
\[
 \frac{(22/7)^2}{2\cdot8192^2}
 \sum_{j=1}^{81} j^2\max(|\underline c_j|,|\overline c_j|).
\]
Indeed the scalar interpolation error uses the second derivative
times length squared divided by eight. The program subtracts this
positive quantity even from the direct global lower bound to check
the paper's threshold \(1300.38\).

The certified growth factor in front of \(1-\cos\theta\) exceeds
\(66425.9377\). The calculation gives
\[
 D(0)>1300.434826963502,\qquad
 \|D''\|_\infty<628591.852,\qquad
 d_D<0.046260269 .
\]
Subtracting the unrounded fee from the unrounded lower bound gives
\(D(0)-d_D>1300.388566695399\). The certificate lists the exact
fractions and all 82 integer coefficient intervals.

## The manuscript model

To check the original perturbation argument let
\[
 g(u)=-1-147u-8094u^2-118522u^3-250387u^4+
        457241u^5-118041u^6+1024u^7,\qquad
 \widehat p=u^{74}g/1024 .
\]
For each coefficient, both endpoints of its box must be within
\(1/2048\) of the corresponding model coefficient. The sum of the
82 maximum distances bounds \(|p-\widehat p|\) everywhere on the
circle. The program requires this sum below \(0.001347\).

There are opposite signs of \(g\) on each of the endpoint pairs
\[
 (-1/4,-1/5),\quad (-1/16,-1/20),\quad (10/9,2),
 \quad (3,4),\quad (111,112).
\]
In \(g(-1/80+w/64)\), the modulus of the quadratic coefficient
exceeds \(0.95\) while the sum of all other moduli is below \(0.649\).
The exact Taylor coefficients are stored in the receipt. Rouché
gives two zeros in \(|w|<1\). The resulting disk in \(u\) is disjoint
from the five real intervals. This accounts for all seven zeros.
Since \(\widehat p\) is monic, the reverse triangle inequality on
the factors gives the lower bound
\[
 (3/4)(15/16)(311/320)^2(1/9)\cdot2\cdot110
 =16.2342987060546875
\]
on the unit circle. It suffices for the Rouché transfer from
\(\widehat p\) to \(p\).

The code separately checks the Schur count in rational arithmetic.
For a degree-\(m\) real polynomial \(a\), put \(a^*=u^ma(1/u)\).
Choose \(b=a-t a^*\) with \(t=a_0/a_m\) if the constant term is
smaller in modulus, and \(t=a_m/a_0\) if larger. Check strict
inequality in every step. Since \(|a|=|a^*|\) on the unit circle
and \(a\) has no zeros there, the numerator has the same count
and no boundary zeros. In the first branch divide by \(u\) and
record one interior zero. In the other branch the leading coefficient
already vanishes. Check degree loss exactly one, normalize the result
to be monic, and stop at a nonzero constant. The receipt retains
every ratio and gap \(1-|t|\).

The coefficient distance sum is below \(0.001346366619\).
There are 78 reductions in the first branch and three in the
second. The minimum gap is exactly
\(5549828941672904865116547/438772265959031988369519676>0.0126485408\).

## Replay

The first command uses the freshly computed determinant file.
Set the path to the directory of the reconstructed data if it differs.

~~~sh
p=.venv/bin/python
d=review/gain-reconstruction/count
w=tmp/gain-reconstruction
"$p" -B "$d/wind.py" --polys "$w/fresh/polys.json" --out "$w/count/replay"
cmp "$d/certificate.json" "$w/count/replay/certificate.json"
"$p" -B "$d/test_wind.py" -v
~~~

The ten tests include multiple roots, exact degree loss in the
reciprocal, an interval reaching the contour, ill-formed inputs,
an axis vertex, signed edge crossings, positive and negative cosine
coefficients and violations of the model perturbation tests.
