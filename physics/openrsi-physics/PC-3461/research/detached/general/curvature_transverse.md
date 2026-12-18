# Testing fixed curvature across a zero-constant face

Use the [fixed initial curvature direction](curvature_extremes.md)
\(X=\partial_P+2(1-g)\partial_D\) in the raw unit-slope jets
\(g,P,D\), where \(K=2gPD\). Here we study the limiting faces with
\(g>0\) and exactly one of \(P,D\) positive. Along \(X\), \(K\)
increases even at the limiting cap. The derivative must therefore
include the angular equation that vanishes on the base cap.

## 1. A cone including the missing angular direction

Use the [physical system](../../../MIDDLE_FLOW.md#2-what-is-propagated)
in time \(T=\sqrt2s\), \(dx/ds=\sqrt Q\). Write \(P(x)\) for
pressure, \(L=P(x)/G\), \(J=K/(G^3L^2)\), \(p=(\log(G^3L))'\),
\(H=(\log L)'\), \(R=(\log\sqrt Q)'\), \(Z=(p^2+pH+H^2)/3\).
The equations are
\[
\begin{aligned}
 R'&=1/2-(L+J)/4-R^2+Rp-Z/2,&p'&=Rp-Z,\\
 L'&=LH,&H'&=1-L+J/2-RH,&J'&=-J(p+H).
\end{aligned}
\]
On a limiting cap \(J=0\) at every positive time, even on the
face where the initial pressure vanishes. Its variation need
not vanish.

Apply the [positive equilibrium block](../../../TAIL_FACES.md#positive-equilibrium)
with scale \(k=1\). Set
\[
 a=L-1,\quad b=H,\quad w=R-1/2-p/3+(a-2b)/12,\qquad
 N(a,b)^2=(a+b/4)^2+15b^2/16.
\]
If a stable base cap reaches \(\max(|p|,|w|,N(a,b))\le0.05\)
it stays in the \(0.051\) block for all later times by the
cited result. At the cut test
\[
              \delta p>\max(|\delta w|,N(\delta a,\delta b),8|\delta J|).
\]
The cone persists with positive growth. In fact the original
lower growth rate of \(0.5-2(2.7)(0.051)>0.22\) for \(\delta p\)
is unchanged. The new terms in the other equations are
\(-\delta J/3\) in \((\delta w)'\) and \(+\delta J/2\) in
\((\delta b)'\). Since \(N(0,v)=|v|\), the competing upper
rates on the first two faces of the cone are at most
\[
          -1+12(0.051)+1/24,\qquad -1/4+5(0.051)+1/16.
\]
On the remaining face use \(|p|+|H|\le2.04(0.051)\). All
three upper rates are strictly below \(0.22\).

This fixes the orientation of the stable residual as well.
In the late-cut variables \((R,L,H,p,K)\), \(G\) is locally
determined by \(6G=4-L-J+4Rp-2Z\) and \(J=K/(G^3L^2)\).
The stable graph for \(p\), at fixed \(K\), has derivative zero
in \(R,L,H\) at \(E_+\), since the linearized \(p\) equation
there is \((\delta p)'=\delta p/2\). The graph derivative in
\(K\) stays bounded. Along the transported cone
\(\delta p\to+\infty\) and \(\delta R,\delta L,\delta H=O(\delta p)\),
while \(\delta K\) is constant. Thus actual minus stable velocity
has positive derivative on all sufficiently late cuts. This is
the same sign on any defining graph cut by flow invariance and
the positive orientation of graph defining functions. An initial
cut at fixed \(x\) only changes a transported tangent by a
multiple of the flow, annihilated by the stable normal.

## 2. Axis and interval calculation

The [checker](curvature_transverse.py) specializes the
[face proof](../../../verify_tail_faces.cpp) in memory. Its
source option prints the complete translation unit. The two
positive jets are \(r,r\theta\) in the order below.

| Sector | Larger jet \(r\) | Smaller jet \(r\theta\) |
|---|---|---|
| 0 | \(g\) | \(P\) |
| 1 | \(P\) | \(g\) |
| 2 | \(g\) | \(D\) |
| 3 | \(D\) | \(g\) |

The same radial bounds, scalar series, state derivative columns
and state exclusions apply. Append a zero fifth entry to each
initial state and state derivative. At the first positive cut
compute the tangent by a second scalar series evaluation. Keeping
the same scale \(r\) in the series, perturb the initial raw jets
by \(rX\). In the [scaled axis
series](../../../TAIL_FACES.md#4-reaching-the-first-cut-from-the-axis)
this adds \(\eta\) and \(2(1-g)\eta\) to the two pressure and
curvature inputs \(P/r,D/r\). Differentiate in \(\eta\) at
zero. The same coefficient majorant is used, with the derivative
weight \(1/32\), keeping the certified tails of \(Y,W\) too.
At the cut form
\[
\begin{aligned}
 F &= G_x/G,\quad C=G_{xx}/G,\quad q=\sqrt{Q/2},\\
 L &= 2(1-G)+Q_xF+Q(C-F^2),\\
 L_x &= (4G-2)F+2Q_x(C-F^2)
               +Q(G_{xxx}/G-3CF+2F^3),\\
 R &= Q_x/(4q),\qquad H=qL_x/L,\qquad p=H+3qF,\qquad
 J=2gPD/(G^3L^2).
\end{aligned}
\]
The second line is the pressure identity and the third follows
from \(Q_{xx}=6G-2\). This conversion differentiates the physical
equations even when the perturbed data leave the face. For
\(r=0\) enclosures or a failed tangent initialization only state
exclusions may succeed.

The first column of the five-dimensional frame is the tangent
center with zero state radius and unit tangent weight. The
next two columns are the original radial and angular state
columns with zero tangent weights. The other two complete the
frame, verified by interval inversion. The offset and tangent
errors use respectively the mean-value state enclosure and the
direct interval for the initial \(rX\). Normalization divides
by a **positive** first-coordinate lower bound throughout.

Subsequent Taylor steps use the system of §1, with the extra
two linear and two bilinear terms also included in the absolute
remainder sums. The base state still has \(J=0\) exactly, so its
exclusion tests can use that equality. Angular rescaling, the
vertex cone and the double-end cone are unused. This uses the
same [arithmetic assumptions](../../../TAIL_FACES.md#7-replay-and-rounding).
The new frame sums have five terms. Added terms in the step
have exact dyadic coefficients, with the same degree 13 and
the same bounds of 100 operations on a signed accumulation path
and 4096 for the positive tail sums. The added scalar divisions
in the cut conversion use direct interval operations.

## 3. Coverage

The [algebra checks](curvature_zero.py) verify the first integral,
the pressure conversion and the cone margins. Use Python 3 and
Clang C++20 from the repository root. In the row
arguments the first two integers denote the sector range, stop
excluded. The next two are the closed \(\theta\) endpoints in units
of \(1/64\). Each replay prints diagnostics followed by a pass line
only after all tasks have finished successfully.

For \(D=0,\ 1/64\le P/g\le64\) the observed result is **\(X\Phi>0\)**
on every stable cap, including the homogeneous one.

~~~sh
python3 -B research/detached/general/curvature_transverse.py --rows 0 2 1 64 --jobs 4
~~~

~~~text
PASS g>0 transverse (126 angular intervals, 128428 accepted axis boxes).
~~~

For \(P=0,\ 1/32\le D/g\le64\) all 125 indicated angular rows
also passed, again giving **\(X\Phi>0\)**. The row checker was run
as part of larger sweeps. The following table reports the
individually successful rows of those runs. Each row has full
radial coverage. The node counts sum the diagnostic field
**nc**, including interior subdivision nodes.

| Sector | Closed \(\theta\) interval | Successful rows | Axis tree nodes |
|---|---|---:|---:|
| 0 | \([1/64,1]\) | 63 | 155,005 |
| 1 | \([1/64,1]\) | 63 | 102,171 |
| 2 | \([2/64,1]\) | 62 | 1,924,246 |
| 3 | \([1/64,1]\) | 63 | 1,932,963 |

The larger sweeps were stopped after the indicated rows finished.
They did not establish the additional sector 2 row
\([1/64,2/64]\). The default replay combines the 251 completed
tasks. To reproduce just the two B sectors, run

~~~sh
python3 -B research/detached/general/curvature_transverse.py --rows 2 3 2 64 --jobs 4
python3 -B research/detached/general/curvature_transverse.py --rows 3 4 1 64 --jobs 4
~~~

An extra trial at \(1/64\le D/g\le1/32\) in sector 2 exhausted
a subdivision budget on some subintervals and is excluded.
Both tails beyond the tabulated ranges still need analysis. The [vertex asymptotics](curvature_zero.md)
give strict signs near the vertices without numerical widths.

The conclusion also holds near each covered cap at sufficiently
small positive \(K\). For a sequence of non-affine matches with
incoming left jets approaching such a cap, \(n\to\infty\) and
\(K\to0\), the exact strict sign \(-W_R\mathcal D>0\) follows
by [the face matching equation](../../../TAIL_ZERO.md#analytic-one-sided-test-on-a-face)
and [orientation](curvature_extremes.md). Indeed \(\Phi\) is
analytic in the two nonvanishing jets and \(K\), and in those
coordinates \(X\) remains bounded. The first derivative of the
correction tends to zero since \(d(K)\) stays positive and \(d'\)
bounded. At the affine cap the angular lift uses the divided
initial mode, as in the cited equation.
