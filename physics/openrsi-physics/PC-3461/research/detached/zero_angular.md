# Fixed angular constant at order zero away from the narrow strip

Orient each regular, non-affine order-zero profile by \(W=G_{xxx}/G>0\).
Use the [unit inward slope normalization](zero_divided.md) with \(c=1\),
\(g=G(0)\), \(p=P(0)\), \(w=p+D\), \(q=D/w\) and
\(K=2gq(1-q)w^2\). Write \(F=I-1\) for the
[divided shooting residual](../../UNIFORM_SHOT.md). Set
\[
 L=\tfrac{99}{100}K_0=323433/11764900,\qquad K_0=3267/117649 .
\]

**Computer-assisted theorem.** At every such match with \(0<K\le L\)
and at least one of
\[
           128g\ge1,\qquad128q\le44,\qquad128q\ge58 ,
\]
the following vector satisfies \(TF>0\).
\[
\begin{aligned}
 Tg&=g(1-g)(g-3/14),\qquad Tq=q(1-q)(q-4/11),\\
 Tw&=-\tfrac12w\{(1-g)(g-3/14)+(1-2q)(q-4/11)\}.
\end{aligned}
\]
Indeed \(TK=0\). Thus \(dF,dK\) are independent and \(K\) is a
submersion on the local solution surface. The [top band](zero_band.md)
already gives the submersion conclusion for \(K\ge L\) at all
non-affine points. Combining the two results with the
[strict bracket](zero_divided.md) leaves only
\[
         0<128g<1,\qquad44<128q<58,\qquad24<32w<27
\]
where the [fixed-slope test](zero_ridge.md) completes the proof.
This certificate is outside Lean.

## Sign of the test

Use the [divided verifier](zero_divided.md#dividing-through-the-affine-locus)
in the direction \(T\), with \(d_0=D-2(1-g)(p-g)<0\).
At a return section \(b=-r\ge4\) write
\[
  \widehat u=QG_{xx}/d_0,\qquad \widehat v=-Q^{3/2}W/d_0,\qquad
  h=b\widehat v/\widehat u,\qquad a=-bA,\quad d=b^2d_0\widehat u.
\]
The regular cap forces \(\widehat v>0\), \(h\in[-4,-3]\) and
\(\widehat u<0\). For fixed-section variation \(\delta\), set
\(Z=\max(|\delta G|,|\delta a|/8,|\delta d|/20)\).
The code adds \(-\delta r/r'\) times the field to the fixed-time
variation before computing these terms. In particular
\(\delta d=b^2(d_0\delta\widehat u+\widehat u\,\delta d_0)\).
At a successful tangent test \(|a|<2,\ |d|<3\) and
\[
 b\,\delta\widehat v-h\,\delta\widehat u+12|\widehat u|Z<0 .
\]
The first two terms equal \(\widehat u\,\delta h\). Consequently
\(\delta h>12Z\).

The tested cut occurs **before** \(b=32\) along every regular return.
Let \(r_c,G_c\) denote the interval centres at the start of the last
step and put \(y=\max(0,-r_c)\).
The code steps only when the upper bound on \(r\) exceeds \(-4\)
and the radii of \(r,G\) are at most \(3,.4\). Thus \(0\le y<7.01\),
the actual \(r\) starts at least at \(-y-3\), and \(G_c\ge-.4\).
The step size is at most \(.321/(.83+.59y)\), allowing for rounding.
Since \(r'\ge-2-r^2/2\) on a match, reaching \(-32\) requires at least
\[
 \int_{y+3}^{32}\frac{2\,dz}{4+z^2}
 \ \ge\ \frac{18}{13}\left(\frac1{y+3}-\frac1{32}\right)
 \ >\ \frac{.321}{.83+.59y}.
\]
For the last inequality clear positive denominators and check the
concave quadratic at \(0,7.01\).

Now apply the [right-end cone](zero_interval.md#a-right-end-test-well-before-the-standard-return-section)
along the matched cap. Its bounds \(|a|<4.5,\ |d|<6\) hold from
the tested cut onward. The inequality \(\delta h>12 Z\) persists
up to \(b=32\) by the forward differential inequality of that proof.
At \(32\) the analytic inverse constructs the regular right variation
with the same \((\delta G,\delta a,\delta d)\). Its \(\delta h_R\)
obeys \(|\delta h_R|\le12 Z\) by the same cone, since the remaining
segment is a subsegment of the cap with those bounds. Differentiating
the lifted angle at this match gives
\[
          TF=\frac{\delta h-\delta h_R}{32\pi(1+(h/32)^2)}>0.
\]
The same sign argument applies to \(R=w\partial_w/16\) in the
[radial replay](zero_divided_replay.txt), so the projection to
\((g,q)\) is locally a graph with strict decrease
\[
    \big((Tg)\partial_g+(Tq)\partial_q\big)\log K=-TF/(8RF)<0 .
\]
This last formula uses the lift \(T-(TF/RF)R\) tangent to the graph.

## Reproduction

The [driver](zero_angular.cpp) selects the fixed-\(K\) direction in
[the common integrator](zero_divided.cpp). It rejects an input by
the angular bound only if the lower enclosure exceeds the binary64
literal \(.027499>L\). All panels allow the
[high-peak exclusion](zero_peak.md). The initial series checks include
the directional bounds on \(g,a_0,d_0\) required for the
[Cauchy and arithmetic estimates](zero_interval.md#cover-and-arithmetic).
The same arithmetic applies to the divided states.

The first four numbers after each PASS in the [recorded run](zero_angular_replay.txt)
are closed endpoints for \(128g\) and \(128q\). These panels exhaust
the claimed region since \(g<1/2,\ q<2/3\). Each pair of unit
intervals in these scaled coordinates uses 54 intervals for \(w\)
covering \([0,16]\). Each bisection retains both endpoints.
The 23 panels partition 5,490 unit squares up to their shared edges.
They start with 296,460 boxes and finish with 7,574,816 leaves at
depth at most 27. Of these, 2,815,637 pass the strict derivative
test. These are box counts, and a box passing the test need not
contain a solution.

A fresh run of all 23 panels through the shared integrator reproduced
the original fixed-\(K\) record byte for byte.

From the problem root run

~~~sh
clang++ -std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread research/detached/zero_angular.cpp -o /tmp/pc3461-zero-angular-check
/tmp/pc3461-zero-angular-check 8
~~~
