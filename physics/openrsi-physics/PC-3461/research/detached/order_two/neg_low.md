# Order two at the negative inward end, lower q band

Assume \(\Lambda=-1,\ c=1,\ 0<K\le 1/256\), with axes ordered and
the endpoint slope ratio free. Suppose the
[central flux](../positive_orders/axis_warp.md#selecting-the-end-by-a-flux-at-the-central-maximum)
selects the end with negative inward \(W=G_{xxx}/G\). Call it the
left end. Use the [initial data and sign convention](axis.md)
of the first sweep. At the other end the inward sign is positive.

**Computer-assisted result.** The 18 previously unresolved squares
in the following two rectangles satisfy the one-end criterion.
\[
 \begin{array}{cc}
  0\le128g\le1 &84\le128q\le90,\\
  1\le128g\le2 &83\le128q\le95 .
 \end{array}
\]
The first sweep and this supplement together leave just the 48
squares in \(128g<3,\ 128q>112\) for this choice of end.
The [upper supplement](neg_high.md) covers those 48 squares.
This result is outside Lean.

## A necessary test from the opposite end

Suppose the derivative of the divided shot at fixed \(K\) vanishes
in every direction in both presentations of a non-affine match.
The [positive-end theorem](positive.md) applies independently of
the flux choice. Thus the warp \(g_R\) at the right axis satisfies
\(g_R<1/4\). We derive two lower bounds for it from a sample in
the left integration. Neither involves the relative scale of the
two slopes, since changing the normalization preserves \(G\).

Use \(dx/ds=\sqrt Q,\ b=-Q_x/\sqrt Q,\ A=\sqrt QG_x,\ U=QG_{xx},
V=Q^{3/2}W\), so that
\[
 G_s=A,\quad A_s=-bA/2+U,\quad b_s=b^2/2+2-6G,\qquad
 U_s=-bU+GV,\quad V_s=3bV/2-10U.
\]
Below, symbols without an argument in a bound are values at the sample.

### Late section

If \(b\ge3\), then
\[
 g_R\ge G - \frac{2\max(0,-A)}{b}+\frac{2U}{b^2-6}.             \tag{1}
\]
Indeed \(b\) increases to the endpoint since \(G<1\).
The [regular cap inequalities](../zero_interval.md#a-right-end-test-well-before-the-standard-return-section)
give \(U<0,\ 2\le bV/U\le6\). Put the sample at \(s=0\).
At each subsequent time the logarithmic derivative of \(-U\)
is at most \(-b+6/b<0\) using the initial \(b\).
Thus the integral of \(-U\) is at most \((-U)/(b-6/b)\).
The integrating factor for the \(A\) equation gives
\[
 -A(s)\le\max(0,-A)e^{-bs/2}
       +\int_0^s e^{-b(s-\sigma)/2}(-U(\sigma))\,d\sigma .
\]
Integrating and using \(\int_0^\infty e^{-bs/2}\,ds=2/b\)
proves (1).

### Earlier section with decreasing warp

Suppose the sampled quadrant index has reached five, counting from
zero as in [the first sweep](axis.md#common-exclusions-and-the-direct-derivative),
and \(A<0,\ b\ge2,\ G\le1/2\).
On a match the last lobe then has \(U,V<0\) to the right axis.
In fact the last index can first be forced only by excluding index four,
which has the same sign of \(V\) and allows \(U=0\).
The derivative \(G_x\) stays negative and \(G\) decreases, so \(b\)
increases. For \(h=bV/U\),
\[
 \frac{h_s}{b}=-10+3h+(2-6G-Gh)h/b^2 .
\]
At \(h=14/5\) this is at most \(-1/5\). At \(h=5\) it is at
least \(5/8\). Since \(h\to10/3\) at the axis, both barriers hold
strictly, \(14/5<h<5\). In particular
\((\log(-U))_s=-b+Gh/b<0\) throughout the segment.

Set \(C=6G-2,\ C_+=\max(0,C)\). Take a positive \(a\) and
\(t=a/b\) with \(1-a+Ct^2/2<0,\ H=1-C_+t^2/2>0\).
Then
\[
             g_R\ge G+At+Ut^2/H .                             \tag{2}
\]
To see this, use distance \(y\) from the sample in units of its
\(\sqrt Q\), writing \(Q\) in units of its sample value so that
\(Q(0)=1,\ Q_y(0)=-b,\ G_y(0)=A\).
Let \(L>0\) be the distance to the axis. The inequality
\(Q_{yy}=6G(y)-2\le C\) gives \(Q(y)\le1-by+Cy^2/2\)
and therefore \(L<t\). The same second derivative bound gives
the lower comparison with matching endpoints
\[
  Q(y)\ge (1-y/L)(1-CLy/2)\ge (1-y/L)H .
\]
Since \(U\le U(y)<0\), integration of \(G_{yy}(y)=U(y)/Q(y)\)
yields
\[
 g_R=G+AL+\int_0^L (L-y)\,\frac{U(y)}{Q(y)}\,dy
       \ge G+AL+UL^2/H\ge G+At+Ut^2/H .
\]
The verifier tries five binary values of \(a\), testing the required
strict inequalities with enclosing arithmetic.

## Reproduction

The [driver](neg_low.py) builds three variants of the
[previous left verifier](axis.cpp) with the bridge enabled.
BASE uses it unchanged. LATE inserts [the extra checks](neg_low.hpp)
for (1) at the start of the return tests. EARLY uses both estimates,
the two ratio barriers and a larger weight of 256 for bisection
of the tilted coordinate. The latter changes only the order of
subdivision. Each mode retains all 56 closed starting intervals
per square and the same certified step numerator .334.

The integrations finished with 1,856,492 terminal boxes, including
847,909 conditional exclusions and 1,670 strict derivative tests,
with 190,956,994 sampled states and greatest depth 32.
The [record](neg_low.txt) prefixes each pair of original output lines
with the build name. The first BRIDGE count also includes exclusions
by (1) or (2). Each such exclusion precludes a vanishing angular
differential at both ends. It need not preclude an actual solution.

From the PC-3461 directory run

~~~sh
python3 -B research/detached/order_two/neg_low.py --records-only
python3 -B research/detached/order_two/neg_low.py --jobs 6
~~~

Both commands check the inherited record partitions, the new constants
and the 18-square tiling. The second additionally repeats all 18
integrations. For a full replay of the dependencies run
[the earlier sweeps](README.md#reproduce-the-checks) as well.
