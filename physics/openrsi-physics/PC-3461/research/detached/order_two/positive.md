# Which order-two profiles could be angular critical points?

Take ordered axes, negative cosmological constant, \(\Lambda=-1,c=1\),
and \(0<K\le 1/64\). Normalize the axis with positive inward
\(W=G_{xxx}/G\) to unit inward slope of \(Q\). There is exactly one
such end at order two. Write
\[
 g=G(0),\quad p=P(0),\quad D=K/(2gp),\quad
 w=p+D,\quad q=D/w,\quad K=2gq(1-q)w^2.
\]
The [one-end criterion](../README.md#only-one-end-needs-to-pass-the-test)
uses the divided shot \(F=I-3\). A nonzero derivative at fixed \(K\)
in **either** presentation proves regularity and angular submersion.

## Necessary conditions

Suppose a non-affine order-two match fails the criterion at both ends.
Its positive end must be in the [saved boxes](positive_boxes.txt.gz)
and obey all the following inequalities.
\[
\begin{gathered}
 g<1/4,\quad G_x(0)=p-2g(1-g)>1/7,\quad p>6/25,\\
 w>19/32,\qquad w+g>45/64,\qquad w+4g<21/8 .                    \tag{1}
\end{gathered}
\]
In particular even a flat or decreasing initial warp in this
presentation excludes angular criticality. The following restrictions
use both the warp and the angular level.
\[
\begin{array}{ll}
 q>3/32 &\Longrightarrow\quad g\le39/512,\quad g<7K,\quad .64<w<1.55,\\
 q>7/32 &\Longrightarrow\quad g<5K,\\
 g>5/64 &\Longrightarrow\quad q\le3/32,\quad q<9K.
\end{array}                                                     \tag{2}
\]
There is a further alternative
\[
       12p^2>5 \quad\text{or}\quad 5g^4<6K .                   \tag{3}
\]
If the [central flux](../positive_orders/axis_warp.md#selecting-the-end-by-a-flux-at-the-central-maximum)
selects this end, \(2g^4p^2<K\), so in both cases \(g^4<6K/5\).
The [negative-end argument](axis.md) adds independent restrictions
for \(K\le1/256\) if the central flux selects the negative end.
No flux hypothesis enters (1)–(3).

These necessary conditions describe possible failures of the derivative
test. They apply at an angular maximum of any detached component inside
the stated range. Other points of the same component need not satisfy them.
This computation does not show that any of the boxes contain a match.

## The initial cover

The [upper proof](upper.md#one-sign-suffices) gives \(g<1/2, q<2/3\)
and \(w<48\) from \(\lambda=G_{xx}(0)<0\), energy and the jet bound.
Use the same tilted cover on 64 by 86 closed squares of side \(1/128\).
The [lower sweep](positive.cpp) uses the direction
\[
 (\dot g,\dot q,\dot w)=(-g,-3q(1-q),(2-3q)w)/16 ,
\]
which annihilates \(K\) and \(g^2p\). Use the
[degree-22 initialization](../zero_faces.md) with the tilted
input columns, then the [divided flow](../zero_divided.md)
with step numerator .334. The [step bound](../positive_orders/README.md#3-interval-cover-and-arithmetic)
allows numerators up to .42.

Apply the sign sequence and ordinary cap derivative test of the
[upper proof](upper.md#keeping-track-of-order-two). In the last
quadrant with \(A,U,b>0\), the sign of \(B=b_s\) and the bound
\(V/U<3\) for \(b\ge9/4\) used for two early exclusions follow from
[the monotonicity argument](upper_cone.md#persistence-of-the-cut-estimates).
The optional quadratic test never accepted a box in this sweep.
The driver checks this directly. Every inconclusive calculation,
including an arithmetic failure, causes subdivision or a saved box.
The finest bisection depth recorded is 18. Endpoint identities are
checked on every split.

The [336 panel records](positive_counts.txt) partition all 5,504
squares. Of 6,492,494 leaves, 64,941 passed the strict derivative test.
The procedure recorded **2,976,985 unresolved leaves** in 1,278
squares before the following independent checks. Their union has
volume \(73664115/2^{33}\) in \((g,q,w)\), since the change of
coordinates has determinant one. This volume depends on coordinates.
It gives no estimate of the fraction of solutions left to classify.

## Additional tests and the bounds

A [second cover](positive_phase.txt) checks every box in
\(1/4\le g\le1/2,\ 0\le q\le3/32\), with the upper solver's
phase check enabled and its earlier return test disabled.
It uses the full 56 intervals in the tilted coordinate on each
square. The angular variation bound prevents a trajectory of
order zero from passing as one with two unsampled nodes.
The [supplemental slabs](jets.txt) use [zero tilt](jets.cpp) and
ordinary \(w\) intervals of width \(1/64\) at small \(g,q\). Both
checks cover \(0<K\le1/64\), using the closed range at zero for
exclusion only.

Here is how to check the consequences exactly. Each line of the
[compressed file](positive_boxes.txt.gz) has seven integers
\((m,i,j,a,b,k,l)\). The first indexes the panel starting at zero.
Write \(d\in\{1,2\}\) for the first integer in that panel's record.
The line represents
\[
  1024g\in[i,i+d],\quad 1024q\in[j,j+d],\quad
  8192z\in[k,l],\quad
  w=z+\frac a{2048}(g-g_0)+\frac b{2048}(q-q_0)
\]
with \(g_0=(8\lfloor i/8\rfloor+4)/1024\) and likewise for \(q_0\).
Each line joins adjacent intervals of width \(d^3/8192\) in \(z\).
There are 52,735 lines. These are exact unions of closed boxes.

The [checker](positive.py) computes the minimum and maximum of
\(2^{21} w\) by choosing the appropriate endpoints. All lines with
\(i\ge256\) lie in the second cover. The remaining lines have
\(i+d\le256\). Any part where one of the three strict bounds on
\(w\) in (1) could fail is enclosed in a supplemental slab. For
\(p\), use the larger of the line's lower bound on \(w\) and
\(45/64-(i+d)/1024\), times \(1-(j+d)/1024\). Subtract the upper
bound on \(2g(1-g)\) at the right endpoint to check \(G_x(0)\).

For (2) the checker uses \(K/g=2q(1-q)w^2\) or
\(K/q=2g(1-q)w^2\), bounding each factor separately from below.
All three implications are checked on any line that can intersect
the respective strict hypothesis, including lines ending exactly at
a neighboring grid boundary where relevant.

For (3) the lower bound on \(p\) gives \(12p^2>5\) on 18,334
of the 43,851 remaining lines. On each of the other 25,517 lines
the lower bounds for \(q,1-q,w\) and the upper bound for \(g\)
give \(12q(1-q)w^2>5g^3\), which implies \(6K>5g^4\).

## Replay

From the project directory run

~~~sh
python3 -B research/detached/order_two/positive.py --jobs 8
~~~

With the option <code>--records-only</code> the driver checks arithmetic
constants, the partition, saved intervals, integer totals and all bound
implications. A full run also compiles the three executables with strict
floating-point flags, repeats the integrations and compares all counts
and all outstanding intervals. The panel columns after \(d\) are
the bounds on \(128g,128q\), the number of initial intervals, splits,
initial exclusions, escapes, nodal exclusions, end exclusions, derivative
successes, maximum depth, sampled states, quadratic successes and saved
leaves. The last two columns distinguish this file from the earlier
upper records. The proof is computer-assisted and outside Lean.
