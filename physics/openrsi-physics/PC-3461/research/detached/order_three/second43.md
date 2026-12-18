# A comparison across the second zero

This is the negative inward sign at order three with ordered axes,
free endpoint slope ratio and \(0<K\le 1/2048\). The [checker](second43.py)
uses the central-flux presentation on the left and makes **no flux
assumption on the right**. Both axes have negative inward \(W=G_{xxx}/G\),
so the inward normalizations \(\lambda=G_{xx}(0)\) are both positive.
Use the [reverse-test notation](zerolimit.md), in particular
\(A=G_s,\ r=Q_x/\sqrt Q,\ U=QG_{xx},\ V=Q^{3/2}W,\ H=GP\),
\(u=U/\lambda,\ v=-V/\lambda\), and \(dx/ds=\sqrt Q\). Put \(b=-r\).

## Test

Consider the lobe between the first and second interior zeros,
where the physical \(V\) is positive in the left chart. Suppose a cut has
\[
 G>.65,\quad b>2.35,\quad 0<A<.17,\quad 0<U<.14,\quad Z^\top M Z>0.
\]
Use the [extended form](../positive_orders/limit_cone.md) at fixed \(Q\),
with \((\delta g,\delta p,\delta D)=(-g,2p,-D)/16\) and the same
correction as in [the first reverse node calculation](zerolimit.md#the-first-reverse-node-and-test-2).
At this cut or a subsequent sample on the **same lobe** require
\[
                 G>.80,\qquad b>1.90,\qquad GH<3/128 .
\]
Then on any matched profile the angular differential is nonzero.

Indeed \(G_{xxx}>0\) up to node two, so \(G_x,G_{xx}>0\) persist.
The [energy argument](zerolimit.md) keeps \(b>1.77\) from the high
sample through the node. At equality the energy would give
\(6G-4<b^2/4<.80\). The same energy gives \(t=(\log GH)_s<0\)
there. Thus the target in **right inward** coordinates, again node
two, would satisfy
\[
                 G>.80,\quad A<0,\quad r>1.77,\quad GH<3/128 .
\]
Now \(t>0\) at the target and on its entire preceding interior interval
by concavity in \(x\). Thus \(GH<3/128\) throughout this prefix.
Also \(r>-2\) and \(G\ge 2/3\) requires \(r>0\), as in the
[common reverse exclusions](zerolimit.md#common-reverse-exclusions).

## Excluding high initial warp analytically

Write \(g=G(0)\) in the reverse chart. We exclude every
\(g\ge15/16\). Work up to the first descent to \(4/5\) or the target,
whichever comes first. Here \(Q_{xx}=6G-2>0\) and \(Q_x>0\). With
\(m\) the minimum of \(G\) on the prefix to the current point,
integration of \(2Q_xQ_{xx}\) gives
\[
        1+(12m-4)Q\ \le Q_x^2\le 1+8Q .
\]
At a stationary point with \(4/5\le G\le15/16\), writing \(a=A/G\),
\[
       a_s=2G-2+GH/G^3<0 .
\]
Hence either \(m\ge15/16\) or the minimum occurs at the current point.
In the first case \(12m-4>8-8/7\). In the second case
\(12G-4>8G-8/7\). In both cases the mode potential
\(\mathcal V=35G/2-5/2-35r^2/16\) is negative.
The function \(Y=-Q^{1/4}V\) satisfies \(Y_{ss}+\mathcal VY=0\).
Both \(Y,Y_s\) start positive just inside the axis and remain positive.
In particular there is no node, and
\(Y_s=Q^{1/4}(10U+5rV/4)>0\) forces \(U>0\).

A descent to \(4/5\) must therefore occur before the target.
Until then \(G_x\) is increasing and starts at \(p-2g(1-g)\).
Since \(15/16-2(15/16)(1/16)(3/5)>4/5\), this descent occurs at
\(x>3/5\). There \(Q\ge x+(7/5)x^2>1\) and consequently \(r<3\).
This bound persists by \(r_s=6G-2-r^2/2\).
No turn back up is possible before \(G=.70\), since
\(2G-2+3/(128G^3)<0\) on \([.70,.80]\).
The [descent comparison](first43.md) starting at .70 now
precludes recovery to the target. It uses the bound on \(GH\),
positive \(t\) throughout and a later high target with positive \(r\).
The sign of the mode and its node count do not enter that descent.

## The other right axes

The [reverse records](second43_reverse.txt) tile \(0\le128g\le120\),
\(0\le128q\le128\). They use the [degree-22 initial bounds](../zero_faces.md)
and the [divided variation](../zero_divided.md). Here
\(p=(1-q)w,\ D=qw\) and \(K=2gq(1-q)w^2\). At the axis use
\(g^2p<3/128\), \(\lambda=D-2(1-g)(p-g)>0\), and the usual bounds
on \(w,p,D\). Definite signs less than .80 apart in \(s\)
track the number of [mode zeros](middle.md#counting-the-zeros).
A missed count or passage through the second zero without a decision
returns an unresolved box for subdivision. A depth failure aborts the run.

Before the first reverse node, \(U\le0\) and \(A<0\) imply that \(G_x\)
decreases until that node, then lies below a negative chord by convexity
until the target. This excludes \(G<.80\). On the next lobe, \(U\ge0\)
or \(A<0\) implies \(A<0,\ G>.80\) up to the target by the same
monotonicity or chord argument. Then \(r<1.77,\ r_s<0\) is impossible,
since at a zero of \(r_s\) one has \(r_{ss}=6A<0\).

For every case left by these exclusions the reverse cover gives
a cut between the first and second reverse nodes with
\[
            G>.80,\quad 2.35<r<2.83,\quad 0<V<2,\quad Z^\top M Z<0 .
\]
On reversal to the global orientation the physical \(V\) here is
negative, and the \(A,b,V\) variation entries change sign. Exactly
one zero lies between the cuts. The [extended comparison](../positive_orders/positive_end.md#extended-bounds)
applies as in [the earlier reverse calculation](zerolimit.md#the-first-reverse-node-and-test-2),
since \(.80>(2.35^2+4)/12\). The opposite strict quadratic signs
contradict proportionality of the corrected variations at a critical
match. This proves the test.

## Forward use and reproduction

The [forward records](second43.txt) cover \(0\le g\le 2^{-20}\)
in columns 98 and 99. Each row is \(j,m,n,h,w_{\rm weight},q_{\rm weight}\),
the two angular endpoints, then the [weighted solver](lowhigh.md) counters
starting with the four mesh indices. The tilted grid widths are
\(1/(128m),1/(128n)\). The first-rank trial and forward difference
in \(g\) only select slopes. The proof checks the clip and uses
outward enclosures throughout. The large radii 6 and 16.5 in the
initial \(w\) mesh are excluded before splitting by the strip bound
and the tilt clip. All split radii are powers of two. The C++ bisection
guard requires radius at least \(2^{-45}\) before splitting, so even
with the depth cap of 65 the endpoints are dyadic with denominator
at most \(2^{46}\), and \(49\cdot2^{46}<2^{53}\).
No claim about solutions at \(K=0\) is made.

From the project root run the following commands with assertions enabled.

~~~sh
python3 -B research/detached/order_three/second43.py --records-only
python3 -B research/detached/order_three/second43.py --jobs 8
~~~

The 30 reverse panels used 56,455,954 states and 384,185 quadratic
comparisons. The 70 forward panels used 55,643,976 states.
The verification is computer-assisted and outside Lean.

