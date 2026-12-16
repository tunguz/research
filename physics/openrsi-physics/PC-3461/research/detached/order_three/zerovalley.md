# Two obstructions to recovery from a low warp

These tests apply to either shooting orientation of a regular
non-affine profile with \(K>0\). There is no order assumption.
Use \(dx/ds=\sqrt Q,\ A=G_s,\ a=A/G,\ b=-Q_x/\sqrt Q=-r\),
and \(L=P/G,\ J=K/(GP^2),\ t=(\log(G^2P))_s\).
A target is a later point with \(G>.80,\ r>0\). Two consequences
of the [energy identity](reversal.md#flux-selected-axis) are
\[
 b_s=2-6G+b^2/2,\qquad
 a_s=2-4G+\tfrac12ba-3a^2+(3a-b)t-t^2-J
     <2-4G-ba-\tfrac34a^2+\tfrac14b^2.
\]
Indeed \(a_s=2G-2+L+ba/2\), and completing the square in \(t\)
gives the inequality. All the displayed comparisons use the
unscaled warp \(0<G<1\).

## A steep descent

A target is impossible following a sample with
\[
 G\le4/5,\quad r\le12/5,\quad A\le-4G/5,\quad G-r/10\ge1/50.
\]
At a putative target the energy gives \(t>0\), since \(6G>4\)
and \(r>0\). By [concavity in the volume coordinate](../../../FIXED_AXIS.md#2-locating-the-high-orders)
the same is true throughout the preceding segment. While \(a\le-4/5\),
\(G\) decreases, so \(r\le12/5\) persists by the strictly negative
derivative at that boundary. We have \(a>-29/25\), since otherwise
\(3a-b<0\) and
\(6G-4+L+J=(3a-b)t-t^2-3a^2<-4\).
At \(G+b/10=1/50\) it follows that
\[
 (G+b/10)_s>-\tfrac{44}{25}G+\tfrac15+\tfrac1{20}b^2
             =.1648+.176b+.05b^2>0.
\]
At \(a=-4/5\), \(3a-b\le0\) implies
\(a_s<.08-4G-.4b\le0\). Thus the three barriers persist by first
contact, and \(G\) cannot increase to the target.

## Comparison when the velocity is nonpositive

For each entry \(n_i\), \(-8\le i\le12\), of [the table](zerovalley.hpp),
the following also precludes a target
\[
 A\le0,\qquad r\le i/8,\qquad G\le n_i/1024 .
\]
For example \(A\le0,\ r\le0,\ G\le9/64\) suffices. We compare
in increasing \(b\) while \(G<1/4\). At \(b\ge9/8\) and \(G\le1/4\),
the [terminal test](orient_energy.md#proof) with parameter zero
forces \(b\) to increase thereafter. This rules out \(r>0\) at the
target.

The [rational checker](zerovalley.py) starts at \(b_0=-i/8\)
with upper bounds \(g=n_i/1024,\ \alpha=0\) on \(G,a\).
Each step of width \(h=1/128\) constructs nondecreasing bounds,
so a sample starting at a larger value of \(b\) may join the comparison
wherever it starts. Let \(x,y\) be the minimum and maximum squares
of the two endpoints of the step starting at \(b_0\). Zero is
a grid line. Put
\[
 w=g+h,\quad D=2-6w+x/2,\quad
 E=-b_0\alpha+\max(0,-b_0)/16-3\alpha^2/4+y/4.
\]
The code checks \(D>0\). While \(G\le w\) a line in \(b\) of
slope
\[
 z=\max\left(0,\ \max_{c\in\{0,w\}}
                  \frac{2-4c+E}{2-6c+x/2}\right)
\]
starting at \(\alpha\) bounds \(a\) from above. At a contact with the
line we have \(\alpha\le a\le\alpha+1/16\) by the check \(hz<1/16\).
The numerator bounding \(a_s\) is then at most \(2-4G+E\).
For a positive numerator we may replace the denominator by
\(2-6G+x/2\), and a linear fractional function with positive
denominator takes its maximum at an endpoint. Negative numerators
need only \(z\ge0\).

Round \(\alpha+hz\) up to \(\alpha'\) on a mesh of width
\(2^{-42}\). Integrating \(d\log G/db\le\alpha'/D\) and using
\(e^v\le1/(1-v)\) for \(0\le v<1\) gives the next bound
\(g'=g/(1-h\alpha'/D)\), rounded up on the same mesh.
Checks that \(g'<w\) and \(g'<1/4\) close the continuation on
this step. At a grid point a bound can only jump upwards.
Thus \(b\) reaches \(9/8\) before \(G\) could approach the target.
All 3,696 steps use rational arithmetic.

Run from PC-3461 with Python assertions enabled.

~~~sh
python3 -B research/detached/order_three/zerovalley.py
~~~
