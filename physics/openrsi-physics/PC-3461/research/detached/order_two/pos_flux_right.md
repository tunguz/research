# The moving node seen from the negative right end

Use ordered axes, \(\Lambda=-1,\ c=1,\ 0<K\le 1/256\), and an order-two
non-affine profile. Suppose that the [central flux](../positive_orders/axis_warp.md#selecting-the-end-by-a-flux-at-the-central-maximum)
selects the axis with positive inward \(W\), called the left axis.
The [paired test](pos_flux.md) uses the following statement.

Take the inward coordinate at the **right** axis and use
\[
 dx/ds=\sqrt Q,\quad A=\sqrt QG_x,\quad r=Q_x/\sqrt Q,\quad
 U=QG_{xx},\quad V=Q^{3/2}W,\quad W=G_{xxx}/G .
\]
Here \(V<0\) up to the first interior zero \(*\), which is the second
one as seen from the left. Use unit inward right slope and the variation
\[
 \chi:(\delta g,\delta p,\delta D)=(-g,2p,-D)/16,
 \qquad g=G(0),\quad p=P(0),\quad D=K/(2gp).
\]
It fixes \(K\) and \(g^2p\). Let \(l_*=\log\sqrt{Q_*}\).

**Computer-assisted theorem.** Suppose
\[
 \tfrac{27}{50}\le G_*\le\tfrac45,\quad A_*\ge\tfrac4{25},
 \quad \tfrac25\le r_*\le\tfrac65,\quad U_*\le-\tfrac{13}{50},
 \quad U_*+A_*\le0 .                                         \tag{1}
\]
Then \(\delta r_*-\tfrac12\delta l_*<0,\ \delta l_*<0\) for the
right variation. In particular \(\delta r_*<0\). Both
measurements follow the moving zero.

The [reverse integration](neg_low_reverse.md) applied at this same
zero gives \(g<11/16\). The remaining calculation starts at the
right axis and goes up to the first zero.

## Conditions before the node

In this orientation \(\lambda=G_{xx}(0)=D-2(1-g)(p-g)>0\).
Set \(q=D/(p+D)\) and \(w=p+D\). The
[regular jet bounds](../../../UNIFORM_SHOT.md#1-bounds-on-the-two-input-jets)
give \(0<q<1,\ 0<w<48\). The [verifier](pos_flux_right.cpp)
uses the energy bound \(8g^2p\le1\), the jet bound
\(g/2+3p/16+D/48\le1\), the sign of \(\lambda\), and
\(K=2gq(1-q)w^2\). In the interior it uses \(0<G<1,\ GP>0\)
and the [flux exclusions](../positive_orders/next_sweeps.md#flux-orientation)
after reversing the signs of \(A,r,V\). The central flux hypothesis
concerns the opposite end.

Use \(u=U/\lambda,\ v=-V/\lambda\). The cap at \(r=32\) is
before the first node. We test \(v>0\) at each sample and use the
[phase variation bound](bridge.md#locating-the-first-right-node)
\[
 d(3.2+1.25\max(3,r_{\rm start},-r_{\rm end}))<3
\]
on each step of length \(d\). Thus two zeros cannot be missed.
The flux and pointwise exclusions alone need no information about
the number of zeros.

While \(V<0\), \(G_{xx}\) decreases. Once \(U<0\), we must
have \(G_x>0\) by (1). Either \(U<0\) or \(A>0\) at a sample
implies \(G_x>0\) from there to the zero, since \(G_x\) is concave
and its terminal value is positive. Thus \(G\le .80\) on that segment.
Use \(r_s=6G-2-r^2/2\). The value \(r<-3\) anywhere would make a
return to a positive \(r\) impossible. On the increasing segment,
already \(r<-2.4\) suffices. Likewise if \(G>.46\) and \(r>1.2\)
on that segment then a first downward contact with \(1.2\) is
impossible, since \(6(.46)-2-1.2^2/2>0\).

For two further tests suppose \(U<0\). From a sample measure distance
in the volume coordinate as \(d\sqrt{Q_{\rm sample}}\).
The bound on \(G_{xx}\) gives
\[
 G_*\le G+Ad+Ud^2/2\le G-A^2/(2U).
\]
This upper bound must reach \(.54\). Also \(Q_{xx}=6G-2\le4\) gives
\(\sqrt{Q_*/Q_{\rm sample}}\le 1+Md\) for
\(M\ge\max(1.5,r/2)\). It follows that
\[
   .16\le A_*\le(1+Md)(A+Ud)
           \le A-\frac{\max(0,U+MA)^2}{4MU}.
\]
The factor \(A+Ud\) is positive as it bounds the final positive
\(G_x\sqrt{Q_{\rm sample}}\) from above. The implementation tests
both inequalities by clearing denominators.

## Enclosing the moving zero

The [node routine](pos_flux_node.hpp) uses \(u=U/c,\ z=V/c\),
where \(c=\lambda\) for the right calculation and \(c=1\) for
the left calculation. This local \(c\) denotes a constant scale
for the mode. Its variation is \(\delta\lambda\) or zero, respectively.
On either side the section is approached with \(u,z<0\), and
\[
 (G,A,r,u,z)_s =
 (A,\ cu+rA/2,\ 6G-2-r^2/2,\ Gz+ru,\ -3rz/2-10u).
\]
The routine evolves the five entries, their five variations and
\(l=\delta\log\sqrt Q\) with \(l_s=\delta r/2\).
In particular the variation of \(cu\) is \(c\delta u+u\delta c\).
This division avoids a loss of accuracy near zero curvature.

The [interval tube method](axis.md#comparing-the-same-moving-node)
uses up to 17 steps of length \(h=1/64\). At each step it verifies
strict containment \(X+[0,h]f(T)\subset\operatorname{int}T\)
about the starting enclosure \(X\), and bounds the endpoint by
\(X+hf(X)+h^2Df(T)f(T)/2\). The terminal \(z\) must be strictly
positive. In every tube that could contain a zero the routine
requires \(u<0\). Since \(z_s=-10u>0\) there at a zero, the
zero is unique. Taking the hull over all candidate tubes bounds
the state at that zero and the moving measurements
\[
  \delta r_*=\delta r+\frac{\delta z}{10u}(6G-2-r^2/2),\qquad
  \delta l_*=l+\frac{r\,\delta z}{20u}.
\]
The variables returned for comparing the two sides are \(G,A,b,U\)
in the common left-to-right orientation. Thus in this right-hand
calculation the returned \(b\) equals \(r\), and the returned
second entry equals \(-A\).

## Verification

Use [the degree-22 initial series](../zero_faces.md) and
[the divided interval flow](../zero_divided.md). The step numerator
is \(.334\) with a step length cap of \(.063\) when \(u<0\).
Use the 56 intervals in \(w\) from the [upper proof](upper.md),
without tilt. The [right record](pos_flux_right.txt) covers
\(88\times128=11,264\) closed squares in \(128g,128q\).
There are 1,069,454 leaves and 109,584 strict pairs of signs at
27,790,756 sampled states, with maximum depth 21. Every other
terminal box contradicts a necessary condition. The last column
is reserved for interior cuts and is zero throughout.

~~~sh
python3 -B research/detached/order_two/pos_flux_right.py --jobs 8
python3 -B research/detached/order_two/neg_low_reverse.py --jobs 6
~~~

Use <code>--records-only</code> in each command to skip the adaptive
integrations. The conclusion uses both calculations and remains
outside Lean.
