# Contact exclusion at large initial warp and near all three vertices

Use regular stable half-lines approaching \(E_+\), normalized by
\(Q_x(0)=1\). Write \(g=G(0)\), \(P=G_x(0)+2g(1-g)\),
\(D=K/(2gP)\), \(S=-G_{xx}(0)=2(1-g)(P-g)-D\), and
\(X=\partial_P+2(1-g)\partial_D\) in the raw coordinates.
Let \(\Phi\) be actual minus stable log-volume velocity on a late cut.

**Computer-assisted theorem.** For \(0<K<32/729\), with either
sign of \(S\),
\[
 \left.
 \begin{array}{l}
       g\ge 3/4\\
       \text{or}\quad P\le1/128,\ D\le1/16\\
       \text{or}\quad \min(g+P,g+D)\le1/128
 \end{array}
 \right\}\quad\Longrightarrow\quad X\Phi>0 .
\]
In particular \(\min(g+P,g+D,P+D)\le1/128\) suffices, enlarging
the [previous common bound](halfline_vertex.md) by a factor \(2^{17}\).
A [triple contact](slope_contact.md) is impossible
there. The proof excludes the first derivative zero itself, without
needing the second derivative. It is outside Lean.

Every prescribed pair \((g,S)\) with \(g\ge3/4\) therefore has at most
one solution over the full positive angular range. The same conclusion
holds at arbitrary \(g\) upon restricting to the displayed union,
since both slope coordinates increase with \(X\) so that the allowed
slopes still form an interval. This follows from
the [global signed residual](halfline_order.md) and the separate
constant solution rule at \(S=0\). Over the complete range at
\(g\ge3/4\), the [signed count](slope_degree.md) gives the actual count.

The [extension in §5](#5-extension-to-the-middle-of-the-warp-range)
reaches \(g\ge1/2\) or \(P+D\le1/4\) using the same method.

## 1. Large initial warp

Write \(H=P+D\) for the sum of the axis jets, distinct from the
evolving velocity called \(H\) in some of the previous proofs.
The [vertex estimate](halfline_vertex.md) handles \(H\le2^{-24}\).
If \(P\le1/128,\ D\le1/16\), [jet separation (2)](../../../JET_SEPARATION.md)
forces \(g>3/4\). Thus for the first two alternatives we may take
\(g\ge3/4\) and \(H>2^{-24}\). We may further assume
\[
            g<1,\qquad g^2 P<7/128,\qquad P<1/8,\qquad D<4,
            \qquad H<8
\]
by the maximum test, the [volume theorem](halfline_order.md#5-a-region-of-existence-and-uniqueness)
and [the raw jet bound](../../../VOLUME_CUT.md). Indeed
\((7/128)/(3/4)^2<1/8\). Constant shots already have positive
derivative.

Use a fixed shear \(a\) and reference sum \(h_0\) on each box, and
take input variables \((s,P,H)\) defined by
\[
   s=g+P/2+a(H-h_0),\qquad g=s-P/2-a(H-h_0),\qquad D=H-P .
\]
This choice follows the nearly common response to \(P\) and \(D\)
near the vertex. For example the [axis adjoint](../../../AXIS_ADJOINT.md)
\(b=G\,P(x)\) has value zero along \((g,P,D)=(1,0,0)\), where
\(G=1,\ W=0\). Linearizing \(b'''=-Wb\) and its three axis inputs
there gives exactly \(\delta b=\delta P+2x\,\delta H\).
Tracking \(H\) as one input preserves the small variation at fixed
sum. The numerical choice of shear affects only the cost. Its
validity requires just the affine identities and the box inclusions.
In these coordinates the exact tangent weights are
\[
             Xs=1/2+a(3-2g),\qquad XP=1,\qquad XH=3-2g.
\]
The [driver](contact_interval.py) passes them to the linear and
quadratic coefficients and to the absolute derivative bounds
starting at the regular series. It constructs the two raw jets
\(g,D\) in the same polynomial arithmetic before the recurrence.

For integer \(n\) put \(r=2^{-n-1}\), \(h_0=3r\),
\(t=\min(2r,1/16)\). Use the closed intervals
\[
 H\in[2r,4r],\quad P\in[0,2t],\quad
 s\in[l-ar,1+t+ar].
\]
These include the full shell \(2^{-n}\le H\le2^{1-n}\) for
\(l\le g\le1,\ 0\le P\le\min(H,1/8)\). The nonnegative integer
\(a<1024\) is chosen by the [checker](contact_interval.cpp).
The endpoints, centers and radii are exact dyadics. The additional
two boxes use \(a=0\), \(P,H\in[0,h]\), \(s\in[l,b+h/2]\) to
cover \(g\in[l,b]\) and \(H\le h\). The five groups used are

| Group | \(g\) | \(H\) |
|---|---|---|
| \(n=-2,\ldots,6\) | \([3/4,1]\) | \([1/64,8]\) |
| \(n=7,8\) | \([7/8,1]\) | \([1/256,1/64]\) |
| \(n=9,\ldots,24\) | \([31/32,1]\) | \([2^{-24},1/256]\) |
| Box 25 | \([3/4,7/8]\) | \([0,1/64]\) |
| Box 26 | \([3/4,31/32]\) | \([0,1/256]\) |

All five together cover the first two alternatives after the initial
exclusions. Some boxes contain nonphysical inputs. Only the
necessary conditions on stable physical inputs are used.

## 2. Small initial warp with one small axis jet

Let \(M\) be the larger of \(P,D\) and \(Y\) the smaller one. We are
considering \(g+Y\le1/128\). The [vertex estimate](halfline_vertex.md)
handles \(g+Y\le 2^{-24}\), so assume \(g+Y>2^{-24}\).
The following bounds on \(M\) follow from
[jet separation (2)](../../../JET_SEPARATION.md), the
[\(P\) bound](../../../TRIJET.md) and the
[\(D\) bound](../../../VOLUME_CUT.md). The other entries specify
the coordinate choices and series evaluation points.

| Chart | \(M\) | \(Y\) | \(M\in[l,b]\) | \(\beta\) | \(d\) | \(j\) | \(s\) | Cut \(x\) |
|---|---|---|---|---:|---:|---:|---|---:|
| 1 | \(P\) | \(D\) | \([3/2,11/4]\) | \(109/256\) | \(19/4\) | 8 | \([1,3]\) | \(5/16\) |
| 2 | \(D\) | \(P\) | \([3/4,4]\) | \(35/256\) | \(11/4\) | 16 | \([3/8,35/8]\) | \(1/2\) |

Use coordinates \((s,g,H)\) with
\[
 H=Y+\beta g,\qquad s=M+dg+a(H-h_0).
\]
Since \(1/8<\beta<1\), we have \(2^{-27}<H\le1/128\).
For \(n=8,\ldots,27\) take \(r=2^{-n-1},\ h_0=3r,\ t=\min(jr,1/256)\).
Use the indicated \(s\) range, \(g\in[0,2t]\) and \(H\in[2r,4r]\).
Indeed \(g\le\min(4r/\beta,1/128)\le2t\).
For each shell, the checker selects a nonnegative integer \(a<8192\)
and asserts that the \(s\) interval contains
\([l-ar,b+ar+2dt]\) by exact dyadic arithmetic.

Recover \(Y=H-\beta g,\ M=s-dg-a(H-h_0)\). The checker skips
boxes that violate \(M\in[l,b],\,Y>0,\,Y\le1/128\) or
\(g+Y\le1/128\). As before, it reconstructs the raw inputs
before starting the regular series. With \(w=2(1-g)\),
\[
       (XM,XY)=(1,w)\ \text{or}\ (w,1),\qquad
       (Xs,Xg,XH)=(XM+a\,XY,0,XY).
\]
Use the tangent \(X/512\), including the same rescaling of \(XK\).
This keeps the derivative weight in the axis tail estimate small
even on the shells with large shear. The sign is unchanged.

## 3. Tests and arithmetic

In §1 reconstruct \(g,D\), discard boxes with \(g<l\),
\(g\ge1\) or \(D\le0\), and intersect \(D\) with the nonnegative
axis. There \(P\ge1/(16l^2)\) also suffices for exclusion by
the volume theorem since \(1/16>7/128\).
In both sections further exclusions use \(K>0.0439>32/729\),
\(g^2P\ge7/128\), \(g\ge1\) or \(D>4\).
The [same polynomial flow and cut conditions](slope_faces.md#the-polynomial-flow-and-the-velocity-constraint)
are used after the degree-28 regular axis germ at \(x=5/32\)
in §1 and at the specified cuts in §2.
The physical variables are \(R,G,A,L,F,B\), with \(A=G'/G\),
\(F=Lp\), \(B=LA\), and \(p=(\log(G^3 L))'\) in time
\(dx/dT=\sqrt{Q/2}\). The state exclusions
\(R<-3/4\), \(G\notin(0,1)\), \(F<0\), \(L\le0\),
\(G^3L>1/8\) and
\(\rho=R+A/2<0,\ 2\rho^2>G\) are unchanged.

Here \(K\) may be appreciable. Only attempt the variational cone
if \(K<.041<K(3/8)\), where \(K(m)=8m^3(1-m)^2(1-2m)\).
Two independent dyadic bisections on \([3/8,1/2]\) give lower and
upper bounds for \(m\). A lower endpoint is raised only if its
angular constant is strictly above the input interval, an upper
endpoint lowered only if strictly below. The other endpoint of
each search is disposable. The final enclosing endpoints have
denominator dividing \(2^{21}\). The conditional restriction on \(F\)
from [volume convexity](../../../VOLUME_CUT.md#1-using-the-volume-equation-at-a-cut)
now explicitly checks \(2G>K(m)/(G^3 L^2)\), including enclosure of
\(m\), instead of using a small-\(K\) estimate. The remaining
positive-end tests and tangent transformations are exactly the
three [varying-angular cone tests](halfline_interval.md#2-positive-end-test-and-orientation)
used by the face solver. The sign and amplitude of the angular
variation are supplied by
\[
                XK=2g[D+2(1-g)P]>0 .
\]
If the angular restriction or the cone is inconclusive, only
state exclusions, further integration or subdivision can certify
the box.

The [earlier binary64 and remainder bounds](slope_faces.md#the-polynomial-flow-and-the-velocity-constraint)
apply. Each split verifies exact displacements by one half-width.
The split heuristic and shear formula use floating evaluations of
powers only for choosing a coordinate or an integer. A failure to
finish a box is a failure of the entire check.

## 4. Replay

From the problem root with Python 3.9+ and Clang C++20, run

~~~sh
python3 -B research/detached/general/contact_interval.py --jobs 2
~~~

The option **--source** prints the generated C++ code. Use
**--tile 26 2** to replay just box 26. The first three groups take
the exponent \(n\) and the power \(j\) in \(l=1-2^{-j}\).
In §2 use \(n\) and the negated chart number, e.g. **--tile 27 -2**.

| Group | Nodes | Positive cones | Exclusions | Steps | Max depth |
|---|---:|---:|---:|---:|---:|
| \(-2,\ldots,6\) | 319,471 | 86,265 | 73,475 | 14,869,889 | 25 |
| \(7,8\) | 39,324 | 10,083 | 9,580 | 2,054,039 | 23 |
| \(9,\ldots,24\) | 35,592 | 7,710 | 10,094 | 2,235,519 | 23 |
| 25 | 287 | 0 | 144 | 3,838 | 13 |
| 26 | 5,275 | 1,385 | 1,253 | 281,989 | 23 |
| §2, chart 1 | 110,418 | 25,446 | 29,773 | 6,955,991 | 34 |
| §2, chart 2 | 174,948 | 39,453 | 48,031 | 11,797,468 | 34 |
| Total, 69 tiles | 685,315 | 170,342 | 172,350 | 38,198,733 | 34 |

The full two-worker replay took 4 minutes 18 seconds in the test
workspace. All counts refer to successful interval covers, without
sampling in \(K\). This theorem alone leaves possible simultaneous zeros at
\(g<3/4,\ g+P>1/128,\ g+D>1/128\) with
\(P>1/128\) or \(D>1/16\). It gives no cutoff on finite order.

## 5. Extension to the middle of the warp range

**Further computer-assisted theorem.** Over the entire angular range,
for either sign of \(S\),
\[
 \boxed{\qquad g\ge1/2\quad\text{or}\quad P+D\le1/4
        \quad\Longrightarrow\quad X\Phi>0 .\qquad}             \tag{1}
\]
In particular the [signed count](slope_degree.md) gives the actual
number of stable solutions for every prescribed pair with \(g\ge1/2\).
For smaller \(g\) there is at most one solution in the restriction
\(P+D\le1/4\), by monotonicity of \(P+D\) along the line.
A second solution outside that interval has not been excluded.

The [extension driver](contact_middle.py) reuses the state tests,
axis recurrence, variation and arithmetic of §§1 and 3. In both
new families use \(H=P+D,\ r=2^{-n-1},\ h_0=3r\) and cover
\[
 H\in[2r,4r],\quad P\in[0,2t],\quad
 s=g+P/2+a(H-h_0)\in[l-ar,b+t+ar].
\]
Here \([l,b]\) is the warp range. Discard a box outside this range,
using the reconstructed \(g\) as in §1. The two extreme cases
\(H\le1/128\) and \(g\ge3/4\) are already covered. On any remaining
candidate we have \(g^2P<7/128\), \(P<11/4,\ D<4\) so \(H<8\).

**Middle warp.** Take \(l=1/2,\ b=3/4,\ -2\le n\le7\),
\(t=\min(2r,1/8)\), since \(P<7/32\). Use \(a=1\) for
\(n<6\) and the §1 choice for the remaining two shells.
The change to \(a=1\) matters computationally. With \(a=0\) the
\(1/4\le H\le1/2\) shell hit the 600,000-node limit. With \(a=1\)
it passed in 470,357 nodes. Only completed covers enter the proof.

**Small sum.** Take \(l=0,\ b=1/2,\ 3\le n\le7,\ t=2r,\ a=0\).
Here \(0<H\le1/4\). Replace the redundant \(P\ge1/(16l^2)\)
test of §3 by a rejection when the upper bound on \(g^2P\)
is below \(1/8192\). To justify it, suppose a nonconstant stable
shot has \(g^2P\le1/8192\). Then
\[
 K=2\sqrt{g^2P}\sqrt P\,D\le\frac{1}{4\sqrt{8192}}<K(12/25),
 \qquad m>12/25,\qquad t_v=\frac{g^2P}{2m^3(1-m)}<1/768 .
\]
For \(t_D=(1-2m)^2(1-m)/(2m^3)\), the jet identity gives
\[
 \frac{t_v}{t_D}=\frac{16m^6(1-m)^2}{PD^2}>8 ,
\]
since \(PD^2\le4H^3/27\) and the numerator is increasing.
By [jet separation (1)](../../../JET_SEPARATION.md), either
\(D>1/4\) or \(P>3/4\), impossible. The rational checks in the
driver verify these margins. Constant shots have strict sign
independently. This proves the additional rejection.

### Replay of the extension

~~~sh
python3 -B research/detached/general/contact_middle.py --jobs 2
~~~

The two families can be run separately with **--part sum** and
**--part middle**. Use **--source sum** or **--source middle** for
the generated C++20. The following counts use the successful
translation units, checked byte for byte against the driver output.

| Family | Shells | Nodes | Positive cones | Exclusions | Steps | Max depth |
|---|---:|---:|---:|---:|---:|---:|
| Small sum | 5 | 34,727 | 0 | 17,366 | 814,434 | 21 |
| Middle warp | 10 | 643,536 | 155,606 | 166,167 | 40,802,423 | 30 |

The exclusion counts include boxes already covered by other proofs.
They do not count solutions. Combining (1) with §§1–2 and the previous
positive-sign result leaves only \(g<1/2,\ H>1/4,\
\min(g+P,g+D)>1/128\), with \(g<1/3\) required if \(S>0\).
The [closed search domain](slope_contact.md#4-a-closed-search-region-with-explicit-bounds)
also incorporates the upper angular and small-curvature proofs.
