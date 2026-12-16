# Two derivative tests on the last narrow order-zero region

Orient the axes so that \(W=G_{xxx}/G>0\), normalize the left
inward slope to one and write \(F=I-1\) for the
[analytic divided shot](../../UNIFORM_SHOT.md).
For non-affine order-zero matches in the closed box
\[
       0\le128g\le1,\qquad 44\le128q\le58,\qquad
       24\le32w\le27,\qquad q=D/(p+D),\quad w=p+D,             \tag{1}
\]
the [interval verifier](zero_ridge.cpp) proves both statements
\[
 dF|_{\ker dK}\ne0,\qquad dF|_{\ker dq}\ne0,\qquad
                    K=2gq(1-q)w^2 .
\]
The theorem concerns admissible matches, which have \(g>0\).
The boxes include \(g=0\) to avoid any dependence on a small-\(K\)
cutoff. The first statement proves the
[one-end criterion](README.md#only-one-end-needs-to-pass-the-test)
here. The second gives a separate way to rule out detachment.
Neither statement asserts that the partial derivative \(F_w\)
is nonzero throughout (1).

## How the cover is parametrized

The third subdivision coordinate is
\[
             z=w+5g/4+7(q-3/8)/16 .
\]
This keeps the trajectories in each box close before the derivative
tests, including when a return is very sensitive to the initial warp.
The image of (1) satisfies \(377\le512z\le454.5\). We cover
\(376\le512z\le456\). Split \(128q\) into the fourteen unit intervals
from 44 to 58. Each batch uses eight equal subintervals in \(g\),
eight in \(q\), and 80 in \(z\), retaining both ends. Thus there
are 71,680 initial boxes in each of the two passes. The actual
\(w\) stays positive throughout the enlarged domain.

When the test is inconclusive, bisect the largest of the three radii
\(\Delta g,\Delta q,8\Delta z\), in these scaled units. All endpoints,
centers, input radii and the inverse linear substitution are dyadic
and exactly representable. The first four bisections equalize these
three weighted radii, after which the largest index of subdivision
increases by one every three splits. Even the depth limit 40 therefore
keeps the denominators of the transformed centers below \(2^{35}\).
A box left undecided at that limit is a failure.

The code uses the [undivided interval flow](zero_interval.md#cover-and-arithmetic).
In its initial series the \(w\) column coefficients in the three
independent deviations are \((-5/4,-7/16,1)\). The input radius
for \(w\) in the direction formulas is their absolute weighted sum.
The directions themselves are enclosed over the entire input box.
We use degree 12 at the axis, with the same guard tests on the initial
jet and tangent, and degree 14 in the middle. The returned state is
read with signs
\[
 (G,A,b,U,V)=(G,\sqrt Q G_x,-Q_x/\sqrt Q,QG_{xx},Q^{3/2}W).
\]
The implementation negates both mode coordinates and their tangents
when reading the original integrator, so the local variables
\((r,u,v)\) correspond to \((-b,-U,V)\).

## Decisions common to both passes

An OUT leaf contradicts a necessary condition. Use \(0<G<1\),
\(V>0\), and the [regular right-end bounds](zero_interval.md#a-right-end-test-well-before-the-standard-return-section).
For \(b\ge3\) we must have \(u<0,\ h=bv/u\in[-6,-2]\).
For \(b\ge4\) the interval tightens to \([-4,-3]\).
These ratio tests are made by multiplication.

Two additional rejections use \(U,A>0\). Then \(G_x,G_{xx}\)
stay positive because \(G_{xxx}>0\), so \(b_s=b^2/2+2-6G\)
must be positive, since any zero would cross downwards and \(b\)
must eventually reach infinity. For \(b\ge2.25\) we must also
have \(V<3U\) by the [barrier for \(V/U\)](zero_cone.md#forward-bounds-on-the-matched-solution).
These two rejections use neither smallness of \(A,U\) nor a lower
bound on \(G\) other than positivity.

A RETURN leaf uses the first tested direction of the pass. It
applies the [right-end tangent inequality](zero_interval.md#a-right-end-test-well-before-the-standard-return-section)
when \(b\ge4,\ |bA|<2,\ |b^2U|<3\). At fixed \(b\), define
\[
 Z_*=\max(|\delta G|,|b\delta A|/8,|b^2\delta U|/20).
\]
The strict check \(b\delta v-h\delta u+12|u|Z_*<0\) excludes
a regular linearized return, since the first two terms equal
\(u\,\delta h\). The code corrects the fixed elapsed time variation
to fixed \(b\) before applying this inequality. The regular-cap
argument depends only on the absolute size of \(b^2U\) and the
ratio \(h\), so works for either mode sign.

## First pass, fixing the angular constant

The incoming variation is
\[
       \chi(g,q,w)=(-g,-3q(1-q),(2-3q)w)/16 .
\]
It fixes \(K\) and \(\log(g^2p)\). If \(dF|_{\ker dK}=0\),
this particular variation must match regularly to first order
and preserve the right inward slope. This implication, including
the rank argument, is proved in the [fixed-slope test](zero_slope_cone.md).

A CONE leaf uses that test at \(G>.60,\ b\ge2.60,\ 0<A<.24\)
and \(0<U<.12\). To evaluate the variation at equal \(Q\), also
propagate \(l=\delta\log\sqrt Q\). Initialize \(l\in[-.01,.01]\)
at the left cut by [the scale estimate](zero_slope_cone.md#5-initial-scale-and-reproduction).
If the step has duration \(h_s\), the tangent polynomial for \(r\)
in the step variable has interval coefficients \(d_j\) and the
degree-14 integrator supplies a uniform remainder bound \(E\).
The update for \(l_s=\delta r/2\) adds
\[
       \frac{h_s}{2}\left(\sum_{j=0}^{14}\frac{d_j}{j+1}
                        +[-E,E]\right).
\]
Here the integrator's last error bound multiplies the fifteenth power
of the scaled time, which is at most one. Thus the full error allowance
is conservative. Test strict positivity of the certified quadratic form
on \(\delta Y+2lY_s/b\). Its growth as \(Q\to0\) contradicts a
regular variation preserving the right slope. There is no upper
bound on the remaining flight time in this test.

## Second pass, fixing the jet ratio

This calculation uses the two directions
\[
             (0,0,1)/16,\qquad (1,0,-5/4)/16
\]
in \((g,q,w)\). They span \(\ker dq\) and are propagated from the
same section with identical time steps. A CONE leaf now requires
\(G>.60,\ 2.25\le b\le4,\ 0<A<.24,\ 0<U<.18\).
Use the [two-plane form](zero_cone.md) on the propagated directions.
The code makes two linear combinations using numerical coefficients
chosen to approximate the inverse of their \(b,V\) submatrix. These
coefficients are simply binary rationals. The actual verification
bounds both diagonal entries of the new Gram matrix strictly above
zero and their product strictly above the square of the off-diagonal
entry. This proves positivity on a plane regardless of the accuracy
of the numerical inverse. If both input directions gave regular
variations, the two-plane theorem would give a contradiction.

## Replay

[Recorded output](zero_ridge_replay.txt) from the final driver, in
which a leaf corresponds to one box and may contain no match.

| Constraint | Initial boxes | Bisections | OUT | RETURN | CONE | Largest depth |
|---|---:|---:|---:|---:|---:|---:|
| Fixed \(K\) | 71,680 | 198,081 | 153,583 | 16,507 | 99,671 | 22 |
| Fixed \(q\) | 71,680 | 207,420 | 181,661 | 43,426 | 54,013 | 17 |

From the problem root with assertions enabled, run the following.
Both matrices and both sets of interval tests are outside Lean.

~~~sh
python3 -B research/detached/zero_cone.py
python3 -B research/detached/zero_slope_cone.py
clang++ -std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread research/detached/zero_ridge.cpp -o /tmp/pc3461-zero-ridge
/tmp/pc3461-zero-ridge 16
~~~
