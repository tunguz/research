# Order zero at prescribed slope ratio as the angular constant tends to zero

15 December 2026 · Computer-assisted proof for negative cosmological constant

**Theorem.** Normalize \(\Lambda=-1,\ c=1\), order the two axes,
write \(J=\log(k_R/k_L)\) for the log ratio of inward slopes of \(Q\),
and set \(K_0=3267/117649\). There is a **single** \(\delta>0\)
such that, whenever \(0<K<\delta\), the following table counts
all ordered non-affine profiles of order zero, for every real \(J\).
The sign is that of \(W=G'''/G\) at the left axis.

| Condition | Count | Sign |
|---|---:|---|
| \(\lvert J\rvert<r_a(K)\) | 2 | One of each |
| \(\lvert J\rvert=r_a(K)\) | 1 | \(-\operatorname{sgn} J\) |
| \(r_a(K)<\lvert J\rvert<r_*(K)\) | 2 | Both \(-\operatorname{sgn} J\) |
| \(\lvert J\rvert=r_*(K)\) | 1 | \(-\operatorname{sgn} J\) |
| \(\lvert J\rvert>r_*(K)\) | 0 | |

The positive affine mark has \(J=r_a(K)\). The positive maximum
\(r_*(K)\) is nondegenerate and strictly decreasing in \(K\) on
this strip. It is the inverse of \(K_{0,0}(r)\) from
[the passage theorem](../../SLOPE_ARCS.md#1-branches-and-transitions).
In particular \(r_*(K)=\log(\beta_0/(2\sqrt K))+o(1)\) with
\(\beta_0\) in that theorem's exterior normalization.
The limiting positive affine log ratio lies strictly between
\(\log 2\) and \(\log 4\).

The [upper three quarters](slope_counts/local.md) have the same table,
and [all levels](zero_strip.md) are settled for \(7/25\le\beta\le25/7\).
The small-\(K\) width here is **existential**. Compactness and
passage estimates enter without numerical rates. The
[Lean replay](../../lean/ZERO_SLOPE.md) verifies the local six-state
estimates under explicit assumptions. The full calculation remains
outside Lean.

## 1. The limiting curves

Use unit left slope and the [zero-level classification](../../SIMPLE_RAYS.md)
with \(g=G_L,\ p=G_{x,L}+2g(1-g),\ D=G_{xx,L}+2(1-g)(p-g)\).
The continued unit-slope jet \(p\) agrees with \(P_L\) for \(g>0\).
At a simple warp zero the jet can be positive even though \(P\)
tends to zero from the interior.
At \(K=0\) and \(P/G>0\) inside, a simple end has precisely one
vanishing jet. A means \(D=0\), B means \(p=0\), and C means
\(g=0\). Write \(\beta=k_R/k_L\). There are two analytic
curves of order zero, including the affine mark on A.

| Orientation | Positive parameter \(s\) | Sign |
|---|---|---|
| A to C | \(p/g\) | \(\operatorname{sgn}(s-1)\) |
| B to C | \(D/g\) | Negative |

One point occurs at every \(0<s<\infty\) on each curve. The
[interlacing argument](../../SIMPLE_ENDS.md) excludes C to C at
this order. Two other kinds of limits are possible, the exceptional
profile with \(P/G=0\) inside, and a degenerate slope.

We prove that on both analytic curves

\[
                   d\beta/ds<0.                                      \tag{1}
\]

First use the two direct calculations of §3, from A and B.
They prove (1) whenever \(\beta\le8\). They include the affine mark
by mode division, and at \(g=0,w>0\) prove strictly positive slope
derivative with respect to \(g\) along any regular curve with
nonzero \(g\) derivative. Here \(w=p+D\), which equals \(p\)
on A and \(D\) on B.

To see that the A mark at \(s=1\) has \(1<\beta<4\), put
\(x\in[-1,1]\) and take
\(G=m(1-x),\ Q=(1-x^2)(1-3m+mx)\).
The ratio is \((1-2m)/(1-4m)\). The lowest eigenvalue of the
regular mode form
\[
 \int_{-1}^1 Q^4 (w')^2+(6-28G)Q^3w^2\,dx
\]
is positive for \(m\) sufficiently small. At \(m=3/14\)
the test \(w=2-4x+3x^2\) gives \(-846112/108153045<0\).
Continuity on this compact interval of \(m\) follows by comparing
the forms and the \(Q^3\) weights to those at each fixed \(m\),
using the common factor \(1-x^2\). The ground-state crossing is
the unique [order-zero affine mark](../../SIMPLE_RAYS.md#local-continuation).
Thus on A the part \(s\ge1\) never reaches \(\beta=8\) from
below by the strict derivative there.

For \(\beta\ge8\) we can consequently start from C with \(W>0\).
The ratio at this end is \(1/\beta\le1/8\). Reversal and normalization
are analytic along the simple-end curves, with analytic inverse
obtained by reversal again. A nonzero tangent remains nonzero in
the two C data by uniqueness of the regular germ. The third
calculation in §§3–4 proves that no such tangent fixes the ratio.
This proves nonvanishing in the rest of the domain.

Here are the endpoint values, including the orientation. As
\(s\downarrow0\), \(\beta\to\infty\) on both curves by the
[degenerating end proof](../../SIMPLE_RAYS.md#the-count-at-the-end-qdownarrow0).
At \(s\to\infty\), the left jets tend along subsequences to pure
\(p\) on A and pure \(D\) on B. Indeed the [uniform jet bounds](../../TAIL_FACES.md#1-the-finite-domain)
apply and triple vanishing is excluded. The right slope cannot
degenerate in the left unit normalization since the length is
\(2\beta-1\) on A and \(2\beta+1/2\) on B, and at least one.
Degeneration of the left slope is impossible since at order zero
[only a pure \(g\) vertex can degenerate](../../ADS_ARCS.md#1-the-three-types-and-their-counts).
These compactness arguments apply to each sequence on a limiting
curve by approximating its members arbitrarily closely by positive
profiles in the regular collars, as in [the B-end calculation](../../SMALL_K_COUNTS.md#a-separate-monotonicity-law-on-b-to-c).
Thus the limit is the [exceptional order-zero profile](../../ADS_COMPONENTS.md#4-the-two-exceptional-profiles)
with vanishing orders \(1,2\) on A and \(2,1\) on B.
Its ratios are respectively 2 and \(1/2\).
Continuity and nonvanishing now prove (1) everywhere, including
\(\beta_A(1)>2\).

## 2. Passing to small positive levels

A sequence of stationary \(J\)'s at \(K\downarrow0\) with bounded
\(|J|\) would have a simple-ended limit by [compactness at zero](../../ADS_COMPONENTS.md).
On the A and B curves the local coordinates are \((s,K)\) and
(1) persists. This includes the divided affine mark.
We address the exceptional limit explicitly because the two
curves meet there.

Orient the exceptional profile with the quadratic zero on the left,
\(k_L=1,\ k_R=1/2\). In the [analytic saddle construction](../../ADS_COMPONENTS.md#5-local-attachment-at-both-exceptional-profiles),
the endpoint warp values \(u=g_L,\ v=g_R\) are independent local
coordinates. To verify this directly, vary at fixed volume interval.
If \(y\) is inward distance to one end, \(G\sim c y^\alpha\),
\(Q\sim k y\), then in the reconstruction
\(P=2G(1-G)+Q_xG_x+QG_{xx}-QG_x^2/G\) the only possible pole of
\(\delta P\) comes from varying the last denominator. Thus
\[
  \delta P=k\alpha^2\delta g/y+O(1),\qquad
  \delta Z=\alpha^2\sqrt{ck}\,\delta g\, y^{(\alpha-3)/2}
                   +O(y^{(\alpha-1)/2}),
  \quad Z=P\sqrt{G/Q}.
\]
Since \(P=0\) on the reference interior, there is no other
term in \(\delta Z\). For \(dt=dx/Q\) the two coefficients in
\(\delta Z=A e^{t/2}+B e^{-t/2}\) in the saddle proof are therefore
positive multiples of \(\delta g_R,\delta g_L\) respectively.
That proof gives the required invertibility.

By the two endpoint product identities \(K=2g_i p_i D_i\)
and the nondegenerate Hessian, \(K=uv\,H(u,v)\) with \(H>0\)
analytic near zero. In the positive quadrant \(v=0\) bounds
the B-to-C part and \(u=0\) bounds the reversed A-to-C part.
Indeed \(D_L,p_R\) are nonzero at the corner, so \(p_L\) is a
positive unit times \(v\) and \(D_R\) is a positive unit times \(u\).
The limiting curves lie on these axes by the endpoint limits
above. Their variations extend to the corner by the analytic
coordinate chart. The direct tests at \(g=0\) in §3 give
\(\beta_u>0,\ \beta_v<0\) there, the latter by reversing the
A calculation. Hence throughout a small positive quadrant
\(K_u,K_v>0\) and
\[
               (K_v\partial_u-K_u\partial_v)\beta>0.
\]
No stationary ratio can converge to this point or its reflection.

For unbounded \(|J|\) use the [unique type-zero passage](../../SLOPE_ARCS.md#2-the-complete-set-in-the-region-of-large-ratio).
For each sufficiently small positive \(K\), it gives one simple
maximum of \(J\) at positive large ratio and its reflected minimum.
Indeed at fixed \(J\) the graph \(K(J,\rho)\) has one nondegenerate
maximum in \(\rho\), \(K_J<0\), and its maximum decreases to zero.
Implicit differentiation gives the asserted critical points at
fixed \(K\). This covers any sequence with \(|J|\to\infty\).
Together with the compactness contradiction this exhausts the
critical points. The [order-zero circle](../../ORDER_ZERO_CONNECTIVITY.md)
then has exactly two monotone segments between them.
For \(|J|<r_a\) each sign occurs by the two arcs between the
affine marks. The positive maximum has negative sign by the
passage theorem. Reflection interchanges signs. Removing the
two affine points proves every row of the table.

## 3. Computing the differential on the two simple faces

Use the [divided flow](zero_divided.md#dividing-through-the-affine-locus).
Write \(dx/ds=\sqrt Q\), now using \(s\) for elapsed time,
\(A=\sqrt Q G_x,\ r=Q_x/\sqrt Q,\ b=-r\),
\(\lambda=D-2(1-g)(p-g)\), and set
\[
 u=QG_{xx}/\lambda,\qquad v=-Q^{3/2}W/\lambda,\qquad
 U=\lambda u,\quad V=-\lambda v,\quad \ell=\log(32\sqrt Q).
\]
Use the continued normalized mode at \(\lambda=0\).
Order zero requires \(v>0\) in the interior and \(u<0\) for
\(b\ge3\). In addition to these five state variables the
[code](zero_faces.cpp) integrates \(\ell_s=r/2\) and its variation.
The two columns on A and B vary \(g,w\) separately at speed \(1/16\).
Use \(q=D/w=0\) on A and \(q=1\) on B.

At \(b\ge4\) the terminal axis lies on a decreasing segment
of \(Q\). Put \(T=b^{-2},\ C_0=6G-2,\ H=1-2C_0T\).
For \(R=|Q_x|\), \(d\log R/dT=C_0/H\), both here and near the
initial axis. In particular
\[
 \log\beta=\ell+\log(b/32)-\int_0^T C_0/H\,dt,\qquad
 \left|\int_0^T C_0/H\,dt\right|\le8T.                         \tag{2}
\]
Here the integrand uses the cap at \(t\), so \(H=1-2C_0t\).
For a return test require \(b\ge8,\ |bA|<2,\ |b^2U|<3\).
Compare variations at fixed \(b\), adding \(\delta r/(b^2/2-C_0)\)
times the vector field. Define
\[
 Z=\max(|\delta G|,|b\,\delta A|/8,|b^2\delta U|/20),
 \quad h=bv/u,\quad N=b\,\delta v-h\,\delta u.
\]
For a tangent to a regular match we have
\[
           |N|\le12|u|Z,\qquad
           |\delta\log\beta-\delta\ell|\le15 T Z.              \tag{3}
\]
The first follows from \(N=u\,\delta h\) and the
[regular cap bound](zero_interval.md#a-right-end-test-well-before-the-standard-return-section).
The same proof applies to a divided mode varying through zero
physical amplitude, since \(d=b^2U\) is the physical second jet
and \(h\) is regular on the divided sheet. For the second, along
the remainder of the cap \(|a|\le4.5,\ |d|\le6\) with \(a=-bA\).
The first inequality of (3) holds at every later cut by the same
forward cone argument starting at that cut, using these propagated
bounds. The three absolute row estimates there in time \(-\log t\)
give upper derivative at most \(30t Z(t)\) since the row constants
before multiplying by \(t\) are at most \(59/2,230/8,542/20\).
Hence \(Z(t)\le e^{30T}Z(T)\) for \(0<t\le T\).
In (2) the integrand varies by \(6\delta G/H^2\) and \(H\ge7/8\).
Thus \(6(8/7)^2e^{30/64}<15\) gives the second bound.

To implement (3), call the two columns \(x,y\), trying both orders.
If \(\mu=|N(y)|-12|u|Z(y)>0\), a nonzero regular tangent can
be rescaled to \(x+k y\). For any numerical estimate \(k_0\) put
\(c=x+k_0 y\). By linearity and the triangle inequality
\[
                 |k-k_0|\le (|N(c)|+12|u|Z(c))/\mu .
\]
The program encloses that entire interval and applies the second
bound of (3) to the resulting column. On A and B it verifies
\[
                   (g\,\delta w-w\,\delta g)\,\delta\log\beta<0.
\]
The stored direction omits a common positive factor \(1/16\).
This proves (1), including the claimed \(g\) derivative at the
exceptional endpoints. A successful test is a necessary inequality
for every match in the box. It need not imply existence in that box.

## 4. Reversing the very unequal slopes

To cover \(\beta\ge8\) in the original orientation, start at the
C axis in unit slope, so the new right slope is at most \(1/8\).
On this face \(g=0,\ 0<q=D/w<2/3,\ 0<w<16\) by the sign of
\(\lambda\) and the jet bounds. The columns have \((\delta q,\delta w)\)
equal to \((1,-7/16)/16,(0,1)/16\). These span the two-dimensional
jet space. The return test of §3 now needs only to exclude zero
from the slope derivative.

Some trajectories have arbitrarily long returns. For them we
use a second test. Fix the origin of \(x\) by the
[zero-level integral](../../ADS_COMPONENTS.md#when-l0-j0)
\[
             x=Q_x-\tfrac32 Q(\log(GP))_x,\qquad X=x/\sqrt Q.
\]
The C starting coordinate is \(-2\). The terminal coordinate is
minus the right slope on A and half the right slope on B.
Thus **fixing the right slope fixes the terminal position**.
This gives a sixth state variable in addition to those of the
[fixed-slope test](zero_slope_cone.md). A nonzero tangent to the
same limiting face fixing the right slope has \(\delta x_R=0\).
Hence \(\delta X=O(\sqrt Q)\) at fixed \(Q\).
Indeed \(x=x_R-Q/k_R+O(Q^2)\), with
the same differentiable expansion by the analytic cap inverse.

Set \(Y=(G,A,b,U,V)\), \(f=Y_s\), \(y=-\log Q\).
At a cut with \(b>0\) use the fixed-\(Q\) variation
\(Z=\delta Y+2\delta\ell\, f/b\). Compute the additional component
\(\xi=\delta X\) from that column using
\[
 \begin{split}
  GP&=2G^2(1-G)+G(rA+U)-A^2,\\
  S=(GP)_s&=2G(A+rU)+G^2V-AU,\qquad X=r-\tfrac32 S/(GP).
 \end{split}
\]
The [symbolic check](verify_zero_faces.py) verifies both differentiated
polynomials. The inverse requires an enclosure of \(GP\) away from zero.
With \(t=1/b\) and \(D_5=\partial_Y(f/b)\), the variation evolves by
\[
 \frac{d}{dy}\binom{Z}{\xi}
    =D_6\binom{Z}{\xi},\qquad
 D_6=\begin{pmatrix}D_5&0\\ -t^2 e_3^\top&1/2\end{pmatrix},
 \qquad e_3^\top Z=Z_b .
\]
Indeed \(X_y=1/b+X/2\). The entries of \(D_5\) are given
[explicitly in (2)](zero_slope_cone.md#3-comparing-at-fixed-q).

The following boxes give separate sufficient tests. Their respective
integer matrices \(C,E\) appear in [the verifier](zero_faces.cpp).
In each require \(A,U,V>0\).

| Matrix \(M\) | \(b\) at least | \(G\) at least | \(A\) at most | \(U\) at most | \(V\) at most |
|---|---:|---:|---:|---:|---:|
| \(C\) | 2.25 | .60 | .24 | .18 | .54 |
| \(E\) | 2.5 | .80 | .14 | .10 | .30 |

On a match the [forward barrier](zero_cone.md#forward-bounds-on-the-matched-solution)
gives \(b_s>0,\ G<\min(1,(b^2+4)/12)\) and \(0<V/U<3\)
with \(GV/U<b\). Thus \(G\) increases, \(U\) decreases,
\(V<3U\), and the upper face of \(A\) points inwards in each box.
These bounds persist to the right axis. They use \(0<G<1\)
inside and the right regular jet, which also hold at \(K=0\).

The exact checker proves
\[
                  D_6^\top M+M D_6-\tfrac{14}{25}M\succ0
\]
throughout each box with the stated bound on \(G\). Take the interval
\([0,5/13]\) and divide \([5/13,1/b_{\min}]\) into six equal parts.
For each \([l,h]\) use \(G\le\min(1,(l^{-2}+4)/12)\), taking 1 at
zero. As in the [Bernstein test](zero_slope_cone.md#4-the-exact-matrix-inequality),
test the sixteen vertices in \(G,A,U,V\) and the three coefficient
pairs \((t,t^2)=(l,l^2),((l+h)/2,lh),(h,h^2)\). The dependence is
separately affine in the four states and linear plus constant in
the pair. Rational symmetric elimination proves positivity at all
\(7\cdot16\cdot3=336\) tests for each matrix.

If the two incoming columns at fixed \(Q\) span an \(M\)-positive
plane, every nonzero linear combination has energy growing at least
as \(e^{14(y-y_0)/25}\). No such combination can be a regular
variation fixing the right slope, since all six components would
be bounded. To test positivity the verifier takes two linear
combinations with binary rational coefficients and checks the
\(2\times2\) Gram matrix by interval arithmetic. Its strict
positive definiteness already implies independence. There is no
assumption about accuracy of the numerical preconditioner.

## 5. Coverage, arithmetic and replay

The [program](zero_faces.cpp) enables the log-scale calculations
in [the divided integrator](zero_divided.cpp) with
`PC3461_FACE_SLOPE`. The ordinary order-zero direct tests retain
their original operations. Units of subdivision are as follows.

* A and B each cover \(0\le g\le1\) in 64 equal parts.
  Use 32 equal intervals on \(0\le w\le2\), then unit widths up to
  8, and also \([8,48]\) on B. These suffice since
  \(g/2+3p/16+D/48\le1\). This estimate uses only the scalar equations
  and \(0<G<1\) in the interior, so it includes the exceptional limits.
* C covers \(0\le128q\le86\) in unit parts with \(0\le w\le16\).
  Off \(44\le128q\le58\) use the same mesh as A with \([8,16]\)
  appended. In the central fourteen parts divide each unit in
  \(128q\) and the interval \([.75,.875]\) in \(w\) into sixteen
  equal parts each. The other four \(w\) intervals have endpoints
  \(0,.75,.875,2,8,16\), skipping the central interval just covered.

The meshes include both ends. At most 60 bisections are allowed,
each halving the larger radius, starting with dyadics of denominator
at most \(2^{12}\). Since the largest starting radius is 20, even
after equalizing the two radii all endpoint sums are exactly
representable. The recorded maximum depth is 28.

At either start use the [regular jet expansion](../../SHOT_EXAMPLES.md#initial-series)
of degree 22 with \(T=1/1024\). Use the small disk from
[the interval estimates](zero_interval.md#cover-and-arithmetic) if
its guards pass. Otherwise enlarge the \(G\) ball as follows.

| \(T\) radius | Perturbation radius | \((|g|,|a_0|,|\lambda|)\) bounds | Weights | Value error |
|---|---|---|---|---|
| \(1/128\) | \(1/32\) | \((.55,1,2)\) | \((.75,8,2,10)\) | \(2^{-64}\) |
| \(1/256\) | \(1/256\) | \((1.02,7,52)\) | \((1.1,8,2,10)\) | \(2^{-32}\) |

Here \(a_0=p-2g(1-g)\). The checker verifies both self-map and
Lipschitz bounds. For warp weight \(R_*\), radius \(\rho\),
\(D_*\) bounding \(|\lambda|\), let \(C=6R_*+2,\ B=(1-2C\rho)^{-1}\).
Use numerator bounds
\((8,8C+2D_*,4C+10R_*,20+30C\rho)\).
For the Lipschitz bounds replace \(C\) by \(C+6R_*\) and \(10R_*\)
in the third entry by \(20R_*\). The reciprocal of the denominator
has Lipschitz bound \(12R_*\rho B^2\). The log-scale series follows
from \(H\,d\log R/dT=C_0\), with \(\log R(0)=0\) at the initial
end and \(|\log R|\le \rho B C\). At the cut \(R=32\sqrt Q\).
The Cauchy tail in the table also bounds this series. Divide the
value errors by the perturbation radius for their derivatives.

The [degree-14 step and rounding bounds](zero_interval.md#cover-and-arithmetic)
are unchanged. For \(\ell\) and its variation integrate the enclosed
polynomial in \(r/2\) and its tangent, adding the entire step
remainder times half the step duration, as in the
[earlier scale calculation](zero_ridge.md#first-pass-fixing-the-angular-constant).
If \(\ell>9\), no target is possible. The endpoint positions give
length at most 129 even for ratio up to 64 in the tested orientation,
and \(Q_{xx}\ge-2\) bounds \(Q\) by the product of the distances
to the axes. On the exceptional profiles the lengths are 3 and
\(3/2\). To evaluate (2), use the degree-14 exponential of the
argument divided by 64 with remainder \(2^{-65}\) on
\([-1/4,1/4]\), then square six times. Larger arguments trigger
subdivision. All other exclusions are the cap sign and ratio
bounds, jet bounds, \(0<G<1\), and the forward bounds in §4.
On C the [rising-peak exclusion](zero_peak.md) applies because
the proof uses only \(P>0\) in the interior and
\(6G+P/G-4>0\) at the high maximum, still strict for \(K=0\).

| Face | Terminal boxes | Boxes passing the derivative test |
|---|---:|---:|
| A | 426,367 | 112,343 |
| B | 430,357 | 118,256 |
| C | 1,122,301 | 593,018 |

From the problem root, run the [driver](verify_zero_faces.py)
with Python, SymPy and a strict IEEE binary64 Clang build.

~~~sh
python3 -B research/detached/verify_zero_faces.py --jobs 16
~~~

It compares subdivisions against the [saved output](zero_faces_replay.txt).
The faster `--records-only` option verifies the constants,
symbolic identities, 672 matrix tests, coverage and counts.
It skips all adaptive trajectory calculations.

