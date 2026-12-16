# Exactly one order-zero profile on each covered ray

Use the [eight slabs and notation](zero_interval.md). At each prescribed
\((g,q)\) in their union there is **exactly one** completed order-zero
match \(w=w_*(g,q)\). It is non-affine. These matches form one graph,
analytic locally even at the boundary of the union. On this graph put
\[
 \mathcal K(g,q)=2gq(1-q)w_*^2,\qquad
 X=g(1-g)(g-3/14)\partial_g+q(1-q)(q-4/11)\partial_q.
\]
Then \(X\log\mathcal K<0\) throughout the covered region.

The assertions concern ordered profiles at specified axis data. They
give no global count at fixed \(K\). Both the [slab certificate](zero_interval.cpp)
and the extra [single-ray verification](zero_interval_unique.cpp) are
computer-assisted proofs outside Lean.

## Reducing the count to one ray

By [properness and simplicity](zero_interval.md#why-two-directions-suffice-here)
the number of solutions is positive, finite and constant on the
connected union. Fix \(g=1/8,\ q=3/4\), so
\(d_0=7/32+5w/16>0\). The new code reuses the necessary conditions
of the slab verifier on \(0\le w\le48\) outside the open bracket
\[
                     2273/4096 < w < 2275/4096 .
\]
Crucially, a leaf with a successful *tangent* test still gets subdivided
here. All 48 final leaves exclude matches, nine by input bounds, nine
by the sign of \(v\) and thirty by the right-end ratio test.

Over the **whole closed bracket** take 34 common Taylor steps from
\(r=32\). The time origin is this initial section. No return condition
is imposed on intermediate parameter values. The final states satisfy
\(4.55<b=-r<4.63,\ |a|=|bA|<.36,\ |d|=|b^2u|<.79\).
Use \(t=1/b^2\) and let \(T\) be the upper interval bound for \(b^2\)
at this cut. For a regular match \(h=bv/u\in[-4,-3]\).

## A finite difference version of the right-end cone

Consider two regular matches in the bracket, with right-end triples
\(Y_i=(G_i,a_i,d_i)\) at their respective \(t_i\).
Give these triples the norm
\(\|Y\|=\max(|G|,|a|/8,|d|/20)\).
The [tangent estimate](zero_interval.md#a-right-end-test-well-before-the-standard-return-section)
extends to differences at common \(t\le\min(t_1,t_2)\),
\[
          |h_2(t)-h_1(t)|\le12\|Y_2(t)-Y_1(t)\|.                \tag{1}
\]
Indeed each solution has \(0<G<1,\ |a|<4.5,\ |d|<6\) and
\(-4\le h\le-3\) along that segment. Their difference satisfies
the homogeneous linear equation whose coefficient matrix is the
average of the Jacobian over the straight segment between the states
at each \(t\). The segment stays in that convex box. The bounds
\(\alpha-|\beta|/12>2\) and the three absolute row estimates
in the cone proof survive averaging by the triangle inequality.
A violation would again force unbounded difference in \(h\) as
\(t\) decreases to zero. This argument requires no family of regular
matches between the two candidates.

On the segment from the larger \(t_i\) to the smaller one,
\(\|Y_t\|\le9\) and \(|h_t|\le8/t\le8T\). Indeed \(H\ge1/2\),
\(|a|<4.5,\ |Ca+d|\le24,\ |(2C+Gh)d|\le30\), and the absolute
numerator of \(tH h_t\) is at most \(2+32t\le4\). Thus, now with
each state evaluated at its own section time,
\[
 |h_2-h_1|\le12\|\Delta Y\|+(108+8T)|\Delta t|.                  \tag{2}
\]
Exactly the same bound applies to derivatives of a regular variation
at moving \(t\), by shifting to fixed \(t\) and applying the original
tangent estimate.

## Uniqueness and the angular derivative

Write \(R=w\partial_w/16\) and \(P=(g-3/14)U+(q-4/11)V\)
for the two [tested directions](README.md). For either \(D=R,P\)
the code takes upper bounds over the whole bracket for
\[
 L_D=D(bv)-h_*Du,\qquad
 C_D=\sup|u|\left(12\sup\|DY\|+(108+8T)\sup|Dt|\right),
 \qquad -4\le h_*\le-3 .
\]
The suprema concern the common final time of the 34 steps.
The computations use the same section times in both directions.

| Direction | Upper bound for \(L_D\) | Upper bound for \(C_D\) |
|---|---:|---:|
| \(R\) | \(-74\) | \(1.38\) |
| \(P\) | \(-156\) | \(2.72\) |

Suppose \(w_1<w_2\) are two matches. Set \(h_*=h_1\) and
\(\sigma=16\log w\), so \(R=\partial_\sigma\) on this line.
The difference in \(bv-h_*u\) is \(u_2(h_2-h_1)\). By (2) its
absolute value is at most \(C_R(\sigma_2-\sigma_1)\).
On the other hand integration of \(L_R\) makes its absolute value
at least \(74(\sigma_2-\sigma_1)\), a contradiction. This proves
the claimed count.

At the unique match set \(h_*=h\). Any nonzero nonnegative
combination of \(R,P\) still satisfies the strict test
\(L_D+C_D<0\), by linearity of the first term and subadditivity
of the norm bounds. A direction annihilating \(dF\) would induce
a regular right variation, as in the [slab proof](zero_interval.md).
Its derivative of \(bv-h_*u\) would have absolute value at most
\(C_D\) by the moving-section bound. Hence \(RF\) and \(PF\)
have the same strict sign at this match. The two nonvanishing
results on all eight slabs and connectedness of the graph propagate
the sign of their ratio. The tangent lift of \(X\) is
\(P-(PF/RF)R\). Since \(P\log K=0\) and \(R\log K=1/8\), this gives
\[
                    X\log\mathcal K=-PF/(8RF)<0.
\]

From the problem root, reproduce the [single-ray replay](zero_interval_unique_replay.txt)
after the [full slab replay](zero_interval.md#cover-and-arithmetic).

~~~sh
clang++ -std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread research/detached/zero_interval_unique.cpp -o /tmp/pc3461-zero-unique
/tmp/pc3461-zero-unique
~~~
