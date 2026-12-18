# A logarithmic slope penalty for the comparison with Kerr

The [vertex counterexamples](hessian_vertex.md) rule out the proposed
universal curvature sign for the original objective. A modification
removes that obstruction. Its global sign is open.

Use [the slope normalization](structural_slope.md), with inward slopes
\((a,h)=(1-h,h)\), \(0<h<1\), length \(\ell\), and
\(r=\log(h/a)\). Write \(T=\tfrac23\log K\),
\(A=\tfrac23\log K_{\rm aff}\). Our choice is
\[
 \boxed{F_c=T-\Phi,\qquad
     \Phi=\gamma A+\tfrac23 c\log(h(1-h)),\qquad
     \gamma=\sqrt2,\quad c=1.}                                    \tag{1}
\]
The logarithm grows in magnitude at either extreme of the slope
ratio. A smooth correction extending to these two ends would still
allow the maxima in the vertex counterexample.

## 1. Why this is still a test for detachment

Every detached component has a local maximum of (1). At any fixed
order all such local maxima, even on the attached component, lie
in a compact subset of the non-affine interior.

Indeed, on each detached component both slopes are bounded away
from zero by [the unequal slope theorem](../../../SLOPE_ARCS.md).
The [attainment argument](structural_slope.md#1-the-two-variables-and-the-maximizing-tangent)
applies unchanged. At an affine resonance, the added term in
\(F_c\) is strictly convex in \(h\) with derivative of the sign
of \(h-1/2\). It therefore reinforces both strict inequalities
in [the Kerr neighborhood argument](structural_slope.md#5-excluding-the-boundary-at-every-order).
At comparable slopes the additional term has a bounded analytic
differential in \(h\), so (9) there still implies \(p=\gamma q\)
along any selected arc approaching zero, impossible by irrationality.
At a degenerating left end, the fixed-order chart in (11) there gives
\(D\log(ha)=1+o(1)\), \(D=\epsilon\partial_\epsilon\).
Consequently \(D F_c\to\tfrac23(2-\gamma-c)<0\). Reflection handles
the other orientation. Positive-strip compactness now gives the claim.

At smooth stationary points the length test in
[the two-direction formula](structural_slope.md#2-curvature-from-one-bounded-field)
uses \(dT(Y)=\gamma A_\ell\), but the incoming field must be recomputed
with
\[
     d(U_L-U_R)(Y)=\gamma A_h+\tfrac23 c\frac{1-2h}{h(1-h)} .
\]
Where \((\ell,h)\) are coordinates, a local maximum requires
\[
  \int\sum_i C_i Z_i(\partial_h X_i)^2\,d\sigma
       \ \ge -\gamma A_{hh}+\tfrac23 c
                    \left(\frac1{h^2}+\frac1{(1-h)^2}\right).
\]
In particular, at equal slopes the field is unchanged and the required
tilt curvature increases by \(16c/3\). At a singular match the
separate singular alternative is still necessary.

## 2. Exclusion at all three vertices

In the joint limit \(n\to\infty,\epsilon\to0\), (1) has **no
stationary point** in any of the three charts of
[the vertex analysis](hessian_vertex.md#1-the-scale-at-which-both-terms-matter).
This part works for any fixed \(\gamma>0\) and \(c>\max(0,2-\gamma)\).

Use \(D\) as above and set \(N=n-\alpha+1\) for the vertex type
\(\alpha\). With \(P=P_\alpha(\rho)>0\) in the open chart,
\(R=32K/(aP)\), formulas (2) and (3) of that analysis give
\[
 D\log(ha)=(1-2a)(1-2NKd'(K)+o(1)),\qquad
 D\log K_{\rm aff}=\frac{2R+1}{R+1}+o(1).
\]
Here \(DK=2K\) and \(d'(0)/d(0)=-32/3\). The term from
differentiating the explicit exponential in \(a\) contributes
\(O(NK/(1+R))=O(NaP)=o(1)\) in the second formula, even when
\(NK\) is large. In the first formula it has favorable sign.
Thus
\[
 \tfrac32 D F_c
 \le 2-\gamma-c-\gamma\frac R{1+R}+o(1)<0 .
\]
This bound holds for every relative rate of \(n\to\infty\) and
\(\epsilon\to0\), including approaches to either side of a chart.

### How large must the correction be?

For \(1<\gamma<2\) the dividing value in this limit is
\(c_*=2-\gamma\). For **each fixed \(0\le c<c_*\)** the type-two
chart still produces strict maxima on the Kerr-connected component
at every sufficiently large order. The equality case is open.

Indeed, set \(p=2-\gamma-c>0,\ q=\gamma-p>0\). In the coordinates
of [the scaled maximum](hessian_vertex.md#2-a-strict-maximum-in-the-scaled-variables),
\(w=e^u\), subtract a constant depending on order from \(3F_c/2\).
The resulting functions converge in \(C^2\) on compact sets to
\[
 p u-\gamma\log(e^u+b(\rho))+\tfrac c2\log(1-\rho^2),
 \qquad b(\rho)=\frac{3+\rho}{16B_*\sqrt{1-\rho^2}}.
\]
This uses \(h(1-h)/E^2\to 2w/(B_*\sqrt{1-\rho^2})\).
At fixed \(\rho\) the unique maximum is \(e^u=pb(\rho)/q\),
with second \(u\)-derivative \(-pq/\gamma\). The reduced value is
\[
  -q\log(3+\rho)+(\gamma+c-1)\log(1-\rho^2)+\text{constant}.
\]
Its derivative has numerator \(-[c\rho^2+6(\gamma+c-1)\rho+q]\)
over \((3+\rho)(1-\rho^2)\). The bracket is strictly increasing
on \([-1,1]\), negative at \(-1\) and positive at zero. Thus
the maximum occurs at a negative \(\rho\), with strictly negative
reduced second derivative. The Schur complement gives a negative
definite full Hessian. The persistence and attachment arguments of
the scaled maximum apply unchanged. In particular the determinant
test for the slope coordinates only uses \(t>0,\rho<0\).

## 3. A compact angular band

On every fixed closed band \(J\subset(0,32/729)\), (1) has **no
local maximum** at all sufficiently high orders. Here a maximum
is tested on the full matching surface, allowing variation of
\(K\) across the edges of the band. This exclusion works with
\(\gamma,c>0\) fixed. The proof uses existing high-order transfer
results, with no estimate for the threshold.

Reflect if needed and consider a sequence with \(r\ge0\).
Write \(b_n=(n+1)d(K)\).
If \(b_n-r\to+\infty\), the
[differentiated slope estimate](../../../SLOPE_SUM.md#3-the-leading-term-in-the-sum)
gives \(s=1/\ell=s_0(K)+o(1)\), \(s_r,s_{rr}=o(1)\) in
regular fixed-\(K\) coordinates. Put \(u=\tanh(r/2)\),
\(m=(2-s)/6\), \(q=-su/2\). Differentiation gives
\[
 \tfrac32\partial_r F_c =
 u\left[c+\frac{\gamma s^2(1-u^2)}4\left(
    \frac1{m^2-q^2}+\frac1{(1-m)^2-q^2}\right)\right]+o(1).
\]
The error also tends to zero with one \(r\) derivative, since
\(K_{\rm aff}\ge K\) stays bounded below. Vanishing forces
\(u\to0\). Then the second derivative of \(3F_c/2\) has lower
limit at least \(c/2>0\), excluding a maximum.

Otherwise take a subsequence with \(r\ge b_n-H\) for some fixed
\(H\). The [uniform extreme chart](../../../TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme)
and [transversality on the middle band](../../../FULL_PROJECTION.md)
give coordinates \((\tau,v)\), with \(\tau=\log K\) and one
of the two left jet coordinates \(v\). Indeed the exact matching
equation converges through fixed derivatives to the stable test,
whose gradient in the two left coordinates is nonzero at every
limit of actual matches, including the homogeneous limit.
After passing to a subsequence the implicit derivative is bounded
away from zero in the coordinate being eliminated. Thus
\[
     r=b_n+O(1),\qquad r_\tau=(n+1)K d'(K)+O(1).
\]
Both endpoint logarithms \(U_L,U_R\) have bounded first and
second derivatives in this chart. For the right one, recover
the jets from the terminal coordinates of the
[analytic end transfer](../../../TAIL_STABILIZATION.md#3-the-exact-tests-near-the-extreme),
whose uniform holomorphic bounds on the band follow from the
phase-time construction in the uniform extreme chart. The terminal
jets lie near the regular affine cap and \(K\) stays positive.
Only the explicit exponential in the slope ratio has been removed
from these bounded maps.

The [first law](../../../ADS_VARIATION.md) gives
\(\ell+1=\tfrac32[(1-h)U_{L,\tau}+hU_{R,\tau}]\).
Consequently \(\ell,\ell_\tau\) are bounded, using
\(h_\tau=h(1-h)r_\tau=O(n e^{-b_n})\). The slope inequalities give
\(\ell>1/2\), so \(\partial_\tau A=O(1)\) by \(K_{\rm aff}\ge K\).
It follows that
\[
   \tfrac32\partial_\tau F_c
      =c(2h-1)(n+1)K d'(K)+O(1)\longrightarrow-\infty ,
\]
since \(d'<0\) on the band. The derivative is taken at fixed
\(v\), so a fold in \(r\) causes no loss here.

The [uniform upper limit proof](tilt_top.md) now closes the gap
as \(K\to32/729\). The [explicit upper band](tilt_direct.md)
also gives the stationary-point count at \(K\ge K_n\exp(-10^{-5}b^2)\)
for all orders. The [small-\(K\) analysis](tilt_zero.md) reduces the
remaining large-order question to three limiting offset curves.
The [complete derivative signs](ends.md) exclude maxima in that
limit. This leaves the compact interior at the remaining finite
orders open.

## 4. The certified order-four point

At any stationary point of the original objective where \((\ell,h)\)
are local coordinates, \(\partial_\ell\log K=\tfrac32\gamma A_\ell>0\)
by [strict length monotonicity](structural_slope.md#1-the-two-variables-and-the-maximizing-tangent).
Hence \((\log K,r)\) are also coordinates. At fixed \(K\) the
derivative of (1) with respect to \(r\) is now exactly
\(\tfrac23 c(2h-1)\). Therefore **no such point with unequal slopes
remains stationary** for (1). For the [order-four maximum](hessian_census.md)
both the chart condition and \(0.99926716<h<0.99926717\) are
certified, giving
\[
              0.66568954 < (\partial_r F_1)_K < 0.66568956 .
\]
This does not exclude a shifted maximum.

The [driver](hessian_tilt.py) checks this using
[the two-sided shooting code](hessian_census.py). At the order-four
candidate near \(K=4.71485\cdot10^{-5}\), it finds
\(h\simeq0.99926716495\). The smaller singular value of the
coordinate differential on the two-dimensional numerical tangent
space is about \(0.20036\). The original gradient has norm below
\(10^{-10}\), and the modified derivative in \(r\) is about
\(+0.66568955\). These are floating-point diagnostics.

Run the exact symbolic checks with SymPy from the problem directory.
The optional numerical check also needs NumPy, SciPy and a C++17
compiler. It builds the census driver in a temporary directory.

~~~sh
python3 -B research/detached/general/hessian_tilt.py
python3 -B research/detached/general/hessian_tilt.py --example
~~~
