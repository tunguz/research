# An upper-fold criterion and a failure of convexity at every order

Use ordered axes, \(\Lambda=-1,\ c=1\), and a free slope ratio.
Put \(g=G(0), p=P(0), D=K/(2gp), w=p+D,\ q=D/w\) in the
unit inward normalization. Write \(S_n\) for the completed order
including the two affine marks below resonance, and \(C_n\) for
its component containing the affine resonance curve. Use the
[analytic shot](../../../UNIFORM_SHOT.md)
\[
 F(g,q,w)=I(g,(1-q)w,2gq(1-q)w^2)-(n+1).
\]
This note separates a sufficient test from an obstruction to
stronger tests. The [order-eight reversal](reversal.md) and
[high-order folds](limit_sign.md) disprove the general graph
conjecture suggested by the sampled roots. The weaker sufficient
test for detachment alone makes no assertion of global uniqueness.
Section 3 gives an unconditional all-order result using the existing
end analysis. None of these arguments is formalized in Lean.

## 1. Test only tangencies that could be local maxima

**Criterion.** Fix any order. At every non-affine match require
\[
                F_w=0\quad\Longrightarrow\quad F_g F_{ww}<0.       \tag{1}
\]
Here \(F_g\) holds \(q,w\) fixed. Equation (1) suffices for
signed connectivity. It makes no demand on the sign of the shooting
derivative at transverse points. The sign in (1) is invariant under
multiplication of the local defining function by a smooth unit.

Indeed, fix any \(q\in(0,1)\) attained on a hypothetical detached
component \(T\). On this slice \(g\) attains its maximum in \(T\).
To see this, take a maximizing sequence. The [jet bounds](../../../ADS_RAYS.md#1-local-and-global-control-of-the-sets)
bound \(w\), and positive \(K\) bounded away from zero gives
[compactness](../../../COMPACTNESS.md). The only other possibility
has \(K\to0\) on a subsequence. Both endpoints of a detached family
then have type C by the [boundary exclusions](../../../AXIS_PARITY.md#5-extending-the-cubic-exclusion-test-to-zero-angular-constant),
so \(g\to0\), impossible for this sequence.

At the maximum, \(F_w\ne0\) would let \(g\) increase at fixed \(q\)
by the implicit function theorem. The local path stays in \(T\).
If \(F_w=0\) and \(F_g\ne0\), the same argument with \(w\) free gives
\(g'=0,\ g''=-F_{ww}/F_g\le0\). When \(F_g=0\) the product in
(1) vanishes. Thus **every** \(q\) attained by \(T\) supplies a
failure of (1), even if the matching equation is singular.

If only exclusion of detached components is wanted, even a single
failure with the additional equation \(F_q=0\) is necessary. Indeed
maximize \(g\) over the entire component by the same compactness
argument. A nonzero \(F_q\) would again permit \(g\) to increase.
At this point both partial derivatives in the original \(p,D\)
directions vanish, since the change from \(p,D\) to \(q,w\) at
fixed \(g\) is invertible. For \(F_g\ne0\) the entire matrix
\(F_gD^2_{(q,w)}F\) must be positive semidefinite by the
second-derivative test. This last condition is automatic when
\(F_g=0\). It does not by itself exclude singular matches.

**Stronger conclusion if (1) also holds at affine matches.**
In this case \(S_n\) is one analytic graph \(w_n(g,q)\) on the
open square and \(F_w\) never vanishes there. In fact at fixed
\(q\) the projection onto \(g\) is proper over compact subintervals
of \((0,1)\). By the [fixed-axis boundary analysis](../../../AXIS_PARITY.md#1-three-cuts-with-g-held-fixed),
a limit \(K\to0\) there cannot have \(p,D\to0\) together, while
their ratio is fixed. The fibers are finite and for \(g\) close to
one they have exactly one point by [the large-warp theorem](../../../AXIS_PARITY.md#6-an-entire-fixed-warp-diagram-near-g1).
By (1) each critical point of the projection is a strict nondegenerate
minimum. On any compact strip they are isolated and finite. As \(g\)
increases across a critical level each minimum adds two points and
no point can be lost. Since every \(g\) already has at least one
match, the count near one rules out any minima. The implicit function
theorem now gives the graph. Conversely \(F_w\ne0\) everywhere
trivially implies (1).

## 2. A one-dimensional maximum test on the graph

Assume the stronger hypothesis above. Write
\(x=\log(g/(1-g)),\ y=\log(q/(1-q)),\ k(x,y)=\log K\)
on the graph, \(u=k_x,\ v=k_y\).
The function \(k\) tends to \(-\infty\) off compact sets by
fixed-order compactness and the strict positivity of the three jets.
It suffices for the full angular count to prove
\[
        u=0\ \Longrightarrow\ k_{xx}<0,\qquad
        u=v=0\ \Longrightarrow\ \det D^2 k>0.                     \tag{2}
\]
For each fixed \(y\), every critical point in \(x\) is then a
strict maximum. There must be exactly one, \(x=X(y)\), since
between two such maxima there would be a minimum. Put
\(h(y)=k(X(y),y)\). Then
\[
     h'=v(X(y),y),\qquad h''=\det D^2 k/k_{xx}\quad\text{on the ridge}.
\]
Again \(h\to-\infty\) at both ends, and every critical point
is a strict maximum. Thus \(k\) has one critical point, a
nondegenerate maximum. At every lower level the two monotone
\(x\)-branches exist over the open interval with \(h\) above that
level and join at its two endpoints. This gives a single completed
circle. The [known upper diagram](../../../FINITE_PROGRESS.md#2-angular-transitions-and-detachment)
and the two transverse affine marks below resonance give the signed
counts. In particular (2) requires no curvature bound away from the
ridge, or even a determinant bound away from its critical points.

## 3. A straight line has at least four matches at every order

**Theorem.** For each fixed \(n\), for every sufficiently small
\(K>0\), there is a straight line in the ordinary \((g,p)\) plane
which meets the Kerr-attached negative-sign order-\(n\) locus at
least four times at that same \(K\). Three intersections are
transverse and belong to a single smooth arc at fixed \(K\).
The smallness threshold can depend on \(n\).

Use the [large-warp asymptotics](../../../AXIS_PARITY.md#6-an-entire-fixed-warp-diagram-near-g1).
Let \(\nu=(\sqrt5-1)/2\) and \(\lambda_n>0\) be the coefficient
there. Put \(z=\sqrt{(1-\rho)/(1+\rho)}\), so the type-0 chart has
\(\epsilon=\sqrt K(z+1/z)\). In the following affine coordinates
at fixed \(K\),
\[
      X=\frac{1-g}{\lambda_n K^{\nu/2}},\qquad Z=\frac{\sqrt2 p}{\sqrt K},
\]
the chart gives
\[
      X=(z+1/z)^\nu+o(1),\qquad Z=z/\sqrt g=z+o(1).
\]
Convergence is in \(C^2\) on every compact positive \(z\)-interval,
by the bounds there on \(\partial_\rho,\epsilon\partial_\epsilon\).
These profiles have negative inward \(W=G'''/G\) and belong to \(C_n\).

Take the line \(X=3/2+Z/4\). The difference
\(f(z)-3/2-z/4\), with \(f=(z+1/z)^\nu\), has signs
\(+, -, +, -\) at \(z=1/2,1,10,32\), respectively.
The bounds \(3/5<\nu<5/8\) suffice, as checked by
[integer powers](experiment_cert.py). All three zeros are simple.
In fact \(f''\) has the sign of
\[
            (\nu-1)z^4+(4-2\nu)z^2+\nu+1 ,
\]
which changes sign just once for \(z>0\). Rolle's theorem
permits only two zeros of \(f'-1/4\). They already occur
between consecutive roots. The three transverse intersections
therefore persist for every sufficiently small \(K\).

For the fourth intersection extend this **same line**, now writing
\[
 p_K(g)=2\sqrt2\left(\frac{(1-g)K^{(1-\nu)/2}}{\lambda_n}
                         -\frac32\sqrt K\right),\qquad
 D_K(g)=\frac{K}{2g p_K(g)} .
\]
On \(0<g\le1/4\) the first function is positive and comparable
to \(K^{(1-\nu)/2}\) for small \(K\). Here \(g p_K(g)\) increases
strictly. Thus \(D_K\) decreases from infinity to \(o(1)\).
Let \(d_n,B_n\) be the [separating bounds](../../../ADS_RAYS.md#3-a-transverse-path-and-the-order-of-the-components).
On the segment \(d_n/2\le D_K\le B_n+1\), both \(g,p\to0\)
uniformly, since \(g=O(K^{(1+\nu)/2})\).
The two ends of this segment therefore lie in the two regions
\(g+p+D<d_n\) and \(g+p+D>B_n\). Separation gives an intersection
with \(C_n\). The entire segment satisfies
\(D-2(1-g)(p-g)>0\), hence \(W(0)<0\) by the axis equations.
This proves the assertion. This argument makes no claim that the
fourth intersection is transverse or on the same arc at fixed \(K\).
Membership in \(C_n\) gives attachment with \(K\) allowed to vary.

The first three intersections alone rule out a convex enclosed
domain with this arc in its boundary. More directly the limiting
arc changes the sign of curvature. Thus global convexity in the
unscaled \((g,p)\) chart cannot be a uniform proof strategy.

## 4. Certified counterexamples in other coordinates

Use [the open-side partition](../../../NODAL_DOMAINS.md#2-two-open-sets-for-each-order).
The [Arb verifier](experiment_cert.py) obtains the following strict
sides at order four, \(K=0.02554\), for \(t=-6,-1,0,1,5\).
All displayed decimals in this section are exact.

| Coordinates of the line | Sides |
|---|---|
| \(g=(41/40)^t/10,\quad D/p=(17/33)(9/8)^t\) | high, low, high, low, high |
| \(g=0.1+0.0025t,\quad q=0.34+0.0265t\) | high, low, high, low, high |

Use \(p=\sqrt{K/(2g(D/p))}\). In the first row the line is straight
in \((\log g,\log(D/p))\), equivalently in \((\log g,\log p)\).
In the second row it is straight in \((g,q)\).
On either segment \(g,D/p\) increase, \(p\) decreases, and
\(2(1-g)(1-g/p)>D/p\) even at the right end. Thus \(W(0)>0\)
throughout. The four disjoint open intervals each contain a
positive-sign order-four solution. In particular the low side in
these charts need not be convex. Multiple intersections with
a line give no evidence by themselves of detachment.

A third check concerns changing \(g\) alone in the jet octant.
At order two with \(p=0.4785,\ D=0.319,\ K=2gpD\), the sides
at \(g=0.0001,0.001,0.01\) are high, low, high. Again
\(W(0)>0\) throughout. The nodal side is not monotone in \(g\)
at fixed \(p,D\). This is compatible with (1).

## 5. Numerical test beyond the solved orders

The [diagnostic](experiment.py) probes orders 0–12, 14 and 16
on 25 values of \(g\) and 37 of \(q\), giving 13,875 root searches.
It reuses the [divided shooting code](../rays.cpp), with the nodal
rank cap raised to 18 in a temporary build. It bisects the largest
allowed \(w\) interval after checking the two sides near its ends,
then polishes one root and differentiates the return in two-double
arithmetic. The residual \(\phi\) here is the local tangent of the
phase mismatch in that code. The normalized radial derivative and
the implicit log derivatives at the fitted root are
\[
 P_*=\frac{w\phi_w}{g(1-g)|\phi_g|+q(1-q)|\phi_q|+w|\phi_w|},
 \quad u=(1-g)(1-2g\phi_g/(w\phi_w)),
 \quad v=1-2q-2q(1-q)\phi_q/(w\phi_w).
\]
Each of the 555 sampled \((n,q)\) columns had exactly one observed
sign change of \(u\), from positive to negative with increasing \(g\).
The program refines those brackets by linear interpolation and new
shoots to \(|u|<10^{-9}\). At the refined points \(v\) decreased
strictly with increasing \(q\) at every tested order, from positive
to negative. The two runs gave the following results.

| Diagnostic | Right cut −10, degree 26 | Right cut −12, degree 28 |
|---|---:|---:|
| Minimum \(P_*\) on mesh | 0.38923248 | 0.38923248 |
| Minimum \(1-\lvert v\rvert\) on mesh | 0.062116088 | 0.062116088 |
| Smallest adjacent decrease of \(v\) on the ridge | 0.0028208827 | 0.0028208827 |
| Largest absolute phase mismatch | \(5.92\,10^{-14}\) | \(6.66\,10^{-14}\) |
| Largest relative \(K\) mismatch | \(6.49\,10^{-15}\) | \(7.24\,10^{-15}\) |
| Largest midpoint discrepancy | \(9.55\,10^{-9}\) | \(2.09\,10^{-12}\) |

The two cuts agreed to within \(1.8\,10^{-15}\) in \(u,v\)
at printed binary64 precision. Both runs use the same solver.
Bisection targets a single crossing and can miss additional sheets,
including an entire family disconnected from Kerr. The diagnostics
support further work on (1)–(2), with no proof of those inequalities.

For reproduction, from PC-3461 use Python with assertions enabled,
python-flint for the certificate, and C++17 Clang for the numerical
diagnostic.

~~~sh
python3 -B research/detached/general/experiment_cert.py
python3 -B research/detached/general/experiment.py --jobs 8
~~~
