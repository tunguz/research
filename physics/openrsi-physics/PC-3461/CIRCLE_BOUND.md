# Bounding extra circles by local discriminant orders

Fix \(0<K<32/729\) and the positive extreme \(r\ge Nd-H\) in
[the gap count](GAP_OSCILLATIONS.md), with \(H\) sufficiently
large and fixed. Write \(\xi=\operatorname{sgn}W(0)\). At all
sufficiently large orders, the extreme consists of an
interval through a resonance and finitely many circles.
Write \(m_\xi(K)\) for the number of circles of sign \(\xi\)
given by [fixed-level stabilization](TAIL_STABILIZATION.md).
Each sign occupies one half of the interval.

The derivative test below bounds \(m_\xi(K)\) using only
the stable matching equation. It avoids tracing the
nearby exact curves at large \(n\). It counts stationary points
at a singular limit using an integer that can exceed one.
The result gives a sufficient condition for eventual
connectivity. The [double-end calculation](D_TURNS.md) now gives
the exact increment of this sum under a period shift and a second
projection that removes those turns. The [upper estimate](UPPER_DISCRIMINANT.md)
evaluates both local orders near the upper constant shot at every
angle. The [interval calculation](PROJECTED_STRIP.md) proves that
the second sum vanishes throughout an explicit upper strip.
The full angular range remains unresolved.

## 1. The integers

Use the full compact accessible set \(\mathcal Z\) with
\(R\ge-H\) of [the extreme test](GAP_EXTREMES.md). Retain
the points of sign \(\xi\), omitting the affine shot. At
each point take centered coordinates \(u=U_L-U_{L,*}\) and
\(h=h_L-h_{L,*}\) and prepare
\[
                     \Phi(u,h)-y
\]
in \(h\). The monic polynomial has degree \(l\), the order
in \(h\) at \(u=y=0\). It is finite by
[absence of horizontal intervals](ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines).
Let \(\Delta(u,y)\) be its discriminant, using \(1\) in
degree one. Define two successive orders of vanishing
\[
 J=\min\{j:[y^j]\Delta(u,y)\ \text{is not the zero germ in }u\},
 \qquad
             b_*=\operatorname{ord}_{u=0}[y^J]\Delta(u,y).
\]
The [local discriminant argument](GAP_UNIFORM.md#4-bounding-stationary-points-by-a-product-on-a-disk)
shows both are finite. In particular \(J\) is the sum of the
generic multiplicities minus one **per distinct root**, computed
over the punctured \(u\) disk.

These orders do not depend on multiplying \(\Phi\) by an
analytic unit. Indeed, at fixed small \(u\ne0\), write the
distinct roots as \(h_i\) with multiplicities \(l_i\).
In a local chart around \(h_i\) the leading term in \(\Phi\)
is \(a_i(h-h_i)^{l_i}\). The leading squared differences
within the \(i\)-th cluster in the discriminant change by
the factor \(v(u,h_i)^{-(l_i-1)}\) on replacing \(\Phi\) by
\(v\Phi\), by scaling the \(l_i\)-th roots of unity. Differences
between clusters are unchanged in the leading coefficient.
The product of the factors is holomorphic and nonzero on
the punctured disk, independent of permutations. Both it
and its reciprocal stay bounded as the roots approach the
center. Thus it extends as a unit. This proves the invariance
and allows the limiting equation \(\Phi/c_\infty\) to be used.

There is a direct formula using only the prepared polynomial
at \(y=0\). Group its distinct roots in the punctured disk
by multiplicity, and write \(P_e\) for the monic polynomial
of the roots of multiplicity \(e\), each taken once. Its
coefficients are holomorphic through zero by permutation
invariance and boundedness. Take just the groups that occur.
Then
\[
 \boxed{\displaystyle
 b_*=\sum_e e\,\operatorname{ord}_0\operatorname{disc}(P_e)
      +\sum_{e<f}(e+f)\operatorname{ord}_0
                               \operatorname{Res}(P_e,P_f) .}
\]
Indeed the leading within-cluster term in the discriminant
is proportional to \(\prod_i a_i^{-(l_i-1)}\). In \(a_i\)
each \(h_i-h_j\) appears to exponent \(l_j\), up to a unit.
The exponent for a pair of distinct roots after adding in
the between-cluster factor is
\[
        2l_i l_j-(l_i-1)l_j-(l_j-1)l_i=l_i+l_j.
\]
The products of evaluated units have no zero or pole at
the center. Grouping the remaining factors gives the formula.
For example a simple crossing of two distinct smooth graphs
of multiplicities \(e,f\), each regular over \(u\), contributes
\(e+f\). See the [symbolic examples](verify_slope_sum.py).

At any ordinary point \(\Phi=v g^j\), \(v\ne0,\ dg\ne0\),
with \(g_h\ne0\), the integer \(b_*\) is zero by this same
calculation applied to a single graph. The only other points
near a given center are again of this ordinary graph type
in the punctured \(u\) disk, since the distinct roots there
are analytic graphs of locally constant multiplicity.
The central line has no other nearby zero. A finite cover
of the full compact set therefore gives a finite sum
\[
                         B_\xi(K,H)=\sum b_* .
\]
For example a simple vertical turn of a reduced support
\(\Phi=v(u-f(h))\), \(f(0)=f'(0)=0,\ f''(0)\ne0\),
contributes \(1\). An isolated real zero of the form
\(v(u^2+h^2)\) contributes \(2\), even though the real
support has no arc there. In this example accessibility
requires \(v<0\).

## 2. Counting actual stationary points

At all sufficiently high orders the number of stationary
points of the gap in the positive extreme on non-affine
profiles of sign \(\xi\) is **at most \(B_\xi(K,H)\)**.

First the constant upper shot can be omitted. By the
[uniform signed affine chart](SMALL_ANGULAR_GAP.md#2-a-uniform-signed-parameter-near-either-resonance)
and strict convexity there, no non-affine stationary points
can converge to this shot. At every other center use the
product \(\mathcal N_n(u)\) in
[the uniform bound, (6)](GAP_UNIFORM.md#4-bounding-stationary-points-by-a-product-on-a-disk).
On a sufficiently small circle about zero it converges to the
normalized leading discriminant times the product of limiting
derivatives, up to sign. By the
[complex flux formula](GAP_UNIFORM.md#3-the-derivative-on-every-complex-branch)
the latter product is a unit **also at the center**. In fact
each factor is \(-5\pi\gamma^3 e^{-R}/(2\omega^3)\) evaluated
at the corresponding limiting root. The product is symmetric,
and all factors tend to the same nonzero value. The limiting
winding is therefore precisely \(b_*\), by §1. Thus the
number of zeros of \(\mathcal N_n\) in the disk, counted with
multiplicity, is \(b_*\).

There is no extra factor of \(l\) in counting stationary
points. At a single \(u_0\) separate the distinct roots of
the prepared polynomial at that value by small disjoint circles
in \(h\). The product defining \(\mathcal N_n\) factors into
holomorphic cluster products near \(u_0\) by the contour
formula. Each distinct stationary profile above \(u_0\)
forces its own factor to vanish. Its contribution to the
order of the product is at least one. This proves the local
bound, including when several profiles have the same \(U_L\).
Take disjoint small neighborhoods of the finitely many centers
with positive \(b_*\). No further stationary points can remain
along an unbounded sequence of orders by compactness and the
zero local bounds elsewhere.

## 3. A sufficient condition for connectivity

Let \(F(u)\) now denote the periodic limiting gap in
[the oscillation theorem](GAP_OSCILLATIONS.md#1-an-explicit-limiting-periodic-function),
where \(u=Nd-r\). Choose \(H\) at a fixed phase with \(F'(H)<0\)
and sufficiently large. This is always possible by increasing
\(H\) by whole periods. Then
\[
              \boxed{2m_\xi(K)+1\ \le\ B_\xi(K,H).}
\]
Indeed the gap derivative in \(u\) is strictly negative at
the cut on each sign by the uniform approximation in
[the oscillatory range](GAP_OSCILLATIONS.md#2-where-the-oscillations-occur).
Starting at the cut and entering the extreme, \(u\) decreases,
so the gap increases. At the resonance it vanishes. Hence
the half interval has an interior maximum at a non-affine
profile. Every other circle has at least two stationary points.
At arbitrary sufficiently large cuts the same proof without
the half-interval contribution gives \(2m_\xi(K)\le B_\xi(K,H)\).

One can subtract additional known turns of the attached arc
when using large \(H\). For instance, fix a sufficiently
large \(H_0\) of the same phase and take \(H=H_0+2jd\) for
an integer \(j\ge0\). For that fixed choice and sufficiently
large order, between the two cuts each sign has exactly
\(2j\) simple turns by the same approximation. The part
past \(H_0\) still contributes the interior maximum. Hence
\[
                 2m_\xi(K)+2j+1\le B_\xi(K,H).
\]
The subtraction removes those known oscillations from the
upper bound on the number of extra circles.

In particular if \(B_\xi(K,H)<2j+3\) in this last test, the
positive extreme has no additional circle of this sign. Use the
[finite set of angular levels](DETACHED_LEVELS.md#a-finite-set-of-levels)
containing the exceptional levels and one sample in each
remaining interval. If the strict inequality holds for both
signs at each of those levels, with cuts chosen separately,
then **both signed non-affine loci are connected at every
sufficiently high order**. This is a conditional result.
Neither the strict inequalities nor the finite angular sample
set have been computed in general. A large upper bound alone
gives no evidence of a detached component. The proof is
analytic and outside Lean.
