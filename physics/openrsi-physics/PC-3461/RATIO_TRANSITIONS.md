# Angular transitions on a growing range of prescribed slope ratios

Use the normalization of [the fixed-order ratio theorem](SLOPE_ARCS.md).
The result here treats the angular projection **after fixing a slope
ratio**. These folds are different from critical points on the full
two-dimensional order surface. The constant in the previous
fixed-order assertion depended on the order. Here we give a common
shift and the asymptotic transition laws in the joint limit.

Write \(N=n+1\), \(r=\log(k_R/k_L)\),
\(d(K)=\pi\gamma/\omega\) as in [the tail estimate](TAIL_EXTERIORS.md),
and
\[
 d_0=d(0)=2\pi/\sqrt{15},\qquad c=-d'(0)=32d_0/3.
\]
The positive constants \(\beta_j\) are the right slopes from
[the exterior theorem](EXTERIOR_COUNT.md) in its normalization,
\(\beta_j e^{-(j+1)d_0}\to B_*>0\). Let
\(\Omega_0=\Omega_2=1/2,\ \Omega_1=1\).

## The joint diagram

There exists a constant \(C\) independent of order such that, for
**every** \(n\ge0\) and **each** prescribed
\[
                        r\ge N d_0+C,                         \tag{1}
\]
the entire order-\(n\) locus as \(K\) varies consists of the
following disjoint regular open arcs. Each has one nondegenerate
maximum \(T_{\alpha,n}(r)\) of \(K\) and no other critical points.

| \(\alpha\) | Orders | Sign at the first axis |
|---|---|---|
| 0 | all | negative |
| 1 | \(n\ge1\) | positive |
| 2 | \(n\ge2\) | negative |

All points are non-affine and attached to Kerr. The maxima decrease
strictly down the table. Each row contributes two profiles below its
maximum at positive \(K\), one at equality and none above. Thus when
all rows are present the total is \(6,5,4,3,2,1,0\) as the angular
constant increases. At \(r\le-Nd_0-C\) use the positive ratio
\(-r\) and multiply the signs by \((-1)^{n+1}\).

The following approximation resolves the scale where a fixed-order
exponential formula ceases to be uniform. Let \(W_0\) be the
nonnegative inverse of \(w\mapsto we^w\) on \(w\ge0\) and put
\[
    Z_{\alpha,n}=2cN\Omega_\alpha^2\beta_{n-\alpha}^2 e^{-2r}.
\]
Uniformly over (1), as \(n\to\infty\),
\[
 \boxed{\displaystyle
  2cN T_{\alpha,n}(r)=W_0(Z_{\alpha,n})+
                      o\!\left(\min\{1,W_0(Z_{\alpha,n})\}\right).}    \tag{2}
\]
The constants are given by the same simple fold test as in the
passage chart. The common additive cutoff \(C\) remains existential.

## Proof of coverage and monotonicity

Choose a small fixed \(K_1>0\) within the uniform small-level
range in [the slope theorem, §4](SLOPE_ARCS.md#4-a-single-small-k-range-for-all-orders).
For \(K\ge K_1\), the quantity \(r-Nd_0\) is bounded above
uniformly in order. Indeed for bounded orders use
[positive-level compactness](COMPACTNESS.md) and the gap below
\(K_*\) at fixed order. For unbounded orders and \(K\) in a
compact interior band use
[the fixed-band ratio estimate](FIXED_K_TAIL.md),
\(r\le Nd(K)+O(1)\), where \(d(K)<d_0\). Near the upper end,
[monotonicity in the upper strip](EXTREMAL_SLOPES.md#6-varying-k-at-a-prescribed-ratio)
bounds the maximum ratio from above by that at the fixed lower
cut of this strip, whenever the order occurs above the cut.
The fixed-band estimate applies at that cut. Increasing \(C\)
therefore excludes every solution at \(K\ge K_1\).

On \(0<K\le K_1\) we have \(d(K)\le d_0\). Hence (1) puts us
in the region \(r\ge Nd(K)+C\) of the uniform small-level theorem.
In its notation let \(r_{\alpha,n}(K)\) be the ratio height on
the indicated arc. The proof there and the
[uniform vertex formula (8)](TAIL_EXTERIORS.md#the-incoming-scale)
give, uniformly in \(n\) as \(K\downarrow0\),
\[
 \begin{split}
 r_{\alpha,n}(K)
  &=N(d(K)-d_0)+\tfrac12\log(1/K)
          +\log(\Omega_\alpha\beta_{n-\alpha})+o(1),\\
 K r'_{\alpha,n}(K)
  &=(N-\alpha)K d'(K)-\tfrac12+o(1).                            \tag{3}
 \end{split}
\]
The second line requires derivative estimates. For bounded orders
it follows by inversion of the fixed-order maximum formula.
In the joint limit substitute
\(\epsilon=\sqrt K/(\Omega_\alpha\sqrt{1-\rho^2})\) into the
vertex formula
\[
 r=(N-\alpha)d(K)-\log\epsilon+\log B_*+E_\alpha .
\]
At the maximum \(\rho=o(1)\) and its derivative contributes zero
by stationarity. At fixed \(\rho\),
\(K\partial_K E_\alpha=\epsilon\partial_\epsilon E_\alpha/2=o(1)\)
by the two-derivative bound in the cited proof. This gives (3).
Moreover throughout each sufficiently small vertex chart the same
partial derivative formula holds at fixed \(\rho\), since the
error bound is uniform up to the closed sides. For fixed orders
use the corresponding [estimate (4)](SLOPE_ARCS.md#2-the-complete-set-in-the-region-of-large-ratio).
The derivative is strictly negative after decreasing \(K_1\)
and the common chart size if necessary. Here \(d'<0\) follows
by differentiating in the upper homogeneous root \(m>1/3\).

For clarity about connectedness on a prescribed ratio, use the
three charts with \(0<\epsilon<\epsilon_0,\ -1<\rho<1\).
One may take \(\epsilon_0\) common by using the uniform high-order
charts and finitely many fixed-order charts. Choose it small enough
that all their \(K\)'s are below \(K_1\). On
\(\epsilon=\epsilon_0\), the difference \(r-Nd_0\) is bounded above
by the scale estimates. The same holds outside these charts in the
small-\(K\) region. Otherwise a sequence of unbounded positive
offset either has bounded orders, contradicting fixed-order
coverage, or tends to high order with \(K\to0\), contradicting
[vertex coverage](TAIL_EXTERIORS.md). Select \(C\) larger than
all these bounds. At every fixed \(\rho\), \(r\to+\infty\)
as \(\epsilon\downarrow0\) with the order fixed, and
\(\epsilon\partial_\epsilon r=2K\partial_K r<0\).
There is exactly one solution \(\epsilon(r,\rho)\) in each chart.
In particular the arc is a single graph and both ends have
\(K\to0\).

The height \(r_{\alpha,n}(K)\) decreases strictly from infinity
as \(K\) increases from zero by (3). Every prescribed \(r\) in
(1) thus cuts each height graph exactly once, after increasing
\(C\) above their values at \(K_1\) minus \(Nd_0\).
The nonzero fixed-\(\rho\) derivative converts the nondegenerate
maximum in \(\rho\) at fixed \(K\) into a nondegenerate maximum
of \(K\) at fixed \(r\). This follows by twice differentiating
the implicit equation at \(r_\rho=0\). The sign, ordering,
attachment and counts now follow from the uniform slope theorem.

## Inversion and spacing of the three transitions

At \(T=T_{\alpha,n}(r)\), first use (3) and
\(\log\beta_{n-\alpha}=(N-\alpha)d_0+O(1)\).
Uniformly over (1), \(T\to0\) as \(n\to\infty\), by the
fixed-band and upper-strip arguments above with any smaller
positive lower cut. Since \(d_0-d(T)\ge cT/2\) for small \(T\),
\[
                  cNT\le\log(1/T)+O(1).
\]
This gives \(T=O(\log N/N)\), by separating \(T<1/N\).
Thus \(NT^2=o(1)\). In the first line of (3) replace \(d(T)\)
by \(d_0-cT+O(T^2)\). The derivative constant follows from
\(K_{\rm hom}'(1/2)=-1/2\) and
\((\log d)_m(1/2)=16/3\).
Writing \(Y=2cNT\) gives
\[
                       Y+\log Y=\log Z_{\alpha,n}+o(1).
\]
The inverse has derivative \(Y/(1+Y)\) and its logarithm has
derivative \(1/(1+Y)\). Applying both estimates gives (2), even
when \(Z_{\alpha,n}\) tends to zero arbitrarily fast.

In particular, put \(s=r-Nd_0\) and
\(B_\alpha=2c\Omega_\alpha^2 B_*^2 e^{-2\alpha d_0}\).
The following limits hold along the respective sequences.

* For \(s-\tfrac12\log N\to+\infty\),
  \(T_{\alpha,n}\sim\Omega_\alpha^2\beta_{n-\alpha}^2 e^{-2r}\).
* For \(s-\tfrac12\log N\to u\) finite,
  \(2cNT_{\alpha,n}\to W_0(B_\alpha e^{-2u})\).
* For \(s-\tfrac12\log N\to-\infty\), still with \(s\ge C\),
  \[
    2cNT_{\alpha,n}=\log N-2s-\log(\log N-2s)
                                  +\log B_\alpha+o(1).
  \]
  The two consecutive gaps after multiplication by \(2cN\)
  tend to \(2(d_0-\log2)\) and \(2(d_0+\log2)\), respectively.

These follow from (2) and the elementary small and large
argument expansions of \(W_0\), obtained by substitution in
\(w+\log w=\log Z\). They quantify the distinct angular levels
even when their leading terms agree. They leave the transition
problem at comparable slopes open.
