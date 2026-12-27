# Nonlinear first turn on the core

[Cell proof](return_bounds.py) · [Integer comparison](propagate.py) ·
[Slabs](coefficients.json) · [Certificate](certificate.json) ·
[Second grid](refinement.json)

Assume the RT solution, the weighted correction, parity and the
optical-to-physical identities specified in the [axis proof](axis.md).
Use the normalized Bondi equation (1) of the [graph proof](graph.md).
There is no spectral premise for this estimate.

Let \(f\) be the wave at the rising zero. Require \(w_{\rm in}(0)=0\)
and use the maximum of the sup norms of derivatives of orders 0 through
\(k\) as the \(C^k\) norm. Write \(e\) for an upper bound on
\(\|w_{\rm in}-f\|_{C^k}\). For \(k=1,\ e\le4\cdot10^{-10}\)
the solution exists uniquely through \(T+.08\), and there is a unique
positive central turn in this interval. The turn is simple and falling.
The same result holds with \(k=2\). A separate \(C^2\) bound is given
below. These are estimates for a prescribed incoming generator on the
core. They do not give a retention neighborhood.

All times here are physical log-radius times. The timing column uses
the comparison through \(T+.0001\). All the other columns use the
comparison through \(T+.08\). Slopes are magnitudes of \(\partial_s n(s,0)\)
on both end windows of width .08, with the final window extending
also .08 past \(T\).

| \(e\) | \(\lvert s_{\rm turn}-T\rvert\) upper | slope lower | wave error upper | first derivative error upper | second derivative error upper if \(k=2\) |
|---:|---:|---:|---:|---:|---:|
| \(2\cdot10^{-27}\) | \(1.93\cdot10^{-22}\) | 15.599 | \(9.89\cdot10^{-21}\) | \(1.47\cdot10^{-18}\) | \(1.36\cdot10^{-16}\) |
| \(3.5\cdot10^{-11}\) | \(3.38\cdot10^{-6}\) | 15.586 | .000173 | .02556 | 2.366 |
| \(10^{-10}\) | \(9.66\cdot10^{-6}\) | 15.562 | .000495 | .07301 | 6.758 |
| \(3\cdot10^{-10}\) | \(2.91\cdot10^{-5}\) | 15.488 | .001483 | .2191 | 20.273 |
| \(4\cdot10^{-10}\) | \(3.88\cdot10^{-5}\) | 15.451 | .001977 | .2921 | 27.030 |

Thus \(3\cdot10^{-10}\) also works in the older four-component
box \((5\cdot10^{-5},.005,.25,25)\), with primitive norm below
\(1.103\cdot10^{-5}\). We make no such box claim at \(4\cdot10^{-10}\).
Throughout, \((b-y)/(1-y)>.06324\) for \(0\le y<1\).

## 1. Local solutions and continuation

For a local solution take the optical system (2) of [the graph
proof](graph.md#1-physical-and-optical-dynamics), starting with \(Y=1-x\),
\(U=0,\ j=w_{\rm in}(1-x)\). Here \(U\) denotes the optical log Jacobian
only in this paragraph. On bounded \(C^k\) sets, the normalized averages
give uniform bounds on the nonlinearity and its derivatives for a fixed
enlargement of these initial balls. The dilation has norm at most one.
Picard iteration on a short time interval therefore has a lifespan
bounded below in terms of the input bound. The equation for \(U\)
keeps it uniformly small there. Thus \(J\) is bounded away from zero,
\(c=\nu J(1)\int g\ge\nu J(1)\), and the physical time increment has a
positive uniform lower bound too. The converse label construction gives
uniqueness. Restarting with affine labels proves continuation whenever
the \(C^k\) norm stays bounded. In particular one need not postulate a
lifespan as long as the comparison interval.

Inverting \(Y\) and composing gives a continuous \(C^k\) path with time
derivative continuous in \(C^{k-1}\). The characteristic identities for
\(w_y,w_{yy}\) at the highest available order hold in integrated form.
One can first prove them for smooth data and take \(C^k\) limits in the
short-slab formulas. Smooth approximations exist on these same slabs
by differentiating the optical equation, since the top derivatives in
the next level enter linearly with bounded lower-order coefficients.
The primitive \(h\) is obtained by integrating \(w\) and evolving the
axis constant by \(h_s(s,0)=b(s,0)w(s,0)\). Differentiating
\(h_s=(b-y)w+(G-b)n\) recovers the wave equation and verifies this choice.

## 2. Five norms and a symmetric integral estimate

Use the [exact transport and variation formulas](algebra.md), with
background subscript 0 and perturbed endpoint 1. Subtract at fixed
physical \(s,y\), use perturbed characteristics, and write
\[
 u=h_1-h_0,\quad q=u-A_0u=y\Delta n,\qquad
 (U,V,W,D,D_2)=(\|u\|_2,\|u\|_\infty,\|\Delta w\|_\infty,
 \|\Delta w_y\|_\infty,\|\Delta w_{yy}\|_\infty).
\]
Only use the last row for \(C^2\) input. Set the initial mean of \(u\)
to zero once. Since \(|\Delta w(0,y)|\le e y\), the initial vector is
bounded by \(e(1/\sqrt{45},1/3,1,1,1)\), by the variance and absolute
difference integrals in [§1](algebra.md#1-the-three-transport-equations).
This uses the actual zero at the axis and reduces the initial error.

Stop at first exit from \(W\le r=.002\). A dot refers to variation
on \(w=w_0+\theta\Delta w\). Put \(N=\sup|n|\) on this chord and
the slab. With \(S=b_y/y\), use
\[
 |\dot n|\le W/2,\qquad |\dot G|\le G N W,\qquad
 |\dot S|\le W d_S,\quad d_S=2A_2(G(|n|+n^2 N)).
\]
Indeed \(\dot{\log G}\) is \(\dot{\log g}\) minus its \(G\)-mean,
and the oscillation of the latter is bounded by integrating
\(4yN W/2\) over the core.

Write \(k_b=\sup b_y\), \(m=r\sup y d_S\). The primitive equation
has a diagonal \(b_y\) plus the integral operator \(K\) in
[§2 of the algebra](algebra.md#2-varying-the-normalized-lapse), averaged
over \(\theta\). For clarity put \(F=yb,\ L=nF,\ M=n(1-F)\),
\(\ell^2=\int_0^y L^2,\ R_m=\int_y^1 M^2,\ Q=\int_y^1 M(z)/z\,dz\),
and
\[
 a=4[nG-(w_0-n)(1-F)/y],\qquad d=-4[nG+(w_0-n)b].
\]
The row norm squared of \(K\) is
\((ya)^2\ell^2/y^2+d^2 R_m+yS^2+2d b_y Q\). Bound its square root by
\(v\) uniformly. Set \(\bar d=A_0d,\ g_m=M-Q\) and
\(m_1=\int_0^y L(d-\bar d)\). Bound the squared Hilbert–Schmidt norm
of the symmetric part by integrating the following density,
\[
 \tfrac12\left((ya)^2\ell^2/y^2+
 y[g_m^2(A_0(d^2)-\bar d^2)+(g_m\bar d-dQ-S)^2]
 +2(ya)g_m(m_1/y)\right).
\]
The [centered covariance calculation](algebra.md#direct-centered-covariance-used-by-the-numerical-proof)
proves this by integrating the squared kernel sum on one triangle.
It keeps the sign of the mixed term and requires only radial prefix and
suffix integrals. On the first cell skip \(Q\) and bound the row by
\(\sqrt{(ya)^2\ell^2/y^2+d^2R_m}+\sqrt y\,|S|\).
The first triangle and its reflection form a square. Its symmetric
kernel norm is bounded by the original kernel norm there, and hence by
integrating these full row squares. Let \(H\) bound the resulting sum.

The unit constant gives the value \(b(0)-1\) in the quadratic form of
the symmetric part. Thus its negative spectrum uses at least
\((1-b(0))^2\) of \(H\). The diagonal after integration by parts is
\((1-b_{1,y})/2+\int_0^1 b_y\,d\theta\le(1+k_b+m/2)/2\).
The boundary flux at zero has favorable sign. Using an interval for
\(b(0)\) valid on the whole chord gives
\[
 U'\le\lambda U,\quad
 \lambda=(1+k_b+m/2)/2+\sqrt{H-(1-b(0))^2},\qquad
 V'\le k_b V+vU .
\]
These inequalities are understood by integration, including at zeros.

## 3. The other three rows

For fixed scalar coefficients \(A_*,B_*\) the cost of
\(4(A_* A/y+B_* B)\) per unit \(U\) is at most
\[
 \mathcal C(A_*,B_*)=4\sqrt{A_*^2\ell^2/y^2+B_*^2 R_m}.
\]
Indeed \(A,B\) act on disjoint parts of \(q\), with \(\|q\|_2\le U\).
In particular, for \(p\dot b+q_*\dot G\) this gives
\[
 \mathcal B(p,q_*)=\mathcal C(-(1-F)p+yq_*G,-bp-q_*G).
\]
Take upper bounds on the chord and the entire slab after grouping
the signed coefficients. With \(x_+=\max(x,0)\), the three rows are
\[
 \begin{aligned}
 W'&\le w_U U+w_V V+(2k_b-1)_+ W,\\
 D'&\le d_U U+d_W W+(3k_b-2)_+ D,\\
 D_2'&\le t_U U+t_W W+t_D D+(4k_b-3)_+ D_2 .
 \end{aligned}
\]
The corresponding sup bounds are valid along characteristics including
the stationary endpoint. The first two rows here are independent of \(D_2\).

* For \(w_U\) use \(\mathcal C(A_1^*,B_1^*)\) from [the wave
  variation](algebra.md#2-varying-the-normalized-lapse), and for
  \(w_V\) use \(2|Z|\), \(Z=6n^2G-3S\). On the first cell drop only
  \(C/y\) from \(A_1^*\), \(C=2w_0-3n\). Charge
  \(4|C|\sup_{[0,y]}|nb|\) additionally to \(w_V\), using
  \(|A|\le V y^2\sup|nb|\).
* For \(d_U\) use \(\mathcal B(w_{0,yy},C_u)\).
  For \(d_W\) use
  \(2|b_{yy}|+|Z|+|C_n|/2+|C_S|d_S\), with the three grouped
  coefficients in [the slope calculation](algebra.md#2-varying-the-normalized-lapse).
  In particular \(C_S=3yw_{0,y}-4w_0-3w+12n\) uses the running \(w\).
* For the last row use \(P_2,Q_2,H_2\) of the
  [curvature identity](algebra.md#second-derivative-for-smooth-waves).
  Write \(p=w_{0,y}\), \(m_0=n_{0,y}\) and freeze those derivatives
  in all three expressions. Define
  \[
  \begin{aligned}
  S'_0&=4A_3(Gn(m_0+yn^3)),\\
  s_W&=4A_3(G[|m_0|(1/2+|n|N)+y|n|^3(2+|n|N)]),\\
  s_D&=(4/3) A_3(G|n|).
  \end{aligned}
  \]
  The first expression still varies on the segment. Its derivative
  costs at most \(s_W W\). The change when restoring the first
  derivatives at the perturbed endpoint costs at most \(s_D D\)
  because \(\|\Delta n_y\|_\infty\le D/3\). The rest follows by the
  ordinary product rule, including \(|\dot H_2|\le13W\).
  Use
  \[
  \begin{aligned}
  t_U&:\ \mathcal B(w_{0,yyy},P_2),\\
  t_W&:\ G(|P_{2,n}|/2+|P_{2,w}|)+13|S'_0|+
    |Q_2+4y w_{0,yy}|d_S+|H_2|s_W,\\
  t_D&:\ |16Gn^2-13S|+
       |(20nw-48n^2+20y^2n^4)G+12S|/3+|H_2|s_D .
  \end{aligned}
  \]
  The last line groups the terms linear in the two first derivatives
  at the endpoint. This separation avoids any provisional bound on
  the unknown derivative errors.

## 4. Closed cells and normalization

The [independent ray construction](../spectral-independent/high.md#fields-and-cell-arithmetic)
reads the RT dyadics and rebuilds the background, including omitted
coefficients and the full RT correction. No prior numerical ray values
are read. Use optical phase \(\sigma\), radial label \(x\),
\(t=1-x=2-2^{1-z}\) for \(0\le z\le1\), and \(l=\log(2)/\nu\).
Here \(z\) increases from axis to cone. Put
\(E=\exp(-l\int_z^1 q_2)\), \(y=tE\), \(J=dy/dt>0\).
In §4 the \(q_i\) are the RT ray fields. Normalized ray derivatives of
field 4 through order four yield \(n_0=-lq_4/(\sqrt2\,y_z)\)
through four physical derivatives. Thus \(w_0=2n_0+yn_{0,y}\)
is enclosed through three. The optical clock is \(c=\nu-\omega_2(\sigma,1)\).
The background lapse at the axis is \(\nu E(0)/c\).

Every dependent field is bounded at the same physical \(y\) of the
background chart. No tracking of perturbed labels across radial cells
is required. The oscillation of \(\log(g/g_0)\) is bounded by
\[
 \delta=\int_0^1 r y(2|n_0|+r/2)\,dy .
\]
Since \(\int g/\int g_0\) is a weighted average of \(g/g_0\),
\(e^{-\delta}\le G/G_0\le e^\delta\). Multiply the background axis
lapse by this interval, then by \(\exp\int_0^y 2u n_0(u)^2\,du\)
to enclose \(G(y)\). This uses the background radial integral only.
For the remaining chord fields allow \(n_0\pm r/2,w_0\pm r\).
Intersect the average \(b=A_0G\) with \(G-y b_y\) and with the
bounds from monotonicity, \(b(0)\le b\le1\).

On each cell \([a,b_e]\) of the \(t\) mesh, integrate \(J\,dt\)
for length and \(EJ\,t\,dt\) for \(y\,dy\). For a partial signed
integral take the hull of zero and the complete interval charge.
For \(Q\) off the first cell use \(M J/E\) with
\(\int_a^{b_e}dt/t=\log(b_e/a)\). All power means use the identity
\[
 A_i f(tE)=\frac{(i+1)t^{-i-1}\int_0^t u^i E(u)^i J(u)f(y(u))\,du}
                 {(i+1)E(t)^{i+1}} .
\]
The numerator is a normalized average. At the first cell enclose it
by the integrand range excluding the weight. Later the previous mean
has weight \((a/t)^{i+1}\) decreasing from one to
\((a/b_e)^{i+1}\), so the hull of old and updated intervals covers
all intermediate values. In particular
\(\ell^2/y^2=y A_2((nb)^2)\) and \(m_1/y=y A_1(nb(d-\bar d))\).
There is no division by an interval containing the axis in these formulas.

For the cone, bound
\[
 \frac{1-b(y)}{1-y}=\operatorname{mean}_{[y,1]} b_y .
\]
Append cells from the right. If the previous upper mean is \(p\) on
mass \(m\), and the cell upper bound is \(h\) on mass \(s\), bound the
updated mean by \((mp+sh)/(m+s)\). Choose the largest \(m\) and
smallest \(s\) if \(p>h\), the opposite endpoints otherwise. Taking the
maximum with the previous bound covers partial cells. On each cell with
\(y_{\max}<1\), also bound the ratio by
\((1-b_{\min})/(1-y_{\max})\) directly. Take the smaller local bound
before maximizing. Subtraction from one proves the inward speed.

## 5. Time enclosure and stopping argument

The default calculation uses 2,048 optical cells and 1,024 radial cells
at 144 bits. For each slab it stores the index followed by integer upper
bounds in units \(10^{-18}\) for
\[
 (c,k_b,\lambda,v,w_U,w_V,d_U,d_W,A_b,|w_{0,y}(s,0)|,t_U,t_W,t_D,
       \sup_y(1-b)/(1-y)).
\]
Here \(A_b=4\sup b(0)\sqrt{R_m(0)}\) bounds the axis lapse difference
per unit \(U\), using the limit of the normalized variation formula.
All rows repeat under scalar reversal. For example \(L,M,a,d\)
reverse together, the wave variation coefficients reverse together,
and the slope and curvature coefficients transform in pairs or occur
inside absolute values. Thus the sup bounds also apply after a shift of
\(2\pi\).

Write \(N_t\) for the phase count and \(h=2\pi/N_t\).
For physical extension \(\delta_s\), cover from
\(\lfloor\phi_{\min}/h_{\max}\rfloor\) to the exclusive endpoint
\(N_t+\lceil(\phi_{\max}+\delta_s/c_{\min})/h_{\min}\rceil\).
Here \(c_{\min}\) comes from the independently integrated [axis
windows](axis.md), which use the same clock and phase. Bound \(\pi\)
by the alternating sums for \(16\arctan(1/5)-4\arctan(1/239)\)
with 59 and 60 terms. The checked index ranges are \([1441,3490)\)
and \([1441,3595)\). Price a complete slab by \(h_{\max}\sup c\).
A partial slab costs at most this much. The coverage proof uses the
phase indices and the positive clock lower bound. The total upper
duration is only a consistency check.

From here [the verifier](propagate.py) uses Python integers and rational
numbers. Let \(B\) be the nonnegative matrix of the five inequalities
multiplied by this upper duration for one slab. Round entries upward
on the grid \(2^{-144}\). Start with the norm bounds divided by \(e\).
If \(X\) is the entering upper vector, positivity of the matrix
exponential series bounds every intermediate norm by \(e^B X\)
in these units, by iterating the integral inequalities.
Form \(v_0=X,\ v_j=\lceil Bv_{j-1}/j\rceil_{\rm grid}\).
Verify componentwise for \(p=14\) that
\(2Bv_p\le(p+1)v_p\). The omitted exact terms are then bounded by
\(2^{-i}v_p\) at order \(p+i,\ i>0\), by positivity and induction.
Use \(\sum_{j=0}^p v_j+v_p\) as the outgoing bound. This test works
even when a matrix row sum is large. The gain \(X\) always bounds
all earlier times. Recover actual norms by multiplying by \(e\).

The axis identity \(2n_s=b(0)w_y(0)-w(0)\) gives the error bound
\[
 E_s=\tfrac12(D+W+A_b |w_{0,y}(s,0)|U).
\]
Take the largest such price with the corresponding outgoing norms
over all visited slabs. The velocity error is at most \(W/2\). For
\(e=4\cdot10^{-10}\) the long comparison gives \(W<.001977<r\),
\(D<.2921\), \(E_s<.14885\). The optional second derivative row
is also finite. No first exit is possible by continuity, and §1
excludes a shorter lifespan. The axis windows now give strictly
positive departure slope, positive interior velocity and strictly
negative arrival slope, with opposite signs at the ends of the arrival
interval. Thus the first positive turn exists and is unique.

For a sharper time error use the short comparison. The background
velocity vanishes at \(T\). If \(s_0\) is the background slope
magnitude lower bound on the end windows then
\[
 |s_{\rm turn}-T|\le (W/2)/(s_0-E_s).
\]
The verifier checks that this quotient is smaller than the available
extension before using it. Indeed the two comparison times on either
side of \(T\) then have the required weak signs by integration.
The long and short comparisons concern the same solution by uniqueness.

The second grid uses 2,560 by 1,152 cells at 176 bits. It independently
satisfies the same stopping tests with the same analytic estimates.
No extrapolation or comparison between grids is used as an error bound.
The historical comparisons test the actual thresholds of Theorems 1
and 6 of the [first-return manuscript](../../paper/choptuik_first_return_and_codim1_stability.tex).
The Cauchy estimates and integer bounds in this proof do not require
its proposed optimal radii, historical slab values or matrix estimates.
