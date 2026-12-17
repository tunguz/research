# Direct curvature estimates on a continuous block with \(S<0\)

Use the [regular stable shots](halfline_order.md), with
\(K=2gPD,\ S=-G_{xx}(0)=2(1-g)(P-g)-D\).
Measure the second fundamental form in \(y=(2\log g,P,D)\).
The sign of \(S\) refers to the axis data. It imposes no sign
on the second fundamental form.

**Computer-assisted theorem.** On the entire closed rectangle
\[
 B=[1/8,7/32]\times[1/4,19/64]\qquad\text{in }(g,P)
\]
there is exactly one stable graph within the [outer polynomial intervals](scale_witness.md#1-reusable-outer-walls)
at \(0<K\le K_e\). It is regular, with \(S<0,\ \mu>.9\) and
\[
                     |\mathrm{II}(\xi,\xi)|\le118.700
             \qquad\text{for every unit tangent }\xi .
\]
In particular the estimate applies to every regular stable shot
in [the witness band](bend_normal.md) above \(B\).
Some parts of the graph itself may fall outside that narrower band.
The parameter pair \((K,S)\) is one-to-one on the graph. Every pair in
\[
        [.0261,.0348]\times[-.168,-.163]
\]
occurs on it. The uniqueness here is on the specified graph.

Together with [the positive block](scale_shear.md) the direct
curvature calculation covers an area \(15/2048\) in the base
coordinates, about 9.6% of the surrounding rectangle
\((.0312,.3335)\times(.248,.5)\). This is a coordinate area, with
no adjustment for the constraints on potential witnesses. The
[global angle calculation](scale_upper.md) treats the full witness
problem without extending this absolute curvature estimate everywhere.

## 1. A polynomial transverse coordinate

Use the [finite transport construction](finite_transport.md) with a
polynomial height \(H\) through degree four,
\[
 g=g_0(1+x/2),\quad P=P_0+y_1,\quad D=H(x,y_1)+t .
\]
The [driver](scale_blocks.py) starts with a grid of widths
\(2^{-11},2^{-9}\) in \(g,P\), aligned to the polynomial tiles.
Each unsuccessful cell is quartered, with a finite depth limit.
For each cell let \(r_y\) be half its pressure width and
\(r_x=4r_y\). The centered \(x\)-interval of radius \(r_x\)
covers the cell because \(g_0r_x\) is at least the warp width.
A few numerical Newton steps on the finite-time volume velocity
propose \(H\). None of the conclusions rely on their accuracy.

The core is \(|t|\le l\) for \(l\in\{2^{-22},2^{-24},2^{-26}\}\).
Subtract the local quadratic predictor \(f_{ij}\) coefficient by
coefficient. The sum of the absolute nonconstant differences times
their monomial radii, plus the absolute constant difference and \(l\),
is checked to be below \(1/2048\). Thus the core is inside the
polynomial interval for its cell. The entire larger interval
\(|D-f_{ij}|\le1/512\) has \(S<0,\ D>0,\ 0<K<.043,\ g^2P<4/81\)
by direct interval tests. The signed residual is defined there.

## 2. Bounds on the flow and its derivatives

The [generated solver](scale_flow.py) retains all 33 nonconstant
monomials \(x^i y_1^j t^k\) with \(i+j+2k\le5\). The axis expansion
has degree 30 at axis coordinate \(1/4\), and the time integrator
takes steps of length \(1/8\) with degree 12. The cut is chosen
cellwise between 21 and 35 units after axis initialization.
Use the original [complex enclosure argument](finite_transport.md)
on radii \(2r_x,2r_y,4l\), with the following changes.

* For a product, accumulate each retained ordered coefficient pair
  exactly once. Let \(p_i,q_i\) be absolute sums including radii at
  weight \(i\) in the two factors. Add
  \(\sum_{i=1}^5p_i\sum_{j=6-i}^5 q_j\) to the error.
  If \(w_p\) bounds frame and scalar errors and \(v_p\) bounds the
  full displacement from the center, use \(w_pv_q+v_pw_q\) for
  nonlinear terms involving errors. The center times frame terms
  remain in the frame and center times scalar errors are charged
  separately. All input radii and their monomials are dyadic.
* For inverse and square root use the degree-five Taylor expansion
  at a positive center \(c\). With exponent \(a=-1,1/2\), compute
  coefficient \(i\) from its predecessor by multiplying by
  \((a+1-i)/(ic)\). For displacement \(v<c\) bound the remainder
  by the absolute sixth coefficient evaluated at \(c-v\) times
  \(v^6\). This bounds the whole complex segment by the integral
  Taylor formula.
* The [coefficient audit](scale_flow_check.py) checks the 144
  retained and 945 discarded ordered nonconstant pairs and the
  power recurrences. There are at most ten retained nonconstant
  products per output coefficient in a single product. The
  accumulator allowance \(2^{-41}\) on the absolute majorant
  exceeds \(200/(2^{53}-200)\). Each path through one convolution
  and accumulation has fewer than 200 roundings, including the
  axis sums with at most 34 terms. All other absolute majorants,
  frame checks and compiler assumptions follow the original proof.

For a component with error radius \(b\) and direction \(w\), the
additional first and second derivative errors are \(\alpha b\)
and \(2\alpha^2b\) by Cauchy's estimate, with
\(\alpha=\max_i |w_i|/(R_i-|u_i|)\) at \(u=(x,y_1,t)\) and the
three enlarged radii \(R_i\). The driver differentiates the retained
polynomials directly. It applies [the tail bounds](finite_tail.md)
at a cut satisfying \(U>-.30,\ .9<R<1.1\) and oscillator norm
below .1. The second derivative of the physical angular input
\(K=2gPD\) includes all terms from \(H\). As before, the reference
homogeneous root \(m\) stays fixed under differentiation.

## 3. The implicit graph

Use \(p=\mathcal P(V)\), the tail majorants \(\mathsf G,\mathsf H\),
and the lower bound \(B_0=\inf p_t-\sup\mathsf G(V_t)>0\)
from [the implicit derivative argument](finite_transport.md#3-a-bound-for-every-tangent-and-the-normal).
Each stable zero in the core is simple and upward in \(D\).
For projected velocity \(a=((1+x/2)\xi_0,\xi_P)\), bound
\(t'\) there as in that proof and put \(w=(a,t')\). Taking
\(x,y_1\) affine in the curve parameter gives acceleration
\((-\xi_0^2/2,0,H_{aa}+t'')\). Thus the bound to check is
\[
 \tfrac12+\sup |H_{aa}|+
 \frac{\sup|p_{ww}|+\sup\mathsf G(V_{ww})+
                  \sup\mathsf H(V_w)}{B_0}<120 .
\]
Here \(ww\) is a straight-line derivative in the three chart
variables. The extra term outside the fraction accounts for
the acceleration of the physical \(D\) coordinate.

For existence the two faces \(t=\pm l\) have strict opposite
[finite event signs](halfline_order.md#3-finite-witnesses-without-computing-the-limiting-graph).
The negative face reaches negative volume velocity or \(R_f<-.75\),
which gives \(r=2\sqrt2 R_f<-2\). The positive face reaches volume
above \(2m^3(1-m)\), bounded using decreasing angular bisection from
\(343/1024\) to \(1/2\). These checks and simplicity prove existence
and uniqueness within each core.

For every connected common edge check at one point that the heights
differ by less than the sum of the two core radii. The two roots
coincide by upward crossing on the union and then agree everywhere
on the edge by local uniqueness. The driver pairs elementary dyadic
segments with opposite side labels, including subdivided edges.
On the outer rows of cells the finite event tests cover both sides
\(l\le|t|\le2^{-10}\), with endpoint ratios at most four before
further bisection. This suffices since \(P-g\ge1/32\),
\(g^2P<7/128\) and [the transverse narrowing](scale_witness.md#3-narrower-transverse-range-in-the-witness-test)
puts every stable point of the outer intervals inside
\(|D-f_{ij}|<1/2048\). Double ends are excluded here by \(S<0\).
The [block exclusion lemma](scale_witness.md#2-gluing-cells-and-excluding-any-other-sheet)
rules out additional stable components inside.

Finally enclose \(n_0=(1+x/2)(H_x+t_x)\), \(n_1=H_{y_1}+t_{y_1}\).
With \(w_g=2(1-g)\), the checks are
\[
 \begin{split}
 w_g-n_1&>.9\sqrt{(1+w_g^2)(1+n_0^2+n_1^2)},\\
 D+2n_0&>0,\qquad D+Pn_1>0,\qquad g(P+1-2g)+n_0>0 .
 \end{split}
\]
Thus \(\mu>.9,\ K_g,K_P,S_P>0,\ S_g<0\). For fixed \(S\), increasing
\(g\) forces \(P\) to increase, so \(K\) strictly increases as well.
The corner tests give \(S(1/8,1/4)<-.168\),
\(S(7/32,19/64)>-.163\). Each intermediate prescribed \(S\)
is attained once at each warp across the block. Finally
\(K(1/8,19/64)<.0261\) and \(K(7/32,1/4)>.0348\), proving
the claimed simultaneous range.

## 4. Replay

Run with Python, python-flint, SymPy and the project C++20 flags.
The first command supplies the outer wall and narrowing inputs.

~~~sh
python3 -B research/detached/general/scale_witness.py --jobs 4
python3 -B research/detached/general/scale_flow_check.py
python3 -B research/detached/general/scale_blocks.py --jobs 4
~~~

| Warp interval | Cells | Upper bound | Exterior steps |
|---|---:|---:|---:|
| \([1/8,5/32]\) | 1,563 | 115.230 | 1,088,307 |
| \([5/32,3/16]\) | 1,593 | 113.988 | 1,199,857 |
| \([3/16,7/32]\) | 3,327 | 118.700 | 2,330,781 |

All 6,483 cells and 12,788 adjacent pairs passed. The proof uses
interval computation and written analytic arguments outside Lean.
