# Signed connectivity at all sufficiently high orders

Use the normalized negative-Λ problem with ordered axes. The
order \(n\) counts the interior zeros of \(G'''\) on a non-affine
profile. Its sign is that of \(W_L=G'''/G\) at the left axis,
using an inward coordinate. The **completed order space** here
adjoins only the affine resonances of that order. We keep
\(0<K<K_{\max}=32/729\) and leave out the singular limiting
data at \(K=0\).

**Results.** On the limiting stable section there is exactly one
simple shot for each \(K\) and each signed direction \(c\ne0\).
Both signed-direction discriminants \(B^J_\pm\) vanish on the
entire angular interval.

For the actual two-axis problem, there is an \(N\) such that
for **every \(n\ge N\)** the completed order space is an open disk
with a single nondegenerate maximum of \(K\) and no other critical
points. The two non-affine signs each give one connected component
whose closure meets Kerr. Section 4 gives all the angular fibers at
these orders.

The [finite
detection theorem](DETACHED_LEVELS.md#a-finite-set-of-levels)
bounds the number of high-order detached components by sums
of the extra-circle counts at finitely many fixed levels.
Equation (2) below makes every summand zero. Section 3 also
rules out extra angular critical points, which that component
count alone would allow.

In particular there are only finitely many detached components
in total and only finitely many orders at which extra changes of
fiber topology could occur. The [uniform passage bound](EFFECTIVE_BAND.md)
and [interior limit estimate](EFFECTIVE_CORE.md) quantify one part
of the long-profile argument. [The effective upper interval](research/detached/general/effective_band.md)
now covers \(7/160\le K<32/729\) at \(n\ge10^{5\cdot10^{15}}\).
The [all-angle algorithm](research/detached/general/effective_search.md)
has a termination proof, with the full computation outstanding.
It does **not** rule out a detached component at a particular lower
order. [The Lean modules](LEAN_PROJECTION.md) verify the signed
graph argument of §2 and the compact-band argument of §3, given
analytic, compactness and transversality hypotheses. The full
application remains a written and computer-assisted proof.

## 1. Exhaustion of the limiting section

Consider a regular nonconstant stable half-line tending to \(E_+\),
with initial inward slope normalized to one. Use
\[
\begin{gathered}
 K=8m^3(1-m)^2(1-2m),\qquad 1/3<m<1/2,\qquad A=2m^3(1-m),\\
 g=G(0),\qquad P=P_i,\qquad D=K/(2gP),\qquad B=g^2P,\qquad U=\log B,\\
 t=B/A,\quad V=-\log t,\quad t_D=(1-2m)^2(1-m)/(2m^3),\quad S=t/t_D,\\
 h=-\tfrac12\log P,\quad h_{\rm aff}(U)=\log\widehat g-U/2,\quad
 c=\frac{\log(\widehat g/g)}{V}.
\end{gathered}
\]
Here \(D\) is the third jet, distinct from the double end denoted
by \(D\) in the endpoint papers. Likewise \(A\) here is the
homogeneous volume. The quantity \(\widehat g\) is the unique
affine jet with the same \(K,B\). The [section identities](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole)
give \(V>0\), \(\operatorname{sgn}c=\operatorname{sgn} W_L\)
and \(c\ne0\). For the oriented analytic stable test \(\Phi\),
stationarity means
\[
     \Phi=0,\qquad
     \mathcal D:=\left.\partial_U\Phi\right|_{K,c}
       =\Phi_U+(h'_{\rm aff}+c)\Phi_h=0.                       \tag{1}
\]
Indeed \(h=h_{\rm aff}-cV\). We impose no restriction to shots
obtained by continuation from Kerr or to accessible zeros.

Suppose (1) holds. The [volume cut](VOLUME_CUT.md),
[two-sign separation](DOUBLE_WEDGE.md#2-separating-the-two-signs)
and [vertex exclusion](VERTEX_FLOW.md) imply
\[
\begin{gathered}
 m>639/1280,\qquad S>2,\qquad t<2^{-13},\qquad
 PD^2=4A^2/S<1/32,\\
 g+P>2^{-24},\qquad g+D>2^{-24}.
\end{gathered}
\]
Here \(A<1/8\). In particular the two small sums have positive
lower bounds even as \(K\) tends to zero. The same results and
[the third-vertex calculation](G_VERTEX.md) leave only these cases.

| Sign | Further necessary conditions |
|---|---|
| \(c>0\) | \(K<3/8192,\quad c<1/4,\quad 2/9<P<11/4,\quad D<1/16\) |
| \(c<0\) | \(K<1/8192,\quad c>-171/512,\quad P<3/64,\quad t<2^{-20}\) |

The new calculations use the direction at fixed \(K,c\), with
unit derivative of \(U\). If \(\sigma=d\log\widehat g/dU+c\),
the three logarithmic velocities of \(g,P,D\) are
\((\sigma,1-2\sigma,\sigma-1)\). Their sum is zero since
\(K=2gPD\). The useful normalization depends on which jet stays
large. The regularized pressure \(W=Lp\) used for transport is
distinct from \(W_L\) labeling the sign.

* **Positive.** Here \(B<2^{-16}\), so \(g<1/64\). The
  [positive calculation](PLUS_FLOW.md) first excludes \(P\le13/8\)
  by a scalar test using \(D<1/128\) in this subcase.
  For \(P>13/8\) it gives \(g<1/300,\ 1<1/(2\sigma-1)<35\).
  Normalize the variation to \(\Delta P=-P\). The coordinate
  \(D+27g/64\) lies between \(2^{-26}\) and \(1/8\). The two
  grids in that proof exclude (1) on this whole region.
* **Negative with \(g\ge1/8\).** The only case left by
  [the previous localization](G_VERTEX.md) has \(g>1023/1024\),
  \(r=P+D<2^{-40},\ P<2^{-1536}\) and
  \(-171/512<c<-1/3\). The [dominant-\(g\) proof](G_END.md)
  handles \(P\le r^2\) by two directions propagated into a common
  cone. For \(P>r^2\) a long-interval estimate controls the
  variation before applying the exit test. No positive lower
  bound on \(r\) is needed.
* **Negative with \(g<1/8\).** Here \(B<2^{-23}\). For
  \(g\le1/16\) the [scalar bounds](D_END_LOCAL.md) give
  \(1<D<13/8,\ P<1/32\). For \(1/16\le g<1/8\) the earlier
  localization requires \(8<(P+D)/g<16\), giving
  \(P<2^{-15}\) and \(3/8<D<2\). Throughout this case
  \(0<\sigma<2/3\). Normalize to \(\Delta D=-D\), so
  \(\Delta g=wg,\ \Delta P=(1-w)P,\ 0<w=\sigma/(1-\sigma)<2\).
  The [three grids](G_PANEL.md) exclude (1) whenever
  \(\max(g,P)\ge1/1024\). In the remaining square use
  [grid 0 of the dominant-\(D\) proof](D_END.md#2-a-finite-cover).
  Indeed \(2^{-27}<(P+g)/8\le P+g/8\le9\cdot2^{-13}<2^{-9}\).
  Its second grid provides a separate check in the overlap up
  to \(g=1/128\).

The covers are closed at their subdivision faces. In particular
the scalar and variation tests include \(P=13/8\) on the positive
side, the middle and upper grids meet at \(g=1/16\), and grid 0
reaches both edges of the small square. The first dominant-\(g\)
test includes \(P=r^2\). Thus (1) is impossible everywhere.

## 2. From transversality to uniqueness

At fixed \(K\), \((U,c)\) are analytic coordinates off the ends,
since \(\partial_h c=-1/V\). Section 1 and the implicit function
theorem make the zero set a local analytic graph over \(c\).
The [compactification of the stable shots](ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines)
allows only the homogeneous and double ends as missing limits.
The [endpoint expansions](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole)
give \(|c|\to\infty\) at the former and \(|c|\to0\) at the latter.
There are no other affine points. Thus projection to either open
signed half-line is proper. Each fiber is finite and the cardinality
is locally constant, including at any hypothetical empty fiber.

Near the homogeneous end the reciprocal \(1/|c|\) has nonzero
one-sided derivative on each signed arc. Compactness away from
that end therefore gives exactly one shot of each sign at large
\(|c|\). The count is one everywhere. This proves that there is a
single analytic graph on each side, joining the two ends. With
the orientation of (1), \(\mathcal D\) tends to
\(-\Phi_U\) at the homogeneous end, with \(\Phi_U>0\) there.
It stays strictly negative along each graph.

All local preparations in \(U\) have degree one. The
[discriminant bound](D_TURNS.md#3-an-uncut-discriminant-and-its-parity)
now gives, at every \(K\),
\[
             0\le 2m_\pm(K)\le B^J_\pm(K)=0.                  \tag{2}
\]
This result concerns the **signed direction**. The original
volume projection still has [two turns per period near the double end](D_TURNS.md#1-the-original-discriminant-near-d)
for periods starting sufficiently far out at a fixed regular phase.

## 3. Uniformity in angular constant

A pointwise assertion about the order at each fixed \(K\) does
not exclude critical points with \(K\) varying with \(n\).
We give the uniform argument. Define
\[
 \ell=n+3,\qquad b_n=\frac{10}{3\ell(\ell+1)-8},\qquad
 m_n=(1-b_n)/3,\qquad K_n=8m_n^3(1-m_n)^2(1-2m_n).
\]
This \(m_n\) is the homogeneous resonance parameter, on the
opposite side of \(1/3\) from \(m\) in §1. Write \(M_n\) for the
supremum of \(K\) on the non-affine locus.

Choose \(0<a<b<K_{\max}\) once and for all.

* Take \(a\) in the [uniform small-\(K\) strip](TAIL_FACES.md).
  For all sufficiently large \(n\) the entire completed fiber over
  \(0<K\le a\) is a regular circle with two resonances and no
  critical point of \(K\).
* Take \(b\) in the [near-extremal strip](NEAR_EXTREMAL.md).
  Since \(K_n\to K_{\max}\), for all sufficiently large \(n\)
  one has \(K_n>b\). Above and including \(b\) the space is a
  disk with exactly one critical point, the nondegenerate maximum
  at \(M_n\). The order thresholds in the two strips can be
  increased simultaneously.

**The middle band.** We claim there are no critical points over
\([a,b]\) for all sufficiently large \(n\). Otherwise take a
sequence of such points with orders tending to infinity. Apply
the [uniform matching theorem](TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme)
on this compact band, with a fixed sufficiently large cut \(H\).
The interior rectangles and their attaching regions have \(K\)
as a regular coordinate. After reflecting as necessary, the
critical points lie in the positive extreme of the log slope
ratio. Here the two left-axis coordinates are
\(q=(\log g,\log P)\). The exact matching equation is
\[
 F_n(K,q)=\Phi(K,q)+e^{-(n+1)d(K)}c_n(K,q)=0,\qquad
 d(K)=\frac{2\pi\sqrt{3m-1}}{\sqrt{25-35m}}>0 .
\]
The functions \(c_n\) converge in \(C^1\) to a positive function
on the compact matching neighborhoods. They are distinct from
the direction \(c\). A nonzero \(q\)-derivative of \(F_n\)
would give a local graph with \(K\) free. Thus at these points
\[
 \Phi\longrightarrow0,\qquad
 |\nabla_q\Phi|=|\Phi|\,|\nabla_q\log c_n|\le C|\Phi|.
\]
The first limit uses the positive minimum of \(d\) on \([a,b]\).

The [compactness of the extreme limits on a band](TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme)
gives a subsequence converging to regular stable data tending
to \(E_+\). In particular the affine double end tending to
\(E_-\) is excluded. At the homogeneous shot \(\Phi_U\ne0\)
by the [constant-shot calculation](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole).
Every other limit has \(\mathcal D\ne0\) by §1. The linear
coordinate change from \(q\) to \((U,h)\) is invertible, and
a change of local stable test by a nonzero analytic factor
preserves gradient nonvanishing at zeros. Both cases contradict
\(\nabla_q\Phi=0\) at the limit. This argument needs only limits
of actual profiles, with no assumption about auxiliary zeros
elsewhere in a matching box.

**The marked product.** Enlarge the common threshold once more so
the [strictly concave chart](HIGH_ORDERS.md#deleting-resonances-and-taking-reflection)
holds above \(u_n=K_n\exp(-c_0\ell^{-6})>b\). On \(0<K\le u_n\)
the projection is now a smooth submersion, proper on every closed
positive subinterval by [fixed-order compactness](COMPACTNESS.md).
Its two affine marks are smooth disjoint sections there, crossed
transversely by the signed arcs by [resonance transversality](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant).
Lift unit speed in \(K\) by a vector field tangent to the marks,
using local lifts and a partition of unity. Averaging with its
reflection preserves both conditions. Compactness between any
two positive levels gives the required flow time in either
direction. Thus the entire lower part is a marked product
\(S^1\times(0,u_n]\), including all components. In particular no
component can enter from the missing face \(K=0\).

Above this cylinder the concave chart gives a closed disk, cut
by its affine line \(z=0\) into two connected sign pieces. Indeed
the superlevel set is convex and the two open half-planes meet it
in nonempty convex regions. Its boundary is the circle at \(u_n\).
Attaching the cylinder makes the completed surface an open disk.
Each signed part of the cylinder attaches to its corresponding
disk piece along one open arc. The resulting two components each
have the entire affine resonance arc in their closure. This proves
signed connectivity simultaneously for all orders above one
existential threshold.

## 4. Angular transitions and the finite remainder

For \(n\ge N\) as above the only critical value on the **completed**
surface is \(M_n\). Deleting affine profiles introduces a separate
transition at \(K_n\) when \(n\) is odd. The resulting list follows
from the product in §3 and the [cap calculation](HIGH_ORDERS.md#deleting-resonances-and-taking-reflection).

| Angular level | Completed fiber | Non-affine fiber with ordered axes |
|---|---|---|
| \(0<K<K_n\) | Circle with two affine marks | One open interval of each sign |
| \(K=K_n=M_n\), even \(n\) | Homogeneous point | Empty |
| \(K=K_n<M_n\), odd \(n\) | Circle with one affine mark | One negative open interval |
| \(K_n<K<M_n\), odd \(n\) | Circle | One negative circle |
| \(K=M_n>K_n\), odd \(n\) | One point | One negative even-in-\(x\) profile |
| \(M_n<K<K_{\max}\) | Empty | Empty |

Below \(K_n\) reflection exchanges the arcs at even orders and
preserves each with one fixed point at odd orders. At odd orders
the surviving arc at \(K_n\) has one fixed point, the unmarked
circle above it has two, and the maximum is fixed. A circle
disjoint from Kerr at one fixed level can therefore belong to
a component reaching Kerr as \(K\) varies.

By the [even bound](FINITE_EVEN.md), the proofs at [1](ONE_GLOBAL.md), [3](THREE_GLOBAL.md),
[5](FIVE_GLOBAL.md), [7](SEVEN_PEAK.md),
[9](NINE_PEAK.md) and [11](ELEVEN_PEAK.md), the [finite extension](ODD_EXTEND.md)
and the [large-order proof](GLOBAL_PEAKS.md), we have \(M_n=K_n\)
at every even order and a convergent formula for the unique
maximum at every odd order. We may take \(N\ge197\).
The [explicit angular intervals](FINITE_PROGRESS.md) only give
the table near and above resonance at every order.
They do not give an all-angle cutoff. For fixed \(K<K_{\max}\), the
first row eventually applies because \(K_n\to K_{\max}\).
At any fixed finite \(n\), \(M_n<K_{\max}\), so one cannot
assert a circle uniformly up to \(K_{\max}\) without the other
rows.

By [fixed-order finiteness](ADS_PASSAGE.md), each of the finitely
many orders below \(N\) has finitely many signed components
and finitely many changes of fiber type throughout the open
angular interval. Hence there are only finitely many detached
components in total, and only finitely many extra changes of
fiber type beyond the resonance and maximum list. In the
[nodal-domain formulas](NODAL_DOMAINS.md) both the absolute
and small-cut relative second homology ranks counting detachment
are finite. The growth coefficient in §5 there is zero, and the
individual ranks \(B_j\) vanish eventually. This does not compute
the remaining ranks or exclude exceptional components.

### Uniform separation at all orders

Work on \([0,1]\), with \(W=G'''/G\), inward slopes \(k_L,k_R\),
and \(\kappa=\min(k_L,k_R)\). Let \(G_0,K_0\) be the
[affine comparison with the same slopes](ANGULAR_GAP.md).
In this subsection \(K_0\) denotes the comparison value.

**There is an absolute \(\epsilon>0\)** such that every profile
on a detached component must satisfy all four bounds
\[
 \boxed{\quad \kappa\ge\epsilon,\qquad
 \min(|W(0)|,|W(1)|)\ge\epsilon,\qquad
 \inf_{l\ {\rm affine}}\|G-l\|_{L^1}\ge\epsilon,\qquad
 1-K/K_0\ge\epsilon .\quad}
\]
The constant is independent of the order and the level, even
if a component approaches \(K=0\).

Indeed take the minimum \(b>0\) of the finitely many
[fixed-order separation bounds](INTERIOR_SEPARATION.md)
for \(0\le n<N\). On a detached component these bound both
endpoint magnitudes and \(\|G-G_0\|_1\) below by \(b\). The
[angular inequality](INTERIOR_ENDS.md) gives
\(1-K/K_0\ge1-(1+2b^2)^{-3}\).
The affine comparison is the linear projection
\[
 (\Pi f)(x)=\int_0^1 f(y)\,dy
        +3(2x-1)\int_0^1(2y-1)f(y)\,dy,\qquad G_0=\Pi G.
\]
It fixes every affine function and has \(L^1\) operator norm at
most \(5/2\). Thus \(b\le\|(I-\Pi)(G-l)\|_1\le(7/2)\|G-l\|_1\)
for every affine \(l\).

Finally the [unequal-slope attachment test](NODAL_DOMAINS.md#4-why-a-single-lower-cut-works)
bounds \(|\log(k_R/k_L)|\) on detached components at each of
the remaining orders. If the smaller slope tended to zero,
pass to a fixed order and a limiting \(K\). At positive \(K\)
this contradicts [compactness with regular axes](COMPACTNESS.md).
At \(K=0\) both slopes would tend to zero, contrary to the
[fixed-order lower bound for the larger slope](ADS_COMPONENTS.md).
Taking a common lower bound proves the claim. These estimates
give no numerical search cutoff.

### Counting components with Kerr included

Let \(\mathscr X\) be the normalized space of regular profiles
with ordered axes, including the full affine family. Write
\(\mathscr X_K\) for the slice at angular level \(K\).

* **Varying \(K\).** The number of connected components of
  \(\mathscr X\) is finite and equals
  \(1+\dim H_2(\mathcal V_{\ge k},\mathcal V_k;\mathbb Q)\)
  for every sufficiently small \(k>0\), with the singular-cap
  set of [the nodal-domain theorem](NODAL_DOMAINS.md).
  Indeed the affine family is connected by its \((K,t)\)
  parametrization in [the graph construction](BRANCH_TOPOLOGY.md#building-the-graph).
  Adjoining every non-affine component whose closure reaches
  it preserves connectedness. Each detached component is
  closed in the regular space, and open there by local
  constancy of order and sign, openness of the non-affine
  locus and finiteness at fixed order. These are exactly the
  remaining components.
* **Fixed \(K\).** There is a bounded nonnegative integer
  function \(C(K)\), constant on each piece of a **finite**
  partition into points and intervals, with
  \[
  \#\pi_0(\mathscr X_K)
    =1+C(K)+
      \mathbf 1_{\bigcup_{n\ {\rm odd}}(K_n,M_n]}(K).
  \]
  In particular the total number of components is uniformly
  bounded even as the order of the first feasible profile
  tends to infinity. The individual intervals in the indicator
  are disjoint by the [even-order bound](FINITE_EVEN.md).
  The last term counts an isolated component of the slice,
  a circle below its maximum and a point at its maximum.

For the fixed-level formula let \(r_n(K)\) count connected
components of the completed order-\(n\) fiber. The contribution
off the affine interval is exactly
\(r_n(K)-\mathbf 1_{K\le K_n}\). Indeed the two marks below
\(K_n\) lie in the same component by the
[path theorem](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant),
at equality there is one mark, and above there are none.
The [locally finite graph](BRANCH_TOPOLOGY.md#all-orders-together-at-fixed-k)
permits adding these contributions over orders. For \(n\ge N\)
the table gives exactly the indicated odd-order terms. For
\(n<N\) use the [full upper intervals](FINITE_PROGRESS.md#2-angular-transitions-and-detachment)
at every order, including [order zero](ZERO_SCHUR.md),
[order one](ONE_WIDE.md) and [order two](TWO_MOMENT.md). When \(K\ge L_n\) the contribution
is exactly the odd-order term for that index, or zero at even
orders. Thus the remaining integer is precisely
\[
                C(K)=\sum_{\substack{n<N\\K<L_n}}\big(r_n(K)-1\big).
\]
Each summand is nonnegative by continuation. The function has a
finite partition by [fixed-order finiteness](ADS_PASSAGE.md).
It vanishes sufficiently
near \(K_{\max}\), since all \(n<N\) have \(M_n<K_{\max}\).
The formula does not assert that \(C\) vanishes elsewhere.
Components of slices and components with varying \(K\) count
different objects.

## 5. Verification

The [combined driver](verify_full_projection.py) uses Python 3
with assertions, SymPy, and for integrations Clang C++20 under
the [binary64 assumptions](VOLUME_CUT.md#4-verification-and-consequences).
Run from this directory.

~~~sh
python3 -B verify_full_projection.py
python3 -B verify_full_projection.py --sample
python3 -B verify_full_projection.py --replay --jobs 7
~~~

The first command checks symbolic identities, the resonance limit,
inequalities, the generated C++ digests, saved grid coverage and record digests.
It runs the
[earlier combined audit](verify_double_wedge.py) and the
[dominant-\(g\) checks](g_end_check.py). The second command also
repeats both new scalar calculations and selected new flow tiles.
The third repeats both scalar calculations and **all** the new
flow tiles, comparing the generated records byte for byte.
The [replay transcript](full_projection_replay.txt) records the
third command.

| New interval calculation | Tiles | Trial steps |
|---|---:|---:|
| [Positive directions](plus_flow_tiles.txt) | 504 | 8,892,276 |
| [Negative panels](g_panel_tiles.txt) | 1,414 | 9,121,372 |
| [Dominant \(D\)](d_end_tiles.txt) | 149 | 10,768,586 |
| [Dominant \(g\)](g_end_tiles.txt) | 18 | 5,402,398 |
| Total | 2,085 | 34,184,632 |

These counts include overlaps and rejected attempts before
subdivision. The separate [positive scalar](plus_scalar_replay.txt)
and [negative scalar](d_end_local_replay.txt) records account for
1,542,735 and 7,236,048 additional trials. The eight older records
in the combined audit are checked without reintegrating them.
Their replay commands are in the [earlier proof](DOUBLE_WEDGE.md#4-replay)
and its references. Reproduction checks the implementation under
the stated arithmetic assumptions. The analytic deductions,
coverage argument, and topology in §§1–4 require the written proofs.

Separately, the [small-level checks](TAIL_FACES.md#7-replay-and-rounding)
reproduced the six face sectors with 418 angular intervals,
150,273 accepted axis boxes, 94 positive-end tests and 109
double-end tests. The [earlier scalar calculation](verify_g_local.py)
also reproduced its [record](g_local_replay.txt). The following
commands check supporting identities and estimates. The numerical
scan read by the first script plays no role in the proof.

~~~sh
python3 -B d_turns.py
python3 -B verify_ads_sphere.py
python3 -B verify_fixed_k_tail.py
python3 -B verify_tail_zero.py
python3 -B verify_near_extremal.py
python3 -B verify_high_orders.py
python3 -B verify_ads_passage.py
~~~
