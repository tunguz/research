# Strict orientation and uniqueness on every positive limiting half-line

**Computer-assisted theorem.** In unit inward coordinates put
\[
 g=G(0),\quad P=G_x(0)+2g(1-g),\quad D=K/(2gP),\quad
 S=-G_{xx}(0)=2(1-g)(P-g)-D .
\]
For every regular stable half-line with \(0<K<32/729\),
\[
 \boxed{X\Phi>0,\qquad X=\partial_P+2(1-g)\partial_D.}
\]
Here \(\Phi\) is the [oriented late-cut residual](halfline_order.md#1-a-global-signed-residual-and-its-terminal-sign).
The initial warp \(g\) and curvature \(S\) are fixed during the variation.
The term "stable" refers to the spatial ODE approaching \(E_+\).

The proof covers a continuum of initial data by interval enclosures of
four first variations. In the full jet band (1) of
[the curvature test](bend_normal.md) it proves the stronger angle bound
\(\mu>1/4\). Consequently the entire row
\(1/16<\mu<.245,\ \mathrm{II}(T,T)>120\) is empty.
The angle bound need not extend outside the band.
The proof does not require a global absolute bound on curvature.
Separate [negative](scale_blocks.md) and [positive](scale_shear.md)
blocks give such bounds for every unit tangent on those blocks.

## 1. From orientation to a count

Fix \(0<g<1\) and set \(b=g+S/[2(1-g)]\).
Counting over **all** \(0<K<32/729\), a regular stable shot exists
exactly in the following cases, and whenever it exists it is unique.

| Prescribed data | Condition |
|---|---|
| \(S\ne0,\ b>0\) | \(g<\alpha(b/g)\) |
| \(S\ne0,\ b=0\) | Always |
| \(S\ne0,\ b<0\) | \(g<\beta(-2(1-g)b/g)\) |
| \(S=0\) | \(1/3<g<1/2\), only the constant |

The functions \(\alpha,\beta\) are the two zero-angular face thresholds
in [the signed count](slope_degree.md). Equality at a threshold
does not give a positive-level solution. For \(S\ne0\) the global
signed residual \(F\) is analytic on a single open interval of slopes.
At any zero, \(\Phi\) is locally a positive multiple of \(F\). Since
\(D=2(1-g)(P-b)\), the derivative along that interval is \(X\).
Each zero therefore crosses strictly upwards. Two such zeros would
require another zero between them that fails this condition.
Equivalently, every zero contributes exactly one to the signed count.
The separate constant rule follows from regular-axis uniqueness
when \(S=0\) and boundedness of the affine solution.

In particular the projection to prescribed \((g,S)\) identifies the
regular stable data with the [open region of solvable pairs](slope_degree.md#4-the-region-of-prescribed-data).
On each nonconstant sign the inverse is real analytic, by the implicit
function theorem and uniqueness. Each signed surface is homeomorphic
to an open rectangle. One may also use the local late-cut charts at
the constant solutions, where \(X\Phi>0\) still holds. This count
concerns a single infinite end with the angular constant free.

For finite profiles the [uniform transfer theorem](curvature_extremes.md#4-a-single-limiting-inequality-for-uniform-high-order-positivity)
now gives one \(N\) such that every selected match of every order
\(n\ge N\) satisfies \(-W_R\mathcal D>0\), with both choices allowed
at ties. The [one-derivative criterion](equal_switch.md#1-a-single-derivative-sufficient-for-connectivity)
then gives signed connectivity at those orders. The earlier
[projection proof](../../../FULL_PROJECTION.md) already established
eventual connectivity. The new information is strict orientation on
the limiting surface, its exact multiplicities in the prescribed
coordinates, and the eventual sign of this particular finite derivative.
The [finite-order comparison](effective_band.md) now supplies
numerical bounds on an upper strip and in this jet band.
The [all-angle computation](effective_search.md) has not finished.
Orders starting at four still need a separate argument.

## 2. Cover of the full interior

Suppose \(X\Phi\le0\) somewhere. Constants have strict sign by
[the near-constant comparison](halfline_comparison.md). Every
nonconstant candidate satisfies [the necessary inequalities (5)](slope_contact.md#7-inside-the-polynomial-band)
and [the independent volume restriction](slope_contact.md#1-compactness-and-a-uniform-finite-bound)
\(g^2P<7/128\). In particular it lies in the following enlarged band,
which is also the band required for the curvature witness:
\[
\begin{gathered}
 .0312<g<.3335,\qquad .248<P<.5,\qquad .134<D<.5,\\
 P-g>.029,\quad .365<g+D<.532,\quad g+P+D>.746,\\
 1/140<K<K_e,\qquad g^2P<7/128,\qquad -.205<S<.268,\\
 -5/8192<s=D-f_{ij}(g,P)<1/1024.
\end{gathered}
\]
Here \(K_e\) comes from [the upper strip](contact_upper.md).
Use every applicable closed [polynomial tile](core_graph.md#1-locating-the-candidate-set)
\(32g\in[i,i+1],\ 16P\in[j,j+1]\). The last inequality holds
on each of them. There is no use of a hypothesis about the normal
or a sign of \(S\) in the interval integrations.

In Euclidean coordinates \(y=(2\log g,P,D)\) write
\(w=2(1-g),\ X=(0,1,w),\ n=\nabla F/|\nabla F|\) and \(\mu=n\cdot X/|X|\).
For each pair of independent signs test positive orientation in
\[
 X\ \pm\ (37/64)(1,0,0)\ \pm\ (17/64)(0,-w,1).
\]
All four variations increase \(K\). As shown in
[the angle inequality](finite_angle.md#1-the-finite-test), taking
the worst signs proves
\(\mu>\sqrt{1-\mu^2}/\sqrt{15}\), hence \(\mu>1/4\).
In particular \(XF>0\), contradicting the assumed \(X\Phi\le0\).

The following disjoint lists of root keys cover every tile with
\(0\le i\le10,\ 3\le j\le7\). The boxes themselves are closed
and meet along their edges. Each uses the full closed interval for
\(s\) above, with center \(3/16384\) and radius \(13/16384\).

| Warp indices | Warp range before clipping | Roots | Verification |
|---|---|---:|---|
| 0–1 | \([0,1/16]\) | 40 | [Low warp](finite_angle.md), low indices only |
| 2–8 | \([1/16,9/32]\) | 380 | [Middle warp](scale_angle.md) |
| 9–10 | \([9/32,11/32]\) | 1,280 | [Upper warp](scale_upper.py) |

The low solver's optional angular cutoff for larger warp is inactive
on both of its indices. The middle and upper solvers do not contain
that cutoff. Every terminal box either violates a necessary condition
for a stable shot in the band or has positive orientation in all four
directions, possibly at different cuts. A failed integration, an
unresolved cone or an exhausted node budget cannot certify a box.

## 3. Earlier decisions at high warp

Two changes make the last corner tractable. Use the variables of
[the varying angular cone](halfline_interval.md#1-an-incoming-cone-with-increasing-angular-constant).
At a regular cut \(M=-U_{\rm code}/z\ge0\), where \(U_{\rm code}\)
is the unscaled log-volume displacement and \(z=3m-1\).

1. [The global radial bound](../../../MID_RADIAL.md#4-a-global-bound-in-canonical-coordinates)
   implies \(R>-\exp(-\alpha M)\) with \(\alpha\ge2/15\).
   Since \(\exp(\alpha M)\ge1+2M/15\), reject a box if the interval
   upper bound on \(R(1+2M/15)\) is below \(-1\). This works even
   before the cut is close enough to enter a cone.
2. For \(d=\sqrt z\le.15\), the [varying-width test](scale_reduce.md)
   permits \(M\le4.25,\ p\le5.5,\ |E|\le2.5,\ R\le1.2\).
   This extends the fixed-level cone to the actual \(\delta K>0\)
   variations. The underlying state obeys its own constraint.
   The varied solution need not remain in the same level.
   At a successful cut the solver uses the upper endpoint of \(M\)
   in all three decreasing widths and the lower endpoint of the
   positive normal component. The other rows retain their own guards.

The rest of the calculation follows [the middle solver](scale_angle.md#1-continuous-coverage-by-first-variations),
including the Taylor tail tests and derivative weights.
Start with solver X, allow tests at negative physical velocity as
in Z, and use the extra row above. At the first frame change the
trial columns are permuted to \(3,0,2,5,1,4\) with zero-based indices.
Use .16 for the frame selection threshold. The verified inverse
is still applied to the original transported columns. Subdivide the
transverse variable when
\(r_s>\min(.15h,\max(.03h,.055|s_{\rm center}|))\), where
\(h=\max(r_g,.72r_P)\), and otherwise split the base coordinate
selecting \(h\). These choices only affect enclosure quality.
Arithmetic assumptions are those of [the interval flow](../../../MIDDLE_FLOW.md).
The result is a written and computer-assisted proof outside Lean.

## 4. Reproduction

Use Python 3.9+ with assertions and the project C++20 compiler settings.
From the project directory run

~~~sh
python3 -B research/detached/general/scale_upper.py --all --algebra
python3 -B research/detached/general/scale_upper.py --all --jobs 4
~~~

The first command checks hashes, algebra and the exact partition.
Only the second runs every interval integration in this cover.
Omit `--all` for the two high warp indices. Use `--source` to
inspect the generated upper solver. The replay checks each completed
tree identity and every key independently of the stored work totals.
It uses the earlier analytic localization, validated cone theorems
and signed count as inputs.

Each upper tile uses 16 equal warp subdivisions and eight equal
pressure subdivisions. For mode \(q=1,\ldots,128\) the zero-based
subindices are \((q-1)\bmod16,\ \lfloor(q-1)/16\rfloor\).
The [upper root table](scale_upper.tsv) records the completed trees.

| Index | Nodes | Four positive tests | Excluded | Trial steps | Max depth |
|---|---:|---:|---:|---:|---:|
| 9 | 465,404 | 75,199 | 157,823 | 24,593,758 | 17 |
| 10 | 476,142 | 97,457 | 140,934 | 34,654,228 | 23 |

The combined replay on 16 December 2026 finished with **zero
unresolved boxes**. Its middle and upper counts matched the two
stored tables on every root. The counts below measure computational work.

| Range | Roots | Nodes | Four positive tests | Excluded | Trial steps | Max depth |
|---|---:|---:|---:|---:|---:|---:|
| Low | 40 | 516,992 | 114,291 | 144,225 | 23,463,956 | 24 |
| Middle | 380 | 4,062,356 | 569,291 | 1,462,077 | 196,998,447 | 26 |
| Upper | 1,280 | 941,546 | 172,656 | 298,757 | 59,247,986 | 23 |
| **Total** | **1,700** | **5,520,894** | **856,238** | **1,905,059** | **279,710,389** | **26** |

The total leaf check is
\(2(856238+1905059)-1700=5520894\).
The [separate upper-end test](scale_top.md) checks the original
direction in the difficult angular corner by another comparison.
The full four-direction calculation is independent of that extra test.
