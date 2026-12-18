# Finite pressure, jet masks and the two affine neighborhoods

Use the smaller inward slope first, normalized by \(Q_x(0)=1\).
The finite claims use the [incoming hypotheses](effective_shadow.md#1-cases-in-which-the-test-applies)
for a failure of regularity at fixed \(K\) or for the detached-component
case. The bounds below impose necessary conditions on the true finite
profile. They do not assume that a nearby stable trajectory has a regular
axis. Sections 2 and 3 concern \(0<K\le 7/160\).

## 1. A pressure bound throughout the angular range

Use the [physical equations](../../../MIDDLE_FLOW.md#2-what-is-propagated)
in time \(T=\sqrt2 s\), with \(1/3<m<1/2\) and
\[
 a=3m-1,\quad K=8m^3(1-m)^2(1-2m),\quad A=2m^3(1-m),\quad
 V=G^3L,\quad J=K/(VL),\quad E=A/V-1,\quad
 p=(\log V)',\quad R=(\log\sqrt Q)' .
\]
Here \(L=P_{\rm w}/G\) uses the warp metric coefficient, distinct from
the initial jet \(P\). At any point with \(R\le1\),
\[
 \boxed{\quad p\le (57/64+3R/8)E+\eta\le (81/64)E+\eta.\quad}       \tag{1}
\]
For a regular positive stable half-line take \(\eta=0\).
For the finite case up to the incoming cut \(T_c=\sqrt2 s_c\) take
\(\eta=2^{-80}\), or any upper bound on \(p(T_c)\).

Indeed, \(V\le A,\ 0<G<1,\ L,J>0,\ R\ge-1\) hold to the cut
by the [finite state bounds](effective_zero.md#2-finite-state-guards)
or throughout a stable shot by the physical equations and their
boundary conditions. At the finite cut the
[scaled derivative](effective_shadow.md#1-cases-in-which-the-test-applies)
has magnitude at most \(10^{-25}\), and physical \(p\) is that derivative
times \(\sqrt{a/2}\). For a stable shot \(p\to0\).
Since \(R'=(3G-1)/2-R^2\), once \(R\le1\) it stays so.
Convexity of \(6G+L+J\) in \((\log V,\log L)\) gives its tangent
lower bound \(4+2a\log(V/A)\) at \((A,2-2m)\). Thus
\[
 p'=(6G+L+J-4)/2-Rp\ge -a E-Rp,\quad
 R'\le1/2+Rp-R^2,\quad E'=-(1+E)p .
\]
The bound on \(R'\) drops \(-(L+J)/4-Z/2\le0\) in the constraint form.
Take \(d=57/64,\ b=3/8,\ h=d+bR,\ F=p-hE\). Then
\[
 F'\ge(h-R+dE)F+
 E\big[h(h-R)-a+b(R^2-1/2)\big]+dhE^2 .
\]
The bracket is \((3R/8-19/64)^2+72/4096+(1/2-a)\).
Also \(h>0\) and \(h-R\ge17/64\). Thus positive \(F\) grows at least
exponentially until the cut, proving (1). More precisely, the finite
error may be taken as \(2^{-80}e^{-17(T_c-T)/64}\).

The first inequality in (1) also holds for \(R>1\).
On the half-line the error is still zero. For a finite profile take
\(\eta=2^{-80}\max(1,R^{5/8})\). Indeed \(h-R\ge0\) through
\(R=57/40\), and above this threshold \(R'\le 1-R^2\) gives
\[
 \int_T^{T_c}(R-h)_+\,dt
 \le\frac5{16}\log\frac{R(T)^2-1}{(57/40)^2-1}
 \le\frac58\log R(T).
\]
Here \(R(T)>57/40\), and the integral ends at the first downward
crossing if that occurs earlier. This bounds the loss when integrating
the inequality for \(F\) backwards. On a stable shot the same bound is
independent of the upper endpoint as that endpoint tends to infinity.

This supplies the \(81/64\) test used by the
[small-mode](../../../SMALL_MODE.md#3-contradictions-on-a-finite-segment)
and [wedge](../../../MODE_WEDGE.md) calculations, and extends it to
the [scaled](../../../SCALED_MODE.md#2-two-successive-exclusions) and
[quadratic](../../../QUADRATIC_MODE.md#1-localizing-the-initial-slope)
calculations and their [variable-angular replay](interior_curvature.md#1-initial-slope).
The original constant-coefficient argument uses
\((81/64)(17/64)>a\), valid on its stated short interval around
\(m=7/16\). This premise fails near \(m=1/2\). Equation (1) supplies
the same test on the larger interval using the radial equation.
The corresponding direct uses of the constant in the source are
[small_mode.cpp](../../../small_mode.cpp),
[mode_wedge.cpp](../../../mode_wedge.cpp),
[scaled_mode.cpp](../../../scaled_mode.cpp) and
[quadratic_mode.cpp](../../../quadratic_mode.cpp).

## 2. A nonrectangular search domain

Take \(K\le 7/160\), \(\gamma=\sqrt a\). Exact substitution gives
\(k((1+(11/64)^2)/3)>7/160\) for \(k(y)=8y^3(1-y)^2(1-2y)\).
Thus \(\gamma>11/64\). Since \(\log(10^{220}\gamma^{-10})<600\),
\(n\ge 711\cdot10^{18}\) suffices for the incoming hypotheses of
[the comparison theorem](effective_shadow.md) on this interval.
The number bounds the cost of transferring a successful test.
Coverage of all relevant inputs still has to be proved.

Set \(g=G(0)\), \(v=G_x(0)\), \(\lambda=G_{xx}(0)=-S\) and
\[
 P=v+2g(1-g),\qquad D=\lambda+2(1-g)(P-g),\qquad K=2gPD .
\]
The [finite jet bounds](effective_zero.md#5-finite-upper-bounds-for-both-jets-and-the-initial-volume)
and [initial derivative](effective_search.md#1-compact-input-charts)
give
\[
 \begin{gathered}
 0<g<1,\quad 0<P<11/4,\quad 0<D<4,\quad
 g/2+3P/16+D/48\le1,\\
 g^2P\le A\le1/8,\quad 8APD^2<1,\quad
 (6g-4)gP+P^2+2gD\ge0 .
 \end{gathered}
\]
Indeed the middle strict bound is \(g^2P>2K^2 A\) after cancellation.
These are the only tests used at the initial point.

**Result.** Each row \(i,j,l,h\) of the [coarse mask](accelerate_guards.tsv)
retains a closed prism
\[
  i\le64g\le i+1,\qquad j\le32P\le j+1,\qquad l\le32D\le h .
\]
Their union contains all the required profiles. It comprises 7,611
of 720,896 raw cells, about 1.056%. In particular
\[
 P<83/32,\quad D<13/8,\qquad
 g\ge1/2\Rightarrow P<17/32,\ D<14/32,\qquad
 g\ge3/4\Rightarrow P,D<5/32 .
\]
For \(g\le1/2\), the [fine mask](accelerate_guards_fine.tsv)
refines this union using the same row syntax with \(256g,128P,512D\).
It retains 1,468,280 of the 1,804,032 descendants of 7,047 coarse
cells, in 22,992 runs over 22,472 distinct pairs \((i,j)\).
It gives
\[
         g\le 1/2\quad\Rightarrow\quad 512D<827,\quad
         512(P+D)>161.
\]
On the sixteen successive closed subintervals of width \(1/32\)
starting at \(g=0\), the strict lower bounds on \(512(P+D)\) are
\[
 293,283,261,245,229,216,205,207,215,217,212,211,201,188,176,161.
\]
Strictness uses the adjacent excluded cell. For a sum at its minimum
both coordinates are at their lower faces, so one can use the preceding
cell of either positive coordinate. At coarse and fine grid boundaries,
both adjacent closed parent cells must have survived if the profile exists.

**Scalar tests.** Use the [unit-slot polynomial system](../../../JET_SEPARATION.md#a-scalar-polynomial-system-in-physical-time)
in proper distance \(s\), with
\[
 r=Q_x/\sqrt Q=2\sqrt2 R,\quad f=\sqrt Q G_x,\quad
 y=QG_{xx},\quad w=Q^{3/2} G_{xxx}/G .
\]
In addition to \(0<G<1\) use
\[
 \begin{aligned}
 &Gr+f>-2G^{3/2},\quad r>-2,\\
 &0<V=G(2G^2(1-G)+Gy+rGf-f^2)\le A,\\
 &V_s=(4-2G)G^2f+2rG^2y+G^3w+rGf^2-f^3>0 .
 \end{aligned}
\]
The [finite bounds](effective_zero.md#2-finite-state-guards)
give these with the following sharpening of the radial test.
Whenever \(R<0\), the energy constraint and \(p>0\) give
\(6G=4-L-J+4Rp-2Z<4\), so \(R'<1/2-R^2\).
A value \(R\le-1/\sqrt2\) could never return to positive \(R\)
at the cut. No pressure upper bound from §1 is needed for these masks.

The [driver](accelerate_guards.py) reuses the pinned scalar solver
from [finite_vertices.py](../../../finite_vertices.py), case `j`,
including its interval arithmetic, moving frame and remainder bounds.
The seed uses degree 18 at \(x=1/16,1/8\) or \(1/4\) chosen by the
input center. The three-parameter mean value enclosure is recomputed
on the whole cell. Since \(Q\ge x(1-x)\), every seed is reached by
\(s\le\pi/3\). Each trial advances by \(3/16\) at most 64 times,
well before \(s_c\). The upper homogeneous root used in \(A\) is
enclosed by 25 interval bisections on \([21/64,1/2]\), always
keeping points below \(1/3\) on the left of the root.
Failure to enclose a trial implies subdivision or retention.

The coarse pass starts with one full rectangle in \((g,D)\)
for each of the 88 intervals in \(P\). After 13 binary splits any
surviving node has reached exactly one coarse cell. Up to eight
more bisections try to exclude the whole cell. The first inconclusive
leaf marks that entire cell for retention, allowing the as yet
unvisited siblings inside that cell to be omitted. The fine pass starts
at retained coarse cells with \(i<32\), subdividing to its target
widths with no omitted siblings. All splits use exact dyadic endpoints.
At both levels the replay checks each output cell, the complete row
sets, the binary tree counts and their totals.

| Pass | Nodes | Scalar trials | Step attempts | Scalar exclusions | Initial exclusions | Omitted siblings |
|---|---:|---:|---:|---:|---:|---:|
| Coarse | 993,831 | 983,991 | 12,553,660 | 454,130 | 8,659 | 53,119 |
| Fine | 3,142,557 | 3,134,065 | 52,866,602 | 98,030 | 8,492 | 0 |

## 3. Localizing the near-affine exceptions

Suppose \(g\le1/2\), \(|\lambda|\le\epsilon=2\cdot10^{-5} a^2\).
There are two alternatives.

* If \(g\ge1/3\), then
  \[
     |P-2g(1-g)|\le5\epsilon,\qquad
     |D-2g(1-g)(1-2g)|\le8\epsilon,\qquad
     |g-m|\le9\epsilon/(2a).
  \]
* If \(g<1/3\), put \(r=(1-3g)/2\). Then
  \[
    r>a/3,\qquad
    |P-(1+g)^2/4|<\rho r^2,\qquad
    |D-(1-g)^3/2|<2\rho r^2+\epsilon,
  \]
  with \(\rho=1/128\). Under the stronger hypothesis
  \(|\lambda|\le 2\cdot10^{-6}a^2\) one can take
  \(\rho=11/262144\).

The first case localizes the constant affine solution. The second
localizes the affine double end. The hypotheses require no lower
bound on the initial volume or its gap.

**Initial inequalities.** Write \(f(y)=2y^3(1-y)\),
\(-k'(y)=C(y)(3y-1)\), \(C(y)=8y^2(1-y)(3-4y)\).
The initial derivative gives
\((1/g+2/P)v+2\lambda/P\ge0\), hence \(v\ge-\epsilon\).
We have
\[
 g^2 P=f(g)+g^2v\le f(m),\qquad
 K-k(g)=4g(1-g)(3g-4g^2+v)v+2gP\lambda.
\]
On \([1/3,1/2]\), \(4/9\le C\le2\), \(f'\ge10/27\),
and \(2gP\le 3/4\). For \(v<0\) we have \(\lambda>0\) and the
coefficient of \(v\) is at most 1. For \(v\ge0\) it is at least
\(4/9\). Thus \(k(g)-K\le\epsilon\).
If \(g\le m\), integration gives
\((2a/9)(m-g)\le k(g)-K\). If \(g>m\), use
\(f(g)-f(m)\le\epsilon/4\) to obtain
\(K-k(g)\le g-m\le27\epsilon/40\). In either case the displayed
identity gives \(|v|\le5\epsilon\), proving the first alternative.

For \(g<1/3\) the same identity and \(P\le11/4\) give
\(k(g)-K\le30\epsilon\). Were \(r\le a/3\), integrating
\(C\le80/81\) below \(1/3\) and \(C\ge4/9\) above would give
\(k(g)-K\ge4a^2/(9\cdot81\cdot6)>30\epsilon\). Hence \(r>a/3\).
For \(g<.001,v<.01\), the
[small-axis energy estimate](../../../QUADRATIC_MODE.md#1-localizing-the-initial-slope)
uses only \(0<x\le .95\), reached by \(s\le\pi\).
In particular \(|G_{xx}|<500\epsilon\le .0025\), which forces
\(Q<.068,Q_x<-.82\) there, contrary to the finite radial lower bound.

**Finite oscillator replay.** Put \(\xi=v/r^2-1\).
The [normalized scalar equations](../../../SCALED_MODE.md#1-the-reference-minimum)
and the [quadratic-mode cut tests](../../../QUADRATIC_MODE.md#1-localizing-the-initial-slope)
apply as follows.

1. Use the interval oscillator enclosure with \(w=rx\) and
   \(Y=G_{xx}/\lambda\), on \(0\le w\le1\). Non-affineness
   gives \(\lambda\ne0\) by uniqueness of the axis series.
   For the first step \(h\le r/64\), the derivative of
   \(\mathcal Q=rQ\) with respect to \(w\) is at least .8, so
   \(\int_0^h dw/\sqrt{r\mathcal Q}<1\).
   Every later accepted step now checks
   \(h^2/(r\mathcal Q)\le10^8\) on the full step. With at most
   \(2^{25}\) steps, this is before \(s_c\).
2. Positivity, volume and both radial tests hold to the cut by
   [the finite state bounds](effective_zero.md#2-finite-state-guards),
   including the canonical comparison. For the canonical test use
   \(B=3m/(2-m)\), drop the negative pressure multiple and
   bound the exponential geometric mean by the arithmetic mean as in
   [the small-mode proof](../../../SMALL_MODE.md#3-contradictions-on-a-finite-segment).
   The remaining pressure test uses (1) with \(2^{-80}\) slack.
   For \(\xi>0\) the checker verifies
   \(|\lambda|/r^2\le4\xi/3\). Thus \(m\le(1-g)/2\)
   by the [jet comparison](../../../SCALED_MODE.md#eliminating-the-angular-parameter-from-the-flow),
   so increasing \(A\) to \(f((1-g)/2)\) preserves the volume
   and pressure bounds.
3. First use \(r>1/512\), \(|\lambda|/r^2<.00018\),
   \(-1.001<\xi<2^{21}\). The first replay excludes
   \(|\xi|\ge1/128\). The
   [quadratic-mode comparison (2)](../../../QUADRATIC_MODE.md#1-localizing-the-initial-slope)
   now gives \(|(a/r)^2-1|\le 7/128+5(.00019)<.056\).
   Under the stronger hypothesis this gives \(r>1/256\)
   and \(|\lambda|/r^2<.00000215\). The second replay excludes
   \(11/262144\le|\xi|\le1/128\).
   Finally \(P=(1+g)^2/4+\xi r^2\), proving the claimed bounds.

In the fine mask, 9,005 cells meet \(|S|\le 2^{-17}\), an outer
bound for the full hypothesis. The two alternatives leave at most
704 candidate cells under the first hypothesis, 506 under the
stronger one. These counts use rational interval endpoints and the
weaker constant \(2^{-17}\) for \(\epsilon\) in the widths.
In particular the 704-cell conclusion applies uniformly whenever
\(|S|\le2^{-26}\), since \(a>(11/64)^2\).
The exclusions do not remove other parts of a retained cell
where the smallness hypothesis fails.

## 4. Reproduction

From the PC-3461 root run

~~~sh
python3 -B research/detached/general/accelerate_guards.py
python3 -B research/detached/general/accelerate_guards.py --replay --jobs 4
~~~

The first checks hashes, exact margins, mask structure and tube counts.
The second rebuilds and runs all three interval calculations, with the
[binary64 assumptions](../../../JET_SEPARATION.md#replay)
and [oscillator checks](../../../QUADRATIC_MODE.md#6-replay)
of their parent solvers. To inspect a generated solver, use
`--source coarse`, `--source fine` or `--source affine`.
A single replay accepts the corresponding name after `--replay`.
All interval calculations are outside Lean. The surviving masks
are search domains, and neither proves a full numerical order cutoff.
