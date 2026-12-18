# A centred single-variation test at both ends of the order-zero range

Use the [ordered shooting conventions](README.md). Write
\(g,p,D\) for the unit-slope jets, \(K=2gpD\), \(q=D/(p+D)\),
\(w=p+D\), and \(F=I-1\) for the [divided phase](../../UNIFORM_SHOT.md).
The phase is lifted in the angle convention of that construction.
Put \(a=3/14,\ b=4/11\), the ordered \((g,q)\) of the homogeneous
order-zero resonance. Define
\[
 C=1-\tfrac{11}2(1-g)q(1-q),\qquad H=\frac{3(11q-4)}{4+3q},
 \qquad \mathcal R=C\,U/(1-g)+H V,\qquad
 E=g\partial_g+p\partial_p+D\partial_D .
\]
The tangent to implement in the independent **jet** variables is
\[
 \boxed{(\dot g,\dot p,\dot D)=(Cg,-(C+H)p/2,(H-C)D/2).}          \tag{1}
\]
It is regular as \(g\) rises to 1. It annihilates \(K\). In the
\((g,q,w)\) variables its components are
\(Cg,\ q(1-q)H,\ -w(C+(1-2q)H)/2\).

**Result.** There exist \(\delta,\eta>0\) such that the following
statements hold on the completed order-zero set.

* For \(0<K<\delta\), at any presentation with \(g\ge g_{\rm opposite}\),
  \[
      \mathcal RF>0,\qquad
      \frac{\mathcal RF}{EF}\longrightarrow1\quad(K\downarrow0),
      \qquad
      \mathcal RF\ge\eta\,\|(gF_g,pF_p,DF_D)\|_2>0 .           \tag{2}
  \]
  Here the partial derivatives use independent jets and the limit
  is uniform over the stated presentations. In particular, the rule
  includes ties, arbitrarily unequal small jets and degenerating
  slope ratios.
* For \(K_0-\delta<K<K_0=3267/117649\), at **both** presentations,
  \[
        \mathcal RF\ \ge\ \eta\big((g-a)^2+(q-b)^2\big)>0 .     \tag{3}
  \]

This supplies one rational scalar target, including its orientation,
with rigorous control in both limiting regimes. The
[previous small-level result](../../SMALL_K_COUNTS.md) already gives
one completed circle for sufficiently small \(K\). The additional
information in (2) is a specified positive phase derivative, with
uniform control relative to the jet derivatives. The collar widths
here are **existential**. The [order-zero theorem](../../ORDER_ZERO_CONNECTIVITY.md) excludes
stationary solutions in the intermediate region using other directions. It uses the earlier
computer-assisted theorems cited below and is outside Lean.

## 1. Why this tangent and this end?

On the open A face, \(D=0,\ g,p>0\), (1) scales both active jets
with rate one. On the open B face, \(p=0,\ g,D>0\), it does the
same. These are exactly the directions in the
[finite-axis transversality theorem](../../SIMPLE_RAYS.md).
The rate of the single active coordinate approaches one at all
three vertices. In particular it stays one in the limit \(g\to1\)
with any limiting value of \(q\). The coefficient \(11/2\) makes
the simultaneous zero of \(C,H\) the prescribed centre.

The adverse boundary is C, with \(g=0,\ p,D>0\). For a sequence
as in (2), [compactness at zero](../../ADS_COMPONENTS.md) and the
[vertex alternatives](../../RAY_BOUNDARY.md#3-all-three-vertices)
give the following exhaustive list after taking a subsequence.

1. If the slopes stay comparable and \(L>0\) in the limit interior,
   one end is C. The [interlacing theorem](../../SIMPLE_ENDS.md)
   excludes C–C at order zero. An affine limit cannot have warp zero
   at both ends either. The larger-\(g\) end is A or B.
2. If the slopes stay comparable and \(L=0\) inside, the exceptional
   profile has warp orders one and two. The chosen vertex is pure
   \(p\) or pure \(D\). Both work.
3. For degenerating slopes the degenerate end has transfer type zero
   by the [node count](../../ADS_ARCS.md), and hence \(g\to1\)
   with \(p,D\to0\). The simple exterior end is C, so the selected
   end is the pure-\(g\) vertex.

Selecting by the sign of the initial mode instead can select C.
For example \(W(0)>0\) forces \(p>g,\ q<2/3\), but allows \(g\)
to approach zero with both other jets positive.

## 2. Connecting local matching derivatives to the actual phase

Smoothness of a zero set alone would not justify differentiating a
particular defining function. Here the end section \(r=-32\) has
coordinates \((G,A,u,v)\) in [the phase construction, §3](../../UNIFORM_SHOT.md#3-the-shooting-function).
The right regular germs form the graph
\[
       v=h_R(G,-32A,32^2u)\,u/32 .
\]
Its defining function has partial derivative one in \(v\).
The difference from this graph is the determinant of the mode pair
and the right regular line, up to a nonzero factor. On a non-affine
match its differential is thus a nonzero multiple of \(dF\) after
pullback to the left jets. Indeed the nonvanishing pair has angle
\(\theta\) and the determinant contains \(\sin(\pi I)\) with a
nonzero amplitude. A tangent annihilates \(dF\) exactly when the
propagated variation is tangent to the right germs. Transverse
changes of interior section preserve this statement by uniqueness
of the linearized ordinary differential equation. At either finite
simple end these regular jet constructions still work after
relaxing strict positivity tests on the limiting jet. The phase
uses the divided pair even when \(G''_L=0\).

### The open A and B faces

At every non-affine limit here \(EF\ne0\) by the radial
transversality on the regular section in
[SIMPLE_RAYS, §§1–6](../../SIMPLE_RAYS.md). The same fact at the
affine endpoint of A, with its sign, will be proved in §3. At each
such point the unscaled derivatives extend continuously, and
\(\mathcal R=E\) there as actual vectors. Thus
\(\mathcal RF/EF\to1\), and the logarithmic derivative norm divided
by \(|EF|\) stays bounded locally.

### The exceptional vertices

Write the active jet as \(\theta\) and the small ones as \(i,j\).
The [exceptional linearized matching proof](../../ADS_COMPONENTS.md#5-local-attachment-at-both-exceptional-profiles)
bounds the kernel in fixed-interval coordinates by dimension two.
This gives \(dF\ne0\) for unit-slope jets too. Otherwise all three
initial variations would extend through the opposite end to first
order by the section description. Rescaling each infinitesimally
matched variation to the same fixed interval preserves linear
independence, since the three unit-slope jets are recovered there.
This contradicts the kernel bound. These limiting profiles are
non-affine, so no amplitude division is at issue.

On the regular surface the quadratic part of \(K\) is
\(2\theta_*\,di\,dj\), a nondegenerate saddle by that proof.
Consequently \(di,dj\) are independent on the tangent plane and
\(F_\theta\ne0\). At the vertex, \(E\) and \(\mathcal R\) both
reduce to \(\theta_*\partial_\theta\). The same continuity argument
applies, irrespective of which inactive jet is smaller.

### The pure-\(g\) vertex

Here the return time need not stay bounded. Use the positive
[passage coordinates](../../RAY_BOUNDARY.md#3-all-three-vertices)
\[
 \epsilon=(c_p p+c_D D)\sqrt{g/g_*},\qquad
 \rho=\frac{c_p p-c_D D}{c_p p+c_D D},\qquad g_*=1
\]
with the fixed positive conversion constants. By the
[uniform pass estimate](../../ADS_PASSAGE.md#4-the-passage-estimate)
and [transverse exterior match](../../SLOPE_ARCS.md), the surface
is \(Z=g-\Theta(\epsilon,\rho)=0\), with
\[
 \Theta-1,\quad \epsilon\Theta_\epsilon,\quad\Theta_\rho
      =O(\epsilon^\nu),\qquad \nu=(\sqrt5-1)/2 .                \tag{4}
\]
The estimates include \(|\rho|=1\). In detail, the incoming
coordinate \(z_{\rm in}\) is \(O(\epsilon^\nu)\) under the two
weighted differentiations by the mixed boundary estimate, after
substituting the matched outgoing coordinate with bounded weighted
derivatives. Its inverse to \(g\) is analytic at
\(z_{\rm in}=\epsilon=0\) with value one, independent of \(\rho\).
This gives the \(\rho\) estimate as well as the radial one.

For each positive \(\epsilon\) in the chart, \(dF\) and \(dZ\) are
nonzero proportional covectors on matches. Indeed the outgoing
equation has nonzero derivative in the free outgoing coordinate
by [the implicit equation in SLOPE_ARCS, §2](../../SLOPE_ARCS.md#2-the-complete-set-in-the-region-of-large-ratio).
The corresponding variation at fixed \(\epsilon,\rho\) is a left-jet
variation transverse to the right section hypersurface, hence has
nonzero \(dF\) by the section argument. We need no uniform bound on
the proportionality factor.

A logarithmic tangent with jet rates \(r_g,r_p,r_D\) has
\[
 \delta\log\epsilon=\tfrac12 r_g+\tfrac{1+\rho}2r_p+
                       \tfrac{1-\rho}2r_D,\qquad
 \delta\rho=\tfrac12(1-\rho^2)(r_p-r_D).
\]
Thus \((gZ_g,pZ_p,DZ_D)=(g,0,0)+O(\epsilon^\nu)\). Since
\(C=1+O(\epsilon^\nu)\) and \(H\) stays bounded, both \(EZ\)
and \(\mathcal R Z\) tend to one. This proves the ratio and norm
claims at the passage without dividing by \(1-\rho^2\).

## 3. Orienting the phase throughout the collar

The one affine limit on A lies on \(D=0,\ p=g\) with
\(0<g<1/2\). In the fixed interval \([-1,1]\) write
\[
 G=g(1-x)/2,\qquad Q=\beta B,\qquad
 \beta=1-3g/2,\quad t=-g/(2-3g),\quad B=(1-x^2)(1-tx).
\]
Here \(E\) acts along the line as \(g\,d/dg\).
The divided mode satisfies the [affine Sturm problem](../../BIFURCATION.md)
\(\mathcal H_t f=\lambda f\), \(\lambda=10/(3\beta)\).
At the match \(\lambda=E_0(t)\). As \(g\) increases, \(\lambda\)
increases with positive derivative, while \(E_0(t)\) is nonincreasing
by monotonicity in \(|t|\).

For clarity, compare left and right regular modes at the outgoing
section. Put \(L=f'_L/f_L,\ R=f'_R/f_R\) in the same increasing
coordinate there. At a match take the same positive solution \(f\)
for both. At fixed \(t\), differentiation in the spectral parameter
gives
\[
 \partial_\lambda(L-R)=
 -\frac{\int_{-1}^1 B^3 f^2\,dx}{B(x_s)^4 f(x_s)^2}<0
\]
by integration of the differentiated Wronskian, where \(x_s\) is
the section. The endpoint terms vanish by regularity. Changing the
section contributes zero to the difference at a match. This
nonzero derivative also gives local analytic dependence of the
eigenvalue by the regular-germ construction. On the affine family
the divided pair satisfies
\[
 \cot\theta=u/v=\frac{\sqrt Q}{10}\frac{f'}{f}+\frac{3r}{10}.
\]
It follows that the left-minus-right lifted angle has **positive**
derivative with respect to increasing \(\lambda-E_0(t)\). Hence
\(EF>0\) at the affine limit on A. Varying the tilt and section
causes no extra term since the mismatch vanishes identically along
the eigenvalue curve.

To propagate this sign, use shooting directions
\((g,p,D)/(g+p+D)\). The union of A, B and the three vertices is
a connected closed arc in the direction triangle. On a relative
neighborhood of this arc, every positive direction has exactly one
order-zero profile with analytic local inverse by the
[boundary uniqueness theorem](../../RAY_BOUNDARY.md). On a possibly
smaller neighborhood, \(EF\ne0\) and \(\mathcal RF/EF>1/2\).
Indeed any failure approaching the arc has one of the limits
of §2, with the affine point now covered too. The proofs there apply
to **any** sequence of directions approaching this arc, since the
excluded C end has two nonvanishing jets. They also give a uniform
bound on \(\|(gF_g,pF_p,DF_D)\|_2/|EF|\) by the same sequential
argument. The neighborhood can be taken to be the union of two thin
positive strips, one alongside A and one alongside B, overlapping
near the pure-\(g\) vertex. The positive graph is connected there.
The affine sign persists at nearby positive profiles by the divided
continuation at that limit. Thus \(EF>0\) throughout the graph.
The exhaustive larger-\(g\) alternatives in §1 now give (2).

## 4. The upper end

On the additional sheet take \(u=G'(0)\) in the fixed interval and
\(\epsilon=W(-1)\), as in
[the order-zero expansion (11)](../../BRANCH_TOPOLOGY.md#the-local-maximum-at-order-zero).
In this paragraph \(u,\epsilon\) are local sheet parameters.
To first order, \(G=a+ux+\epsilon x^3/28\). At the left end,
with \(p_*=2a(1-a)\),
\[
 \delta g=-u-\epsilon/28,\qquad
 \delta p=2(1-3a)(u+3\epsilon/28)+2(1-2a)\delta g,\qquad
 \delta q=-b(1-b)(\delta g/a+2\delta p/p_*).
\]
The slope factor \(2(1-3a)\) converts the fixed-interval derivative
to the unit-slope jet. The last identity uses \(\delta K=0\).
The resulting matrix \(J:(u,\epsilon)\mapsto(\delta g,\delta q)\)
has determinant \(280/3993\).

Write \(z=(g-a,q-b)^\top\), and let \(k(g,q)\) be the local graph
of the angular constant. Its Taylor expansion is
\[
 k=K_0-\frac{3}{48941984} z^\top B_0 z+O(|z|^3),\qquad
 B_0=J^{-\top}
 \begin{pmatrix}11160240&196560\\196560&8221\end{pmatrix}J^{-1}.
\]
Use the phase as a function of \((g,q,K)\). At the centre
\(F_K>0\), by the same Sturm derivative as in §3 along the homogeneous
affine family, where \(t=0,\ \beta=1-3g\) and
\(K=8g^3(1-g)^2(1-2g)\) has positive derivative at \(g=a\).
Indeed \(F_g=F_q=0\) there by the graph equation and \(dk=0\).

The projection of (1) to \((g,q)\) has linearization
\[
 M=\begin{pmatrix}3/11&-99/392\\0&3/2\end{pmatrix}.
\]
The symmetric matrix \(B=M^\top B_0+B_0M\) has
\(B_{11}=946687056/275\) and
\(\det B=6015043395680319/400\). It is positive definite.
Since \(\mathcal RK=0\), differentiating the graph identity gives
\[
 \mathcal RF=-F_K\,dk(Cg,q(1-q)H)
       =\frac{3F_K}{48941984}z^\top Bz+O(|z|^3).
\]
The [global maximum theorem](../../ORDER_ZERO.md) confines every
profile sufficiently near \(K_0\) to this chart. This proves (3).

## 5. The original centre test at the peak and the vertices

One can keep the [original tangent](README.md)
\(T=(g-a)U+(q-b)V\) at **all three vertices** and near the peak.
For the latter, (3) follows as in §4 with
\(M=\operatorname{diag}(a(1-a),b(1-b))\). The new \(B\) has
\(B_{11}=53130396/25\) and determinant \(6466679611502618079/3841600\).

Here are exact limiting formulas for the numerical diagnostic at the vertices. In a local graph over \(g,q\),
put \(u=g(1-g)\partial_g\log K,\ v=q(1-q)\partial_q\log K\).
In this notation
\[
 \frac{2TF}{wF_w}=-(g-a)u-(q-b)v .
\]
At the pure-\(p\) and pure-\(D\) vertices the implicit function
theorem in §2 expresses \(w\) analytically in \(g,q\) with
positive limiting value. Indeed varying \(w\) there varies the
active jet with derivative one. Also \(F_w>0\) by the orientation
already proved. Differentiating \(K=2gq(1-q)w^2\) gives
\((u,v)\to(1,1)\) and \((u,v)\to(1,-1)\), respectively. Hence
the two limits of \(2TF/(wF_w)\) are \(a+b\) and \(a+1-b\).

At the pure-\(g\) vertex use the sharper
[constant-cap asymptotic](../../AXIS_PARITY.md#6-an-entire-fixed-warp-diagram-near-g1).
Choose the signs of the passage coordinates so that
\[
 \epsilon=\sqrt{2g}\,w,\qquad\rho=2q-1,\qquad
 1-g=\epsilon^\nu(\lambda_0+o(1)),\qquad\lambda_0>0
\]
including one \(\partial_\rho,\epsilon\partial_\epsilon\) derivative
of the error uniformly on the closed sides. In particular
\(wZ_w=\nu(1-g)(1+o(1))\) for the defining function of §2,
so \(F_w>0\) here too. Since \(K=\epsilon^2 q(1-q)\),
implicit differentiation gives
\[
 u=-2/\nu+o(1),\qquad v=1-2q+o(1),\qquad
 \frac{2TF}{wF_w}=\frac{2(1-a)}{\nu}-(q-b)(1-2q)+o(1).
\]
The error is uniform in \(q\). The varying leading value is at
least \(2(1-a)/\nu-(1-2b)^2/8>2.53\). Thus \(TF>0\) for
the original test at all sufficiently near matches of each vertex.

On the open A or B edge write \(r=p/g\) or \(D/g\), respectively,
and let \(\alpha=d\log g/d\log r\) on the limiting analytic graph.
The active logarithmic conormal normalized by \(EF\) equals
\((1+\alpha,-\alpha)\). With \(t=(g-a)(1-g)\), this gives
\[
 \lim \frac{TF}{EF}=t+\frac{\alpha}{2}(3t-c),\qquad
 c=b\ \text{on A},\qquad c=1-b\ \text{on B}.
\]
For example, \(-1\le\alpha\le0\) would suffice at \(g>a\),
since \(0<t\le(1-a)^2/4<\min(b,1-b)\). At \(g\le a\),
\(\alpha\le-3/7\) suffices, since then \(3t-c<0\) and
\(t+\alpha(3t-c)/2\ge(5t+3c)/14\ge(3b-5a)/14>0\).
No such inequalities on the whole
open edges are assumed here. Formula (1) avoids this derivative
test on those edges entirely.

## 6. A stronger sign test and a numerical check

The [full order-zero proof](../../ORDER_ZERO_CONNECTIVITY.md) now
establishes the one-end criterion. The following question concerns
the sign of this particular tangent throughout the intermediate region.

With \((A,B)\) as in the [detachment criterion](README.md),
the desired inequality at an intermediate match is
\[
                 \frac{C}{1-g} A+H B <0 .
\]
At least one end of each profile suffices. In code one can evaluate
(1) directly and avoid any division by \(1-g\). The projected flow
has an elementary structure. The \(q\) component depends only on
\(q\), and in backward time tends monotonically to \(b\). Meanwhile
\(r=1/g\) in backward time satisfies
\[
 r'=(1-h)r+h,\qquad h=\tfrac{11}2 q(1-q)\to14/11.
\]
It stays above one and converges to \(14/3\) by scalar linear
comparison. Every interior orbit therefore tends backward to
the prescribed centre. The sign in the test corresponds to crossing
the phase level in the increasing direction going forward.

Run the following commands at the problem root. The first uses only
Python's exact rational arithmetic to check the matrices of §§4–5.
The second also compiles [rays.cpp](rays.cpp) and tests one selected
crossing per ray on the standard grid.

~~~sh
python3 -B research/detached/zero_boundary.py
python3 -B research/detached/zero_boundary.py --sample --jobs 4
~~~

The [driver](zero_boundary.py) evaluated the numerical margin
\(2\mathcal RF/[wF_w((g-a)^2+(q-b)^2)]\) at 7,656 order-zero
matches. Every sampled margin was positive. The smallest was about
\(2.78404\) at \(g=1/1024,\ q=0.225\). This ratio is unchanged
by a regular change of the shooting residual at a match. The
samples use the earlier floating-point cuts and tangents. They give
no interval lower bound and could miss additional crossings.
In particular the two local proofs plus these samples do **not**
establish a full order-zero diagram.
