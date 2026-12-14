# The large directions at small axis volume

Use the [direction projection](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole)
on regular nonconstant stable half-lines with ordered axes and unit inward
slope. In terms of the three positive jets at the axis let
\[
 \begin{gathered}
 1/3<m<1/2,\quad A=2m^3(1-m),\quad
 K=8m^3(1-m)^2(1-2m),\\
 g=G(0),\quad P=G_x(0)+2g(1-g),\quad
 D_0=G_{xx}(0)+2(1-g)(P-g),\quad 2gPD_0=K,\\
 B=g^2P,\quad U=\log B,\quad t=B/A,\quad V=-\log t,\quad
 X=\sqrt{2m(1-m)/P},\quad c=\log(\widehat g/g)/V .
 \end{gathered}
\]
Here \(\widehat g\) is the affine jet at the same \(B,K\).
For the analytic stable test \(\Phi\) and \(h=-\tfrac12\log P\), put
\[
 \mathcal D_c\Phi=\Phi_U+(c+h_{\rm aff}'(U))\Phi_h.
\]

**Computer-assisted theorem.** For every \(0<K<32/729\) the following hold.

1. All such shots satisfy \(P<11/4\). When \(P\le1/32\), one has
   \(t<1/5\). In particular \(X\ge4\) implies \(V>\log 5\).
2. If \(c\ge1/2\), then \(t>1/16\). If also \(P\le2\), then \(t>1/8\).
3. For \(c\le-1/2\) and either \(t\le1/8\) or \(X\ge4\),
   one has \(\mathcal D_c\Phi\ne0\). In this region a stable shot must
   satisfy \(K<1/100\).

These conclusions concern every stable shot, including any on a separate
component. They leave the smaller direction range to other arguments.
This calculation is outside Lean.

## 1. A scalar cover

The [finite jet bound](TAIL_FACES.md#1-the-finite-domain) and
[volume monotonicity](FLOOR.md#3-three-tests-at-interior-cuts) give
\[
 0<g<1,\quad g/2+3P/16+D_0/48\le1,\quad 0<B<A\le1/8.
\]
In particular \(P<6\) and \(D_0<64\). The [scalar solver](trijet.cpp)
takes \((P,D_0,g)\) as independent inputs, including the boundary
faces for the enclosures. There is no division by any of these jets.
Its three covers use \(D_0\in[0,64]\) and the sixteen intervals
\([n,n+1]/16\) in \(g\).

**Bound for P.** Take \(P\in[11/4,6]\) and use \(1/8\) throughout
as the upper bound on the volume. All boxes are excluded.

**Small P.** In \(P\in[0,8]\) seek shots with \(P\le1/32\) and
\(5B\ge A\). All boxes are excluded. The implication for \(X\)
follows from \(P=2m(1-m)/X^2\le 1/(2X^2)\).

**Direction cover.** Take \(P\in[0,8]\). Seek a counterexample to
the positive direction bounds or a negative direction shot as in part 3.
In either case \(t\le1/4\) by the preceding bound. Where \(P>1/32\),
one has \(X<4\), so use \(t\le1/8\). For the positive test alone,
where \(P>2\) use
\(t\le1/16\). The solver encloses \(A\) by bisection as in §3.

The affine equation is
\[
  F(v)=4(1-v)B(B-v^3)-Kv^3=0 .
\]
It has one zero in \((0,1)\), with \(F>0\) before the zero and \(F<0\)
after it. Indeed \(F\) decreases until \(v^3=B\) and is negative
thereafter. With \(a=\sqrt t\), the positive test
\(\widehat g\ge g/a\) requires
\[
 g<a,\qquad 2(a-g)(Pa^3-g)\ge D_0a,\qquad P^3t^2>A.
\]
The middle inequality follows by evaluating \(F(g/a)\), and
\(Pa^3>g\) gives the last inequality. These are still necessary
when \(a,t\) are replaced by their upper bounds, since
\((1-g/a)(Pa^3-g)\) increases when both factors are positive.
The negative test \(\widehat g\le ga\) similarly requires
\[
      2(1-ga)(A-g^3a)\le D_0g^2a .                         \tag{1}
\]
Again it suffices to use the upper bound for \(a\). If (1) fails
there, its left side is positive and increases at smaller \(a\)
while its right side decreases. A box is excluded by the sign
tests only if both alternatives fail.

**Flow and output.** In all three covers apply the
[regular series and scalar flow](FLOOR.md#2-a-polynomial-flow-from-the-first-cut)
in \((Q,Q_x,G,G_x,G_{xx},QG_{xxx}/G)\) with the order 16 initial
series, cuts \(1/16,1/8,1/4\), and degree 13 interior steps.
Use only the necessary tests \(Q>0,\ 0<G<1,\ 0<G^2P<A,\ (G^2P)_x>0\)
at finite displacement. The volume and its derivative use the
polynomial identities of [FLOOR §3](FLOOR.md#3-three-tests-at-interior-cuts)
with the affine enclosures of [the extended calculation](floor_ext.cpp).
The monotonicity also follows directly from
\(U_{xx}=-U_x^2/4-3h_x^2\) and convergence to the limiting volume.

Each surviving box of the direction cover is enclosed in
\[
  g>5/8,\qquad 1/512<P<5/128,\qquad D_0<12P,\qquad K<1/100 .  \tag{2}
\]
This already proves part 2 since the positive sign requires
\(g<\sqrt t\le1/2\). The remaining calculation uses just (2)
and the conditions of part 3.

## 2. A second chart for the variation

Use the physical axis data
\[
 L=P/g,\qquad J=2D_0/P,\qquad K=g^3 L^2 J,\qquad B=g^3L.
\]
This chart covers the needed ranges all the way down to \(J=0\)
without an angular denominator. From (2) take the 180 boxes
\[
 [n,n+1]/16\ \times\ [2^i,2^{i+1}]\ \times\ [4j,4j+4]
\]
in \((g,L,J)\) with \(10\le n\le15,\ -9\le i\le-5,\ 0\le j\le5\).
Retain (2), \(g<1\), (1), the bounds on \(t,X\), and the
[necessary initial inequality](UNIFORM_FLOW.md#2-transport-of-the-variation)
\(6g+L+J\ge4\).

Write \(H=\widehat g\). The [fixed direction identities](ALL_D.md)
take the form
\[
 \begin{aligned}
 4(1-H)(g^3L-H^3)&=LJ H^3,\qquad
 T=H^3/B=\frac1{1+JL/(4(1-H))},\\
 \chi=\frac{d\log H}{dU}&=\frac{2-T}{3+H(1-T)/(1-H)},\qquad
 s=\chi+c=\chi-\frac{\log(TL)}{3\log t}.
 \end{aligned}
\]
Here \(\chi\) follows by differentiating at fixed \(K\).
For \(\dot U=1,\ \dot c=\dot K=0\), the variation is exactly
\[
 (\dot g,\dot L,\dot J)=(gs,\ L(1-3s),\ J(3s-2)).              \tag{3}
\]
Indeed \(\dot{\log g}=s\) by \(\log g=\log H-cV\), and the two
product identities determine the remaining entries. In particular
\(\dot h=s-1/2=c+h_{\rm aff}'(U)\), as required.

The [axis initializer](trijet_axis.cpp) and [cover](trijet_flow.cpp)
use the degree-two enclosure of [TUBE §4](TUBE.md#4-enclosures-of-the-orbit-and-its-fixed-direction-variation).
The first input can change once along a subdivision path to
\[
  y=g-\alpha(L-L_*)-\beta(J-J_*).
\]
The slopes are selected heuristically from flow sensitivities.
The proof uses their actual binary64 values. At the change take
\(L_*,J_*\) equal to the old centers and retain the old \(g\) center
for \(y\). Double the first radius until it covers at least
\(r_g+|\alpha|r_L+|\beta|r_J\), then split in \(y\).
Both children inherit the same change of variables.
The additional width \(w\) is widened by \(1+2^{-38}\), and the
change is used only when \(w>r_g/4\), so this widening also covers
rounding of the sum with the old radius.

In each child the center of \(g\) is evaluated with intervals and
the exact linear row is \((1,\alpha,\beta)\). The first slope in
(3) is replaced by \(\dot y=\dot g-\alpha\dot L-\beta\dot J\).
The three linear terms use all three resulting slope intervals
in the tangent evaluation and their absolute upper bounds in the
error majorant. For a monomial of indices \(i,j\) the tangent weight
is bounded by \(r_i|\dot x_j|+r_j|\dot x_i|\), including \(i=j\).
This directly implements the product rule without dividing by a
direction component.

Use the [all-angle physical flow](UNIFORM_FLOW.md#2-transport-of-the-variation)
with order 16 in squared proper time to the first cut \(1/8\) or
\(1/4\), and degree 12 in the interior with dyadic steps from
\(1/64\) to \(1/4\). The exclusions are the global necessary
inequalities of that proof. The only transversality test is the
[positive-end cone test](MID_CONE.md), using
\[
  U-U_A=3\log(G/m)+\log(L/L_0),\qquad
  \delta U=3\delta G/G+\delta L/L,\qquad L_0=2(1-m)
\]
at the cut. Both the volume and \(G\) use the constraint, even
where \(J\) is close to zero. Every physical leaf is either excluded
or passes this test. A variation tangent to the stable set would
remain tangent at that finite cut, which the cone excludes.

## 3. Arithmetic and replay

The [driver](trijet.py) checks the digests of the reference C++
sources. It uses the [rounding rules](TAIL_FACES.md#7-replay-and-rounding)
and compiler flags of the earlier flows. For angular inversion
\(K(m)\) decreases on \([1/3,1/2]\) and \(A(m)\) increases there.
The scalar solver starts bisection on \([21/64,1/2]\), always
moving the left end up at trials below \(1/3\). The 25 dyadic
midpoints have denominators at most \(2^{31}\), so the comparison
with the rounded third is unambiguous. The physical solver uses
16 iterations on \([15/32,1/2]\) since \(K(15/32)>1/100\).
For a lower bound move the left end up only when the trial is
known to be below the solution. For an upper bound move the right
end down only when the trial is known to be at or above the
solution. These two searches use interval comparisons against
the entire parameter box. They use the same rule for the affine
equation in §2, with 18 iterations on \([0,1/2]\) and the sign
property in §1. For target shots \(H^3\le B\le1/8\).
No root is replaced by a midpoint approximation.

In the physical calculation the three input radii are checked to
be at most 2, and their tangent weights at most \(10^9\). Quadratic
radii are thus bounded by 5 and their tangent weights by \(5\cdot10^9\).
The frame limits are \(.15\) and \(10^{16}\) before propagation.
These bounds are within the \(10^{20}\) allowance for the additive
underflow guards. The signed convolutions still use the
\(2^{-44}\) majorant charge of [UNIFORM_FLOW §4](UNIFORM_FLOW.md#4-replay-and-conclusion).
The change to three slope components affects only interval sums
and positive weights. Both children of every split must pass, with
an exact center check. Work or depth exhaustion fails the run.

Run from this directory with Python 3 and a C++20 compiler.

~~~sh
python3 -B trijet.py --jobs 6
~~~

Use `--scalar-only` for parts 1, 2 and the restriction (2).
Use `--record FILE` for a fresh log or `--audit FILE` to check the
tiling and tree counts of [the replay log](trijet_tiles.txt).
An audit alone does not
recompute the interval inequalities. The replay produced the following
totals, including flow attempts on subsequently split nodes.

| Cover | Roots | Nodes | Axis attempts | Step checks | Retained | Flow exclusions | Input exclusions | Max depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Upper bound for P | 16 | 33,530 | 29,003 | 363,999 | 0 | 12,365 | 4,408 | 27 |
| Small P | 16 | 45,298 | 38,232 | 716,300 | 0 | 16,127 | 6,530 | 46 |
| Direction cut | 16 | 54,312 | 37,500 | 604,335 | 7,696 | 10,918 | 8,550 | 47 |
| Physical flow | 180 | 1,685,164 | 1,657,960 | 94,060,574 | 380,240 | 435,228 | 27,204 | 30 |

In the direction cut the retained leaves lie in (2). In the last
row every retained leaf has certified transversality.
