# Negative directions from a regularized physical flow

Use unit inward slope and the notation of [the three-jet proof](TRIJET.md).
A regular nonconstant stable half-line has
\[
\begin{gathered}
 1/3<m<1/2,\qquad z=3m-1,\quad K=8m^3(1-m)^2(1-2m),\\
 g=G(0),\qquad P_i=P(0),\qquad D=K/(2gP_i),\\
 B_A=2m^3(1-m),\quad U=\log(g^2P_i),\quad
 t=e^U/B_A,\quad V=-\log t,\quad X=\sqrt{2m(1-m)/P_i},\\
 c=\log(\widehat g/g)/V,
\end{gathered}
\]
where \(\widehat g\) is the affine jet with the same \(K,U\).
The [projected test](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole)
uses the analytic stable test \(\Phi\) and \(h=-\tfrac12\log P_i\).

**Computer-assisted theorem.** One has
\[
 \boxed{\ \Phi_U+(c+h_{\rm aff}'(U))\Phi_h\ne0\ }
\]
on both of the following closed ranges, intersected with the open
angular interval above.

* **Band.** \(5z\le V\le6z,\ m\ge15/32,\ X\ge2,\ |c|\le1/2\).
* **Exterior.** \(V\ge6z,\ t\le1/8,\ -1/2\le c\le-23/64\).
  Sections 1–5 cover the range through \(-3/8\). Section 6
  extends the upper endpoint to \(-23/64\). Section 7 reaches
  \(-11/32\) under the additional bound \((P_i+D)/g\ge2^{-30}\).

No accessibility assumption enters either proof. This theorem
does not address the whole range \(-23/64<c<0\) at larger \(V\).
The calculation is outside Lean.

## 1. Physical variables without division by a small axis jet

In the [proper-time equations](MIDDLE_FLOW.md#2-what-is-propagated)
let \(T=\sqrt2 s\) and denote \(T\)-derivatives by primes. Write
\[
 R=(\log\sqrt Q)',\quad L=P/G,\quad J=K/(G^3L^2),\quad
 p=(\log(G^3 L))',\quad H=(\log L)',\quad
 Z=(p^2+pH+H^2)/3 .
\]
The old variable \(J\) can be very large at the axis when \(P_i\)
is small. Instead use the six variables
\[
 (R,G,a,L,W,N),\qquad a=(p-H)/3,\quad W=Lp,\quad N=La .
\]
They satisfy the quadratic system
\[
\begin{aligned}
 R'&=(3G-1)/2-R^2, & G'&=Ga,\\
 a'&=G-1+L/2-Ra, & L'&=W-3N,\\
 W'&=RW-3aN, & N'&=L(G-1+L/2)-RN+a(W-3N).             \tag{1}
\end{aligned}
\]
Indeed \(a=(\log G)'\), and substituting
\(6G=4-L-J+4Rp-2Z\) into
\(3a'=Rp-Z-1+L-J/2+RH\) gives the stated \(a'\).
The identity \(pH-Z=-3a^2\) gives \(W'\), and the equation for
\(N\) follows by the product rule. It suffices that every target
shot and its variation obey (1).

Take the independent axis coordinates \((g,\ell,E)\), where
\[
 \ell=L(0)=P_i/g,\qquad \eta=J(0)\ell=2D/g,\qquad
 E=\ell+\eta/2=(P_i+D)/g.
\]
Then \(K=g^3\ell\eta,\ t=g^3\ell/B_A\).
In particular the finite inputs determine the third jet by the
linear relation \(\eta=2(E-\ell)\). This allows the same chart
to cover rays on which \(\ell\) is arbitrarily small relative
to \(D\).

## 2. Bounds and covering boxes

The [affine sign calculation](COMPACT_FLOW.md#2-cover-and-cuts)
uses \(F(v)=4(1-v)g^2 P_i(g^2P_i-v^3)-Kv^3\), positive below
\(\widehat g\) and negative above it for \(0<v<1\).
For \(b>1/3\) set
\[
 D_b(t)=2(1-gt^b)(B_A-g^3 t^{3b-1})-Dg^2t^{3b-1}.
\]
This has the sign of \(F(gt^b)\) by substitution. Consequently
\(c\le-b\) needs \(D_b(t)\le0\), and \(c\ge-b\) needs
\(D_b(t)\ge0\). If \(D_b(v)>0\) for an upper bound \(t\le v<1\),
both factors in the positive product are positive at \(v\) and
increase as \(v\) decreases. Hence \(D_b(t)>0\) as well.

**Band.** Since \(z\in[13/32,1/2)\),
\[
 .049<e^{-3}\le t\le e^{-65/32}<.132.
\]
The exponential comparisons follow, for example, from the degree 14
Taylor sum for the positive exponential with the remaining terms
bounded by the first omitted term times \(1/(1-3/16)\).
Now \(g=mX\sqrt t>3/16\), \(P_i\le1/8\) by \(X\ge2\),
and \(P_i\ge g^2P_i=tB_A>.049(15/32)^3>1/256\).
Also \(K\le K(15/32)<1/64\). Therefore
\[
 \eta=K/(t B_A)=4(1-m)(1-2m)/t<3,\qquad
 1/256<\ell\le2/3,\qquad 1/256<E<4.
\]
The [projection estimate](COMPACT_FLOW.md) gives
\(\log X+cV\le V/6\), so \(X\ge2,\ V\le3\) imply \(c<0\).
Use the initial direction interval \([-1/2,0]\).
The code retains the \(X\) and volume bounds and
\(D_{1/2}(t)\ge0\). The inversion bracket starts at \(15/32\)
by the explicit hypothesis on \(m\).

**Exterior through \(-3/8\).** First the scalar computation of [TRIJET §1](TRIJET.md#1-a-scalar-cover)
applies directly in the slots \((P_i,D,g)\) on \([0,8]\times[0,64]\)
times each of the 16 closed unit-sixteenth strips in \(g\). Keep
\(t\le1/8\) and \(D_{3/8}(t)\le0\), using an upper bound for \(t\)
in the latter test as justified above. The powers \(t^{1/8},t^{3/8}\)
use only square roots and a product. Apply the original necessary
bounds on \(g,P_i,D,G,Q\), volume and volume growth. Every retained
leaf lies in
\[
 g>3/8,\quad P_i<1/8,\quad D<1/2,\quad K<3/100 .              \tag{2}
\]
In particular \(E<5/3\), and \(m>13/32\) since
\(K(13/32)>3/100\). Use (2), \(D_{1/2}(t)\ge0\),
\(D_{3/8}(t)\le0\), \(V\ge6z\) and \(t\le1/8\) in the physical
calculation. No lower cutoff in \(t\) or \(E\) is necessary.

**Grid.** Write \(d=2^i\). The boxes in \((g,\ell,E)\) are
\[
 [n,n+1]/16\ \times\ [j,j+1]\,d/2\ \times\ [d,2d],
 \qquad 0\le j\le3.
\]
In the exterior only, replace the last interval by \([0,2d]\)
at \(i=-30\). These boxes cover the required inputs by \(0<\ell<E\).

| Range | \(n\) | \(i\) | Boxes |
|---|---|---|---:|
| Band | 3–15 | \(-8,\ldots,1\) | 520 |
| Exterior | 6–15 | \(-30,\ldots,0\) | 1,240 |

On both domains require \((6g+\ell-4)\ell+\eta\ge0\) by
the initial volume derivative. Invert \(K(m)\) by two independent
18-step interval bisections as in [TRIJET §3](TRIJET.md#3-arithmetic-and-replay),
on the bracket just obtained for each domain, with right end \(1/2\).

## 3. Direction and coordinate change

Set \(B=g^3\ell\). Obtain the affine root \(v=\widehat g\) by
18-step bisection on \([0,1/2]\) using
\(4(1-v)(B-v^3)-\eta v^3=0\). It lies there by \(v^3\le B\le1/8\).
The [fixed-direction identities](ALL_D.md) give
\[
 T_*=\frac{v^3}B=\frac1{1+\eta/[4(1-v)]},\qquad
 \chi=\frac{2-T_*}{3+v(1-T_*)/(1-v)},\qquad
 c=-\frac13+\frac{\log(T_* B_A/g^3)}{3V}.                  \tag{3}
\]
In (3) the last expression uses \(v^3=T_*tB_A\).
To intersect the direction interval with this bound, use the range
of \(1/V\) obtained at the two endpoints of \(t\), with zero
as lower bound if the interval reaches zero. Cap the upper endpoint
of \(t\) at the applicable upper bound from §2. If the log
calculation fails, retain the initial direction interval.

Use dots for \(\dot U=1,\ \dot c=\dot K=0\). With \(\sigma=\chi+c\),
\[
 \dot g=g\sigma,\qquad \dot\ell=\ell(1-3\sigma),\qquad
 \dot\eta=-\eta,\qquad \dot E=(2-3\sigma)\ell-E .
\]
This follows from (3) and the two product identities for \(K,B\).
As in [TRIJET §2](TRIJET.md#2-a-second-chart-for-the-variation),
\(\dot h=\sigma-1/2=c+h_{\rm aff}'(U)\).

A box may change its first coordinate once to
\(y=g-\alpha(\ell-\ell_*)-\beta(E-E_*)\). Both anchors equal the
centers at the change. The independent widths are now
\((r_y,r_\ell,r_E)\). The field named J of the input object stores
\(E\), while the local variable J in the axis initializer stores
\(\eta\). At every change the program asserts, with an outward
interval upper bound, that
\[
 r_y\ \ge\ r_g+|\alpha|r_\ell+|\beta|r_E .
\]
This includes all eight old corners. Both children inherit the
same change. In all subsequent tests the physical \(g\) uses the
full affine expression. Its initial Taylor row is
\((1,\alpha,\beta)\) and that of \(\eta\) is \((0,-2,2)\).
The first tangent component becomes
\[
 \dot y=(g+3(\alpha+\beta)\ell)\sigma-\alpha\ell-\beta(2\ell-E).
\]
When the enclosure is separated from zero the code may divide
all tangent components by \(\dot y\). The cone test is homogeneous
and invariant under reversal of the variation. This rescaling is
constant along each individual transported variation.

## 4. Enclosures at and beyond the axis

Put \(T_c=1/2,\ f=T_c^2,\ u=(T/T_c)^2\). Use series in \(u\)
for \(r,G,b,L,w,n\), with
\[
 R=1/T+Tr,\qquad a=Tb,\qquad W=Tw,\qquad N=Tn .
\]
Regularity and \(x=T^2/8+O(T^4)\) give the constants
\[
 G_0=g,\quad L_0=\ell,\quad
 r_0=(3g-1)/6,\quad b_0=(g-1+\ell/2)/2,\quad
 w_0=((6g+\ell-4)\ell+\eta)/4,\quad n_0=\ell b_0 .
\]
Here subscript zero denotes the axis series coefficient. In
particular \(w_0\) uses \(\mathcal U_x(0)=6g+\ell+J(0)-4\).
For \(k\ge1\) the coefficient equations are
\[
\begin{aligned}
 2k G_k &= f(Gb)_{k-1},&
 2k L_k &= f(w-3n)_{k-1},&
 2k w_k &= f(rw-3bn)_{k-1},\\
 (2k+3)r_k &= 3G_k/2-f(r^2)_{k-1},&
 (2k+2)b_k &= G_k+L_k/2-f(rb)_{k-1},&
 n_k&=(Lb)_k .
\end{aligned}
\]
These follow by (1), using \(N=La\) directly in the axis series.

Retain degree 16. The [implementation](negative_flow.cpp) bounds
absolute tail sums for the state and variation simultaneously,
with the product rule in every positive majorant. For each shifted
product include all retained pairs of total degree at least 16,
both mixed products with the proposed tails, and the tail product.
For \(Lb\) the same sum overcounts by including degree 16, which
is harmless. In the linear term \(w-3n\) include degree 16 and
the two tails. Multiply the first three bounds by \(f/34\), then
use them for the \(r,b\) bounds with denominators 37 and 36.
For \(n\) use the full product bound. A proposed bound is accepted
only if it dominates this update in every component.
Induction on finite partial tails uses the displayed order, with
\(n_k\) evaluated last from the already bounded coefficients
through \(k\). This proves convergence and the two enclosures at
the first cut.

All subsequent Taylor steps use (1) directly in degree 12.
The signed coefficients, positive tail products, degree-two input
dependence and moving frame use [the six-column extension](FLOOR.md)
of the [physical enclosure rules](TUBE.md#4-enclosures-of-the-orbit-and-its-fixed-direction-variation).
At a cut require \(R\ge-1,\ 0<G<1,\ L>0,\ W\ge0,\ G^3L\le B_A\).
If \(L\) is separated from zero, use
\[
 p=W/L,\quad H=p-3a,\quad J=4-L-6G+4Rp-2Z,\quad
 \delta p=(\delta W-p\,\delta L)/L,\quad \delta H=\delta p-3\delta a .
\]
The other exclusions are those of [the uniform physical calculation](UNIFORM_FLOW.md#2-transport-of-the-variation).
The [positive-end cone](MID_CONE.md) uses the values and
variations of \(G\) directly and the identity
\(\delta\mathcal U=3\delta G/G+\delta L/L\).
No division by \(J\) occurs. A stable tangent at the axis would
remain tangent at this cut, so passing the cone excludes it.

## 5. Arithmetic and replay

The [driver](negative_jets.py) checks digests of the scalar and
physical reference sources. It uses the [same binary64 rules](TAIL_FACES.md#7-replay-and-rounding)
and compiler flags. The physical steps charge \(2^{-44}\) times
the absolute majorant for signed sums and use \(1+2^{-38}\) for
positive tail sums. As in [TUBE §4](TUBE.md#4-enclosures-of-the-orbit-and-its-fixed-direction-variation),
each signed path is shorter than 130 operations. In (1) at most
12 bilinear products occur in any one interior convolution of
two components, with at most five such convolutions added in
a single equation. The axis product \(Lb\) uses at most 17 pairs.
There are fewer than 4096 operations per positive path before
widening. The input weights, moving-frame bounds and additive
underflow guards are those of [TRIJET §3](TRIJET.md#3-arithmetic-and-replay).
Logarithms reduce by at most eight square roots, then apply
the same bounded odd series. All root choices for the brackets
use interval sign tests. A failed enclosure requires subdivision
and any exhausted work or depth limit fails the replay.

Run from this directory with Python 3 and a C++20 compiler.

~~~sh
python3 -B negative_jets.py --jobs 5
~~~

The three parts can be replayed separately by using the option
**--part** with **scalar**, **band** or **outer**.
The option **--audit negative_jets_tiles.txt** checks the
[recorded grid and subdivision counts](negative_jets_tiles.txt)
without recomputing interval inequalities.

| Cover | Roots | Nodes | Axis attempts | Step checks | Retained | Flow exclusions | Input exclusions | Max depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Scalar | 16 | 30,618 | 23,523 | 179,260 | 1,629 | 8,812 | 4,876 | 30 |
| Band | 520 | 274,884 | 243,558 | 9,168,892 | 36,039 | 70,337 | 31,326 | 29 |
| Exterior | 1,240 | 563,704 | 529,572 | 25,071,402 | 98,386 | 149,954 | 34,132 | 29 |

In the first row the retained leaves are enclosed by (2). In the
last two rows every retained leaf has certified transversality.

## 6. Extension to the direction threshold \(23/64\)

**Additional result.** The exterior conclusion also holds for
\[
 V\ge6z,\qquad t\le1/8,\qquad -3/8\le c\le-23/64 .
\]
In particular the two exterior covers together with
[TRIJET](TRIJET.md) exclude stationary directions whenever
\(V\ge6z,\ t\le1/8,\ c\le-23/64\). The same statement follows
for \(X\ge4\) in place of \(t\le1/8\), since \(X\ge4,\ t\ge1/8\)
give \(c\le1/6-\log 4/\log 8=-1/2\).

The [additional calculation](narrow_jets.py) repeats the scalar
proof of (2) with \(D_{23/64}(t)\le0\). In both the scalar and
physical cut, write \(r=t^{1/4},\ s=t^{1/16},\ b=t^{1/64}\)
using successive square roots. The two powers in the sign test
are \(rsb^3=t^{23/64}\) and \(sb=t^{5/64}\). The physical lower
direction bound is now \(D_{3/8}(t)\ge0\) and the initial interval
in (3) is \([-3/8,-23/64]\). All enclosure and cone arguments
remain unchanged.

Use the same exterior rectangles in \((g,\ell,E)\) with the
index range extended to \(-50\le i\le0\). The last interval in
the definition of a box is \([0,2d]\) at \(i=-50\) and
\([d,2d]\) otherwise. This still covers \(E\) down to zero.
The [additional replay log](narrow_jets_tiles.txt) uses the same
counts and the same conventions as §5.

~~~sh
python3 -B narrow_jets.py --jobs 6
~~~

| Cover | Roots | Nodes | Axis attempts | Step checks | Retained | Flow exclusions | Input exclusions | Max depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Scalar | 16 | 42,830 | 33,850 | 265,660 | 2,336 | 13,038 | 6,049 | 33 |
| Exterior | 2,040 | 474,914 | 430,389 | 26,688,367 | 62,527 | 131,425 | 44,525 | 40 |

## 7. The \(11/32\) threshold with a lower bound on \(E\)

**Additional result.** The same projected derivative is nonzero on
\[
 V\ge6z,\qquad t\le1/8,\qquad
 -23/64\le c\le-11/32,\qquad E=(P_i+D)/g\ge 2^{-30}.
\]
The cutoff is on the sum of the two scaled jets. In particular the
proof imposes no lower bound on their ratio.

The [supplemental driver](cutoff_jets.py) repeats (2) for the
necessary sign \(D_{11/32}(t)\le0\). Put \(r=t^{1/4}\),
\(w=t^{1/32}\). The two powers entering that test are now
\(rw^3=t^{11/32}\) and \(w\). Keep that sign in the physical
calculation and impose \(D_{23/64}(t)\ge0\) by the powers in
§6. The initial direction interval in (3) is
\([-23/64,-11/32]\).

Use the exterior \(n,i,j\) indices in §2. For every \(i\)
the \(E\)-interval is exactly \([2^i,2^{i+1}]\), including at
\(i=-30\). No box in this grid extends the calculation to
\(E=0\). The propagation and shear assertions are unchanged.
Run the [recorded calculation](cutoff_jets_tiles.txt) with

~~~sh
python3 -B cutoff_jets.py --jobs 7
~~~

| Cover | Roots | Nodes | Axis attempts | Step checks | Retained | Flow exclusions | Input exclusions | Max depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Scalar | 16 | 69,702 | 57,592 | 493,826 | 3,829 | 23,357 | 7,673 | 36 |
| Exterior | 1,240 | 513,850 | 467,914 | 22,553,234 | 83,718 | 127,891 | 45,936 | 31 |

Consequently any stationary point in this direction interval
with \(V\ge6z,\ t\le1/8\) must obey
\[
 E<2^{-30},\qquad
 K=2g^3\ell(E-\ell)\le E^2/2<2^{-61},\qquad
 t=g^3\ell/B_A\le 81E/4<81/2^{32}.
\]
Here \(0<\ell<E,\ g<1,\ B_A\ge4/81\). The calculation does not
exclude that remaining corner. The [combined cover](DEEP_FLOW.md)
uses the result above with its other domains.
