# Negative directions across the third vertex

Consider the ordered nonconstant regular stable half-lines of unit
inward slope in [the combined volume proof](DOUBLE_WEDGE.md). Write
\[
 A=2m^3(1-m),\quad g=G(0),\quad P=P_i,\quad D=K/(2gP),
 \quad t=g^2P/A,\quad V=-\log t,\quad c=\log(\widehat g/g)/V .
\]
Here \(\widehat g\) is the affine jet with the same \(K\) and
\(U=\log(g^2P)\). A stationary point means a zero of
\(\Phi_U+(h'_{\rm aff}+c)\Phi_h\) on the stable section.

**Computer-assisted theorem.** For every \(0<K<32/729\) and
\(c\le-171/512\) there is exactly one limiting shot and it is
simple. The same holds on the following larger rays.

| Angular range | Directions |
|---|---|
| \(K\ge 2^{-1575}\) | \(c\le-1/3\) |
| \(K\ge 2^{-53}\) | \(c\le-5/16\) |
| \(K\ge 1/8192\) | every \(c<0\) by the [earlier proof](DOUBLE_WEDGE.md#3-counts-and-connectivity) |

In fact every possible negative stationary shot must be in one of
the following regions, subject also to the earlier restrictions.

| Location | Necessary conditions |
|---|---|
| Small \(g\) | \(g<1/16,\quad 3V(c+1/3)>\log 15\) |
| Intermediate \(g\) | \(1/16\le g<1/8,\quad 8<(P+D)/g<16,\quad 3V(c+1/3)>\log 11\) |
| Near \(g=1\) | \(g>1023/1024,\quad P+D<2^{-40},\quad -171/512<c<-1/3,\quad P<2^{-1536},\quad K<2^{-1575}\) |

The argument uses all regular stable shots, including any that lie
on a detached component. These results are outside Lean.

**Subsequent result.** The [negative panels](G_PANEL.md) and
[dominant-\(D\) calculation](D_END.md) exclude the first two
rows. The [dominant-\(g\) proof](G_END.md) excludes the third,
including arbitrarily small \(K\). See the
[combined conclusion](FULL_PROJECTION.md) for both signs.

## 1. Two tests at the third vertex

We first prove nonvanishing on either row below without imposing a
lower bound on \(P/D\) or \(D/P\). Put \(r=P+D,\ \lambda=P/r\).

| Test | \(r\le r_*\) | \(c\) | \(a_{\max}\) | \(C\) | \(F\) |
|---|---|---|---:|---:|---:|
| outer | \(2^{-30}\) | \(\le-11/32\) | 97 | 100 | 197 |
| vertex | \(2^{-40}\) | \(\le-171/512\) | 1537 | 1540 | 3079 |

The [scalar exclusion](G_LOCAL.md) gives \(g>1023/1024\).
Use the [fixed-direction identities](ALL_D.md#1-the-projection-in-jet-coordinates)
\[
 T=\frac{1}{1+D/(2g(1-\widehat g))},\qquad
 \chi=\frac{2-T}{3+\widehat g(1-T)/(1-\widehat g)},\qquad
 \sigma=\chi+c.
\]
Since \(0<\widehat g\le1/2\), one has \(1-T\le D/g\),
so \(\sigma\le1/3+r_* /(3g)+c<-1/a_{\max}\).
Multiplying the variation with \(\dot U=1\) by \(a=-1/\sigma\) gives
\[
 \Delta\log(g,P,D)=(-1,a+2,-a-1),\qquad
 \Delta\lambda=(2a+3)\lambda(1-\lambda).
\]
Thus \(|\Delta\log r|\le C\), \(|\Delta r|\le Cr_*\), and
\(0\le\Delta\lambda\le F\lambda(1-\lambda)\).

Apply the [positive-\(J\) passage proof](VERTEX_FLOW.md) with
\(M=g\), the entire interval \([1023/1024,1]\), the full radial
interval and each closed sixteenth of \([0,1]\) for \(\lambda\).
Use \(2^{-7}\) and \(2^{-10}\) respectively for upper bounds on
\(r^{1/4}\). The regular scalar and adjoint series have \(N=28\)
at \(x=3/16\). Their scaled products are
\[
 gP/r=g\lambda,\quad gD/r=g(1-\lambda),\quad
 PD/r=\lambda D,\quad gPD/r^2=g\lambda(1-\lambda).
\]
Thus the adjoint gives \(L/r\) and \(J\) at the cut without any
division by a small jet. Each convolution has at most 29 product
pairs, and each series sum at most 32 terms. They fit the same
256 signed and 4096 nonnegative operation bounds used in the
[adjoint grids](DOUBLE_WEDGE.md#1-the-range-from-one-to-two).
The weighted logarithmic bound, block, invariant cone and both exit
calculations are unchanged. Passing the entry test proves
transversality for the original direction because \(a>0\).

## 2. Covering the region away from the third vertex

By [the combined proof](DOUBLE_WEDGE.md#2-separating-the-two-signs)
a possible negative stationary point has
\[
 m>639/1280>511/1024,\quad K<1/8192,\quad t<2^{-20},\quad
 P<3/64,\quad D<4.
\]
Also \(c>-11/32\). Indeed the [previous negative-ray bound](NEGATIVE_JETS.md#7-the-1132-threshold-with-a-lower-bound-on-e)
and the [volume exclusions](VOLUME_CUT.md) would otherwise
force \(E=(P+D)/g<2^{-30}\), hence \(r\le2^{-30}\),
contradicting the outer test.

Put \(\ell=P/g=At/g^3\). Use the
[regularized six-variable flow](NEGATIVE_JETS.md) in \((g,\ell,E)\).
The regular and lower grids cover the following boxes. All real
intervals are closed and all index bounds inclusive.

| Solver | \(16g\) | \(\ell\) | \(E\) |
|---|---|---|---|
| lower | \([1,2]\) | \([0,2^{-11}]\) | \([0,8]\cup[16,128]\) |
| regular | \([2,15]\) | \([0,2^{-14}]\) | \([0,64]\) |
| regular | \([15,16]\) | \([0,2^{-14}]\) | \([2^{-9},64]\) |

The bounds follow from \(A<1/8, D<4\).
Take unit panels in \(16g\), one interval in \(\ell\), and
\([2^i,2^{i+1}]\) in \(E\) for \(i\ge-9\) up to the listed end,
adding \([0,2^{-9}]\) at index \(-10\) when the lower endpoint is
zero. Omit index 3 on lower. The attempted transversality
calculation there exhausted the subdivision budget. We retain that
region and apply only a scalar bound in §4. The executable arguments are the left integer in \(16g\),
\(i\) and 0. Use the mass bracket \([511/1024,1/2]\), the
volume cut \(t\le2^{-20}\), and the original derivative calculation
with initial interval \([-11/32,0]\). The axis series, variation,
time steps, shears and cones are those of the regularized solver.
The restart limits are 30,000 for regular and 150,000 for lower.

## 3. Two endpoint vectors on one trajectory

Suppose \(15/16\le g<1\) and \(2^{-40}\le E\le2^{-9}\).
The exact identity
\[
              3V(c+1/3)=\log(TA/g^3)
\]
gives \(c<-1/3\). Since \(g=\widehat g t^c\) and
\(\widehat g^3=TAt\), the bound \(c>-11/32\) gives
\[
              15/16\le g<\tfrac12 t^{-1/96},\qquad t<2^{-48}.
\]
Use one interval in \(16g\), \([0,2^{-43}]\) in \(\ell\), the
same dyadic panels in \(E\) for \(-40\le i\le-10\), and the new
volume cut. This is the paired grid with restart limit 18,000.

The tangent with \(\dot U=1\) at fixed \(K\) in these coordinates is
\[
  (g\sigma,\ \ell(1-3\sigma),\ (2-3\sigma)\ell-E).
\]
At the same base point replace \(c\) in \(\sigma\) by \(-1/3\)
and \(-11/32\) to form two endpoint vectors. The actual tangent
is a convex combination of them. Each preserves \(K\) to first order
by \(K=2g^3\ell(E-\ell)\). Both thus obey the linearized physical
constraint. The weights are unchanged by the variational equation at
a common time. The two endpoint vectors do not require the actual
direction of the base point to equal either endpoint.

Propagate both enclosures with the step length chosen by the first.
At the same time require both to pass **one common row** of the
[positive-end tests](MID_CONE.md). Also require the same strict
sign of the pressure variation \(\delta p\) in those coordinates.
These conditions pass to the convex combination. Indeed each row
bounds absolute values and an angular norm by multiples of
\(|\delta p|\). In a tapered row the norm is multiplied by the same
nonnegative state norm for both vectors. The triangle inequality
applies and no cancellation of \(\delta p\) is possible.

The solver stores a bit for each of the 18 tapered and six ordinary
rows, using the high bit for the sign. If the tangent in sheared
coordinates is divided by its first component, this component must
be separated from zero by \(2^{-32}\). Its sign is restored before
the comparison. The common row and sign refer to the unscaled
vectors. If no test succeeds, the code continues the flow or
subdivides. A failed assertion or exhausted budget fails the tile.

## 4. Consequences

The grids leave \(g<1/16\), the omitted portion of lower,
or \(g\ge15/16,\ E<2^{-40}\).
In the latter case \(r<2^{-40}\), so §1 gives \(g>1023/1024\)
and \(c>-171/512=-1/3-1/1536\). As in §3,
\[
 g<\tfrac12 t^{-1/1536},\quad
 P=At/g^2 < 2^{-1536}/(8g^{1538}) < 2^{-1536},\quad
 K=2gPD<2^{-1575}.
\]
The denominator estimate uses \(8(1023/1024)^{1538}>1\).

When \(g<1/16\), use \(\widehat g^3\le At<2^{-23}\),
so \(\widehat g<1/128\). Now
\[
  15g^3/T=15g^2\big(g+D/(2(1-\widehat g))\big)
        <15(1/16)^2(1/16+256/127)<.124<A .
\]
Thus \(3V(c+1/3)>\log15\), in particular \(c>-1/3\).
If also \(c\le-5/16\), then \(V>16\log15\), hence
\(t<15^{-16}<2^{-48}\). The
[angular estimate](VOLUME_CUT.md#3-small-volume-on-the-negative-side) gives
\(K<5t^{31/32}<2^{-58}\).

For \(1/16\le g<1/8,\ 8<E<16\) we use the
[scalar jet solver](verify_g_local.py). On the closed box
\[
 0\le g\le1/8,\quad 0\le P\le3/64,\quad 0\le D\le4
\]
with \(B=g^2P\le2^{-23}\), the scalar bound is
\[
             250\cdot 11g^2(127g+64D)<31\cdot127 .
\]
The [jet-separation solver](JET_SEPARATION.md#2-closed-scalar-covers)
uses the same physical and volume exclusions. The new algebraic
cut checks either \(2^{23}B>1\) or the displayed strict inequality
on the entire input subbox. Failure to decide any leaf fails the
run. The [replay](g_local_replay.txt) uses 8,435 nodes, 6,627
axis attempts, 156,488 trial steps, 2,410 trajectory exclusions,
1,808 input cuts and depth at most 30.

Since \(\widehat g<1/128\), this gives
\(11g^3/T<.124<A\), or \(3V(c+1/3)>\log11\).
For \(c\le-5/16\) we get \(t<11^{-16}<2^{-55}\) and
\(K=2AtD/g<4t<2^{-53}\) since \(E<16\).

Each stated uniqueness result now follows by
[properness](TUBE.md#6-from-the-derivative-to-connectivity)
from the count at large negative direction.

## 5. Replay

Use Python 3 with assertions, SymPy and Clang C++20 under the
[usual binary64 assumptions](VOLUME_CUT.md#4-verification-and-consequences).
The first command runs both scalar tests. The second checks the
passage algebra and the earlier saved exit counts. The next two
audit the new records and reintegrate one tile per solver. The last
two repeat all five new grids and compare every row.

~~~sh
python3 -B verify_g_local.py
python3 -B verify_vertex_flow.py
python3 -B g_vertex.py --audit g_vertex_tiles.txt
python3 -B g_vertex.py --sample g_vertex_tiles.txt
python3 -B g_vertex.py --jobs 6 --record fresh_g.txt
cmp fresh_g.txt g_vertex_tiles.txt
~~~

| Solver | Tiles | Nodes | Axis attempts | Trial steps | Cone | Excluded | Cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| regular | 223 | 118,709 | 117,008 | 4,593,336 | 9,329 | 48,436 | 1,701 | 35 |
| lower | 16 | 44,250 | 43,521 | 1,858,122 | 3,051 | 18,353 | 729 | 30 |
| paired | 31 | 63,607 | 63,607 | 5,474,677 | 10,831 | 20,988 | 0 | 38 |
| vertex | 16 | 53,568 | 53,568 | 4,958,580 | 18,086 | 8,706 | 0 | 15 |
| outer | 16 | 50,404 | 50,404 | 4,625,860 | 16,897 | 8,313 | 0 | 15 |

The [302 rows](g_vertex_tiles.txt) give the zero-based solver index,
input arguments, then the seven columns from nodes to depth.
There are 21,510,575 trial steps including rejected trials. A paired
step counts once for the two simultaneous enclosures. The last two
solvers attempt an axis start at every node. These counts exclude
both scalar tests. The [driver](g_vertex.py) checks the source
digests of its parent integrations. The audit checks the mesh and
counts without redoing the integrations.
