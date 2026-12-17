# Large D and small pressure at positive angular constant

Use the [unit inward slope convention](slope_contact.md),
\[
 g=G(0),\qquad P=G_x(0)+2g(1-g),\qquad D=2(1-g)(P-g)-S,\qquad
 K=2gPD=k(m)=8m^3(1-m)^2(1-2m)
\]
with \(S=-G_{xx}(0)\), \(1/3<m<1/2\). Define \(H=P+(35/256)g\).
Let \(X=\partial_P+2(1-g)\partial_D\), and let \(\Phi\) be the
actual minus stable log-volume velocity at a late cut.

**Computer-assisted theorem.** Every regular stable half-line with
\(0<K<32/729\), on either sign, satisfies
\[
             D\ge7/8 \quad\text{or}\quad H\le1/16
           \qquad\Longrightarrow\qquad X\Phi>0.
\]
Two additional sufficient tests are \(H\ge1/8,\ D\ge3/4\)
and \(H\ge1/4,\ D\ge11/16\). In particular \(P\le13/768\)
suffices, since \(g<1/3\) implies \(H<13/768+35/768=1/16\),
and larger \(g\) already has strict orientation.
Thus simultaneous zeros of the first and second slope derivatives on
the solution locus are impossible there. The proof is outside Lean.

For fixed \(0<g<1,S\), the large \(D\) conditions together give
a terminal interval of slopes, since both \(D,H\) increase with \(P\).
The small \(H\) condition gives an initial interval. Each separately
contains at most one solution, since every such crossing is upward
by the [orientation theorem](halfline_order.md). For
\[
              -S\ge 7/8+2g(1-g)
\]
all slopes satisfy the first condition. In fact \(-S\ge 83/64\)
suffices uniformly. If the sign fails, then \(g<1/3\),
\(P>13/768\) and \(D<7/8\). This would give
\[
  -S=D+2g(1-g)-2(1-g)P<7/8+4/9-(4/3)(13/768)=83/64 .
\]
In these ranges of negative \(S\) the [signed count](slope_degree.md)
is the actual count. With the zero-angular threshold \(\beta_0\)
of that theorem,
there is one solution precisely when
\(g<\beta_0((-S-2g(1-g))/g)\), and zero otherwise.
The two intervals need not overlap for general data.

## Shells and coordinates

By the [large warp bound](interior_corner.md), [small warp bound](interior_axis.md),
[transverse face bounds](interior_faces.md), [small sums](contact_interval.md),
[upper angular interval](contact_upper.md) and
[initial volume criterion](halfline_order.md#5-a-region-of-existence-and-uniqueness),
we need only consider
\[
 \frac1{512}<g<\frac13,\quad P>\frac1{512},\quad
 \frac1{512}<D<\frac{13}8,\quad P+g>\frac1{128},\quad P+D>\frac14,
 \quad g^2P<\frac7{128},\qquad K<0.04388929.
\]
The [pressure bound](interior_geometry.md) gives \(P<3/4\)
when \(D\ge1/2\) in a possible failure. The small \(H\) assertion
already implies this pressure bound for \(D<1/2\).
Thus \(1/512<H<1\). Use shells
\[
 n=1,\ldots,9,\qquad r=2^{-n-1},\quad t=\min(16r,3/16),\quad
 2r\le H\le4r,\quad 0\le g\le2t.
\]
Indeed \(g\le\min(4r\cdot256/35,1/3)\le2t\). Each solver uses
\(P=H-(35/256)g\), with independent inputs \((s,g,H)\).
Write \(x=H-3r\), \(w=2(1-g)\).

* The affine chart is the second [small-jet chart](contact_interval.md#2-small-initial-warp-with-one-small-axis-jet)
  with \(D=s-dg-a x\). It checks \(d,a\ge0\), \(2dt\le5/8\)
  and \(ar\le1/4\), so \(s\in[1/4,5/2]\) suffices for
  \(1/2\le D\le13/8\). The tangent in input coordinates is
  \((w+a,0,1)/512\).
* The quadratic chart uses
  \[
    D=s+f(g,H),\qquad f=C_0+g(C_1+C_3g+C_4x)+x(C_2+C_5x).
  \]
  The coefficients were chosen by rounding exploratory least-squares
  fits to multiples of \(2^{-16}\). No fit accuracy enters the proof.
  The input interval \(s\in[-2,2]\) covers \(1/2\le D\le13/8\)
  because the verifier checks \(-3/8<f<5/2\) on the entire initial
  box. The lower chart uses the same change for \(1/512\le D\le1\),
  checking \(-1<f<2\). At shell 5 the lower chart splits
  \(g\in[0,2t]\) into four closed subintervals of width \(t/2\)
  with centers \((1+2j)t/4\), \(0\le j<4\). The tangent is
  \[
        (w-C_2-C_4g-2C_5x,0,1)/512 .
  \]
  As in the [curved chart](interior_warp.md) we reconstruct \(D\)
  in the quadratic Taylor algebra before the regular axis recursion.
  The shear has no bearing on which stable shots are considered.

At shells 5 through 9 we use both upper and lower charts.
Their union covers all required \(D\) when \(H\le1/16\).
At shells 4, 3, 2, 1 the upper charts impose the lower bounds
on \(D\) of \(7/8,3/4,11/16,11/16\), respectively.
Adjacent shells include their shared boundary.

Both tangents represent \(X/512\), with
\(\delta K=2g(D+wP)/512>0\). At the axis also discard violations
of \(K\ge P^2(4g-6g^2-P)\), which follows from nonnegative initial
volume derivative as in the [transverse calculation](interior_faces.md#2-finite-tests).

## Verification

All charts use the [pressure solver](interior_geometry.md) with
degree-28 regular axis germ, physical polynomial flow, strict incoming
and late cones, and the same [binary64 assumptions](../../../MIDDLE_FLOW.md#6-arithmetic-and-replay).
The affine solver retains the \(K<0.041\) restriction for cone tests.
The quadratic and lower solvers intersect \(K\) with
\([0,0.04388930]\) and use 18 bisections for each bound on \(m\)
on \([343/1024,1/2]\) when \(K<0.04388932<k(343/1024)\).
They impose the [sharper volume bounds](interior_warp.md#sharper-volume-test-for-the-lower-tiles)
on \(G^3L\) at every cut and on the log-volume displacement
during the cone test. The tangent still varies the physical initial
data with reference \(m\) frozen. Only values are restricted by
the stable-shot inequalities.

Each trial ends with a strict positive cone test, a state exclusion
or another signed estimate, or requires subdivision. Each split checks
center displacement exactly and requires both children to pass.
Any unproved box, work cap or assertion failure fails its shell.

From the problem root run

~~~sh
python3 -B research/detached/general/core_radial.py --jobs 2
~~~

Use the option `--tile 6` for both charts on shell 6. Use `--source`
with the chart name to print the exact translation unit.
The driver checks the source hashes and tree counts.

The parameter is the lower D bound in sixteenths on the affine
and quadratic charts. The wider chart uses the affine solver with increased work limits. On the lower chart parameter 1 selects the
interval from 1/512 through 1. The slice5 chart uses the same
interval and its parameter selects the warp sector j.

| Shell | Chart | Parameter | Nodes | Positive cones | Other exclusions | Trial steps | Depth |
|---:|:---|---:|---:|---:|---:|---:|---:|
| 6 | quadratic | 16 | 374,109 | 32,028 | 155,027 | 14,749,436 | 30 |
| 5 | quadratic | 16 | 294,105 | 17,671 | 129,382 | 9,843,299 | 33 |
| 7 | quadratic | 16 | 188,991 | 17,274 | 77,222 | 7,530,557 | 30 |
| 8 | affine | 16 | 47,499 | 6,926 | 16,824 | 2,281,729 | 27 |
| 9 | affine | 16 | 7,989 | 888 | 3,107 | 340,174 | 27 |
| 4 | wider | 14 | 159,795 | 10,447 | 69,451 | 6,045,478 | 30 |
| 3 | affine | 12 | 101,077 | 0 | 50,539 | 1,733,066 | 25 |
| 2 | affine | 11 | 33,909 | 0 | 16,955 | 420,411 | 21 |
| 1 | affine | 11 | 15,733 | 0 | 7,867 | 138,165 | 21 |
| 6 | lower | 1 | 150,395 | 6,998 | 68,200 | 3,636,961 | 30 |
| 7 | lower | 1 | 33,161 | 0 | 16,581 | 316,427 | 20 |
| 8 | lower | 1 | 14,085 | 0 | 7,043 | 125,163 | 18 |
| 9 | lower | 1 | 2,181 | 0 | 1,091 | 17,056 | 16 |
| 5 | slice5 | 0 | 281,823 | 15,376 | 125,536 | 8,951,081 | 29 |
| 5 | slice5 | 1 | 231,593 | 21,881 | 93,916 | 8,949,667 | 28 |
| 5 | slice5 | 2 | 114,851 | 14,307 | 43,119 | 4,657,880 | 28 |
| 5 | slice5 | 3 | 30,685 | 4,017 | 11,326 | 1,245,688 | 28 |
| All 17 runs | | | 2,081,981 | 147,813 | 893,186 | 70,982,238 | 33 |

The table counts tests on enclosing boxes. A cone exit certifies the
derivative at every admissible stable shot in the box and makes no
existence assertion. An exclusion may invoke a previous strict sign
theorem. The work counts are for the recorded run and can vary with
compiler arithmetic within the stated assumptions.

A separate trial with the quadratic chart and arguments 4 and 12
would lower the threshold on shell 4 to \(D\ge3/4\). The run
exceeded the 500,000-node cap after 21,596,242 flow trials.
It is omitted from the table and yields no conclusion on the
additional region \(1/16<H<1/8,\ 3/4\le D<7/8\).
