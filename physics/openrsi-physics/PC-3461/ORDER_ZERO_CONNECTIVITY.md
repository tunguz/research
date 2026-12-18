# Order zero at every positive angular level

15 December 2026 · Negative cosmological constant · Computer-assisted proof

**Theorem.** Use ordered axes, \(\Lambda=-1,\ c=1\), and complete
order zero by adjoining just the order-zero affine resonances.
Write \(K_0=3267/117649\).

| Angular level | Completed order-zero fiber | Non-affine fiber |
|---|---|---|
| \(0<K<K_0\) | One circle with two affine marks | One open arc of each sign |
| \(K=K_0\) | The homogeneous resonance | Empty |
| \(K>K_0\) | Empty | Empty |

The only critical point of \(K\) on this completed space is the
homogeneous maximum. Each signed non-affine space is connected.
Every non-affine solution can approach Kerr at its **own fixed \(K\)**.
There is no detached order-zero component.

The assertion is about normalized profiles before identifying the axes.
At fixed \(0<K<K_0\) each arc contains a continuum of distinct profiles.
A further constraint such as a specified ratio of the two slopes
asks a different counting question. Separate proofs give the exact
slope table for [every positive level](research/detached/zero_strip.md)
at \(7/25\le k_R/k_L\le25/7\). The table holds for arbitrary ratios at
[\(K\ge K_0/4\)](research/detached/slope_counts/local.md) and for
[all sufficiently small positive \(K\)](research/detached/zero_faces.md).
The width near zero is unknown. At order one the [complete angular diagram](research/detached/positive_orders/README.md)
also holds throughout \(K>0\).

## 1. What must be shown at one end

Normalize the inward slope at the starting end to one. Let
\[
 g=G(0),\quad p=P(0),\quad D=K/(2gp),\quad
 w=p+D,\quad q=D/w,\quad K=2gq(1-q)w^2 .
\]
Write \(F=I-1\) for the [analytic divided shot](UNIFORM_SHOT.md).
Its zeros in the admissible domain are exactly the completed
order-zero matches. A non-affine match has \(W=G'''/G\) strictly
of one sign, since this order has no interior mode zeros and the
mode cannot vanish at a regular endpoint. Reversal changes its
inward sign. Start at the end with \(W>0\). We prove
\[
                        dF|_{\ker dK}\ne0 .                       \tag{1}
\]
In the notation of the
[one-end criterion](research/detached/README.md#only-one-end-needs-to-pass-the-test),
put
\[
 U=g(1-g)\partial_g-\tfrac12(1-g)w\partial_w,\qquad
 V=q(1-q)\partial_q-\tfrac12(1-2q)w\partial_w .
\]
Both annihilate \(K\) and their \(g,q\) components are independent.
Thus (1) means precisely \((UF,VF)\ne(0,0)\). The direction used
to prove nonvanishing can depend on the region.

The [axis formulas](UNIFORM_SHOT.md#1-bounds-on-the-two-input-jets) give
\(d_0=G''(0)=D-2(1-g)(p-g)=-3W(0)/10<0\).
Thus \(p>g\) and \(D<2p\). The bounds \(g^2p\le1/8\) and
\(3p/16\le1\) from the [energy estimate](FIXED_AXIS.md#2-locating-the-high-orders)
and [axis estimate](UNIFORM_SHOT.md#1-bounds-on-the-two-input-jets)
give a bounded search domain
\[
             0<g<1/2,\qquad 0<q<2/3,\qquad 0<w<16 .             \tag{2}
\]
No separation from zero is assumed for any jet.

## 2. Covering all possibilities

Set \(L=99K_0/100=323433/11764900\). The cases below overlap
at their boundaries.

1. **\(K\ge L\).** The [global upper bound](ORDER_ZERO.md)
   leaves only \(K\le K_0\), with equality only at the homogeneous
   point. The [mean and variance estimates](research/detached/zero_band.md)
   put every remaining match on the [warp disk](ZERO_BLOCKS.md).
   On this disk, using the two Legendre coefficients with radius
   \(\rho\), the [radial estimate](research/detached/zero_radial.md)
   proves
   \[
       \partial_\rho[(K/K_0-1)/(5/14)^2]<-2.485\rho
       \qquad (0<\rho\le2/5).
   \]
   The same proof checks the rank of the differentiated fixed point
   equations. Thus a multiple defining function cannot conceal a
   failure of (1).
2. **\(K\le L\), outside the narrow rectangle.** If
   \(128g\ge1\), \(128q\le44\) or \(128q\ge58\), the
   [fixed-\(K\) interval proof](research/detached/zero_angular.md)
   gives the explicit sign
   \[
      (g-3/14)UF+(q-4/11)VF>0
   \]
   at every match in this region.
   It uses a mode divided by \(d_0\) to control shots arbitrarily
   close to the affine locus, and an [analytic exclusion](research/detached/zero_peak.md)
   on long rising trajectories. The [23 panels](research/detached/zero_angular_replay.txt)
   cover 5,490 unit squares in the scaled coordinates and the full
   range of \(w\) in (2). The upper limit \(86/128\) for \(q\)
   exceeds \(2/3\), and the angular rejection threshold .027499
   exceeds \(L\).
3. **\(0<128g<1,\ 44<128q<58\).** The separate
   [bracket exclusion](research/detached/zero_divided.md#orientation-and-compact-slices)
   with 6,084 leaves rules out \(w\notin(24/32,27/32)\).
   That exclusion uses no derivative assumption and extends up to
   \(128q=62\). On the closed remaining box the
   [narrow-region proof](research/detached/zero_ridge.md)
   proves (1). Its fixed-\(K\) pass terminates on 269,761 leaves.
   Of these 153,583 cannot contain a match, 16,507 pass a direct
   return test and 99,671 pass the growing-variation test below.
   These counts refer to parameter boxes. A box can contain no solutions.

The third case removes the need for an effective small-\(K\) cutoff.
Here is the key reason the test can finish before a very long return.
Suppose (1) failed. Vary the initial jets by
\((\dot g,\dot p,\dot D)=(-g,2p,-D)/16\). This fixes \(K\)
and \(\log(g^2p)\). The [cap rank identity](ADS_ISOLAS.md#1-the-rank-equations)
forces this variation to be regular at the second end and to
preserve its slope. On the decreasing side of \(Q\), compare
the variation at **equal \(Q\)**. The potentially divergent term
in the variation of \(-Q_x/\sqrt Q\) then vanishes because the slope
variation is zero. The entire variation vector \(Z\) stays bounded.

The [fixed-slope proof](research/detached/zero_slope_cone.md)
constructs a symmetric matrix \(C\) and sets \(y=-\log Q\).
It verifies, by 480 exact rational matrix checks,
\[
      \frac{d}{dy}(Z^\top C Z)\ge \frac{14}{25} Z^\top C Z .
\]
The incoming verifier proves strict positivity at a finite point on
each leaf using this test. The estimate would make the form unbounded
as \(y\to\infty\), giving the contradiction. This argument proves
the nonvanishing of the **pair** of fixed-\(K\) derivatives. It
does not require the chosen variation alone to miss the regular cap.

## 3. From regularity to the entire diagram

At a successful end the implicit function theorem gives a smooth
surface and the restriction of \(K\) is a submersion. Axis reversal
preserves \(K\) and identifies the local solution germs analytically,
using the outgoing jet recovery in both directions. Thus submersion
holds at every ordered non-affine profile. At each affine resonance
below \(K_0\), the [local sheet](BIFURCATION.md) is regular and
the [tilt derivative of \(K\)](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
is nonzero. The signed amplitude is transverse to the affine locus.

For any closed band inside \(0<K<K_0\) the completed order-zero
space over the band is compact by [fixed-order compactness](COMPACTNESS.md).
The normalized gradient field \(\nabla K/|\nabla K|^2\) transports
fibers across it. One can choose a lifting field tangent to the
resonance curves near the marks using the local coordinates
\((K,d_0)\) there and a partition of unity. Thus transport also
preserves the marks and the two signs. Start in the
[upper band](research/detached/zero_band.md) where the fiber is a
single marked circle. Every positive lower level can be reached
on a compact band. This proves the table and connectivity, with no
claim about a limiting fiber at \(K=0\).

### A second argument for absence of detached components

The [fixed-jet-ratio calculation](research/detached/zero_divided.md)
first uses the radial test \(F_w\ne0\) and compact slices to confine
a hypothetical detached component entirely to the third case.
By [small-level attachment](SMALL_K_COUNTS.md) it is bounded away
from zero in \(K\). It is closed in the completed order space, so
it is compact. Take a maximum of \(q\) on it. The
[second pass](research/detached/zero_ridge.md#second-pass-fixing-the-jet-ratio)
shows \(dF|_{\ker dq}\ne0\) everywhere in this box by using two
variations and a [different quadratic form](research/detached/zero_cone.md).
At the maximum the implicit function theorem therefore gives
nearby points of the same component with larger \(q\), impossible.
This separate argument shares the interval integrator with the
first proof. It does not require the full angular derivative estimate.

## 4. Verification

From the problem root, use Python with python-flint and SymPy and
a C++ compiler with the strict flags in the interval notes. The
[driver](research/detached/verify_zero.py) runs the new calculations
and checks the final subdivisions against the saved records.
It also verifies exact agreement of the matrices in the C++ code
with the matrices used by the rational verifiers.

~~~sh
python3 -B research/detached/verify_zero.py --jobs 16
python3 -B verify_angular_orders.py
~~~

For a quick coverage audit one can run
~~~sh
python3 -B research/detached/verify_zero.py --records-only
~~~
This last command checks the saved tilings, counts and matrix
identity. It also checks rational inequalities for the initial
analytic disks, Taylor tails, regular return and high rising warp.
It does not recompute the interval proofs. Different
compiler versions may yield different valid subdivision counts.
The driver flags such differences for inspection. The analytic
arguments cited above remain prerequisites, including the initial
jet estimates, the cap variation identity, the upper rigidity result
and compactness. The [Lean verification](lean/ZERO_CONE.md)
covers the variation estimates and the panel cover. The full
interval integrations and global argument remain outside Lean.
There has been no external referee review.
