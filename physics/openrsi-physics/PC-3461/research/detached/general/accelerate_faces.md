# Excluding finite angular critical points near vanishing jets

Let \(n\ge4\cdot10^{21}\), \(0<K\le7/160\). Use the smaller inward
slope first, scaled to \(Q_x(0)=1\), with the
[three axis jets](../../../TRIJET.md) \(g,P,D\) and \(K=2gPD\).
Here a critical point means a non-affine finite profile where the
matching equations fail to give regular local coordinates including
\(K\). Put \(M=\max(P,D),\,Y=\min(P,D)\).

**Computer-assisted localization.** At any such point
\[
 \min(g+P,g+D,P+D)>1/128 .
\]
If also \(g\le1/2\) and \(P+D\ge1/4\), then
\[
             \min(g,P,D)>1/512,\qquad K>7/16384 .
\]
These are necessary conditions. They give no count of components on
their own. All the estimates here are outside Lean.

## 1. Directions and finite-time tests

At a critical point use the
[jet bounds and comparison budget](effective_band.md#1-a-bound-for-transferring-cone-tests)
and the [finite vertex theorem](../../../FINITE_VERTICES.md).
We have \(0<g<1,\ 0<P<11/4,\ 0<D<4,\ g^2P\le1/8\),
positive log-volume derivative to the incoming cut and at least
two jets above \(2^{-41}\). In particular the left trim is 5.
The derivative of the reduced finite matching residual vanishes
on **every** variation at fixed \(K\).

Use a line of logarithmic velocities whose three entries sum to zero.
This gives bounded raw derivatives without dividing by a small jet.
On the shells where two jets collapse, take velocity \(1\) on the
dominant jet and \(-1/2\) on both others. On a face where only one
jet vanishes, take \(-2\) on it and \(1\) on the other two. The
direction can vary between boxes. Either orientation entering a
positive cone suffices.

For the raw integrations use the
[finite comparison](effective_shadow.md#3-applying-the-lemma-to-interval-calculations)
for fixed \(K\). All axis velocities in the raw jets are at most 8.
The cuts used lie in \(1/8\le x\le1/2\), so the same proof using
\(x(1-x)\le Q\le x(1+2x)\) gives \(.1<s<2\) and the derivative
budget at each cut. There are at most 340 advances of physical
length at most \(1/4\). Through all these stations the finite
state bounds apply. If the variation annihilates the finite
residual, the comparison supplies a corrected stable trajectory
and a tangent with \(\delta K=0\) through the stations. We enlarge
the state and derivative radii by \(2^{-500}\), with the additional
conditioning allowance in that proof. Only the finite orbit needs
to be regular at the initial axis.

Use the [raw tests](contact_interval.md#3-tests-and-arithmetic)
and degree-28 series, replacing the oriented pressure derivative
lower bound by the maximum of its two signed lower bounds. Indeed
the angular forcing is zero. No test passes unless one orientation
has a strictly positive derivative bound. The pressure conditioning
uses the corrected positive future. The warp solver also uses the
[earlier radial test and incoming cone](interior_axis.md#2-positive-orientation-on-either-side-of-the-radial-turn)
with either sign of \(D_1\), zero forcing, and the differentiated
energy identity of the corrected tangent. As in the comparison
proof, the trajectory has increasing volume up to its stable limit,
and the canonical radial lower bound follows from its future.
Either cone contradicts tangency.

For clarity, the solvers use only \(g^2P\le1/8\) at the raw axis
except in the small-\(g\) chart **warp**, where the tighter inherited
guard is redundant by §3. In particular **angle** and **upper** have
no \(7/128\) volume test. Their \(H\le1/128\) clause is inactive
since it is restricted to chart zero, and both use charts 1 and 2.
The condition that the interval upper bound for \(K\) is below .041
only enables the cone and the \(m\)-dependent auxiliary tests.
Indeed \(k(3/8)=675/16384>.041\), so the two dyadic bisections
on \([3/8,1/2]\) enclose the true \(m\) on every such box.
Otherwise a state test independent of \(m\) or subdivision is required.
At cone evaluation the
[pressure inequality](../../../VOLUME_CUT.md#1-using-the-volume-equation-at-a-cut)
needs only the constraint, \(p\ge0,\ G^3L\le m^3(2-2m)\) and the
local denominator and sign checks. These hold for the corrected
future or are tested explicitly. The solver adds
\((1+|b|)2^{-500}\) to the conditioned radius with projection
coefficient \(b\), so errors in both entries of that projection
are allowed.

## 2. From the vertices to radius \(1/128\)

For a pair of small jets denote their sum by \(u\).
For \(u\le2^{-24}\) repeat
[the finite vertex proof](../../../FINITE_VERTICES.md#3-excluding-all-three-vertices)
with these changes.

* The scalar solver **j** takes both small jets in \([0,2^{-24}]\).
  It excludes the same five intervals for the remaining jet.
  The two old entry covers with \(P\) or \(D\) dominant already
  take \(u\le2^{-24}\). Their logarithmic velocities are \(-1\)
  on the large jet and \(1/2\) on both others. The small-jet ratio
  is fixed and the log-sum variation \(1/2\) fits the original bounds.
* For \(g\) dominant use the
  [shared entry](../../../G_END.md#1-the-shared-incoming-calculation)
  with velocities \((-1,2,-1)\) on \((g,P,D)\). Solver **g** extends
  its entire radius to \(2^{-24}\), including the upper weight
  \(u^{1/4}\le 2^{-6}\). All 16 closed ratio panels are tested.
  The subsequent vertex block, time argument and modified finite
  exits are unchanged. The exit parameter bound follows already
  from \(K\le 2u^2\le2^{-47}<k(511/1024)\), where
  \(k(m)=8m^3(1-m)^2(1-2m)\).

On \(2^{-24}\le u\le 1/128\), scalar solver **b** takes both small
jets in \([0,1/128]\) and excludes \(P\le3/2,\ D\le3/4,\ g\le3/4\)
respectively when the named jet is the remaining one. Both scalar
solvers use the original finite barriers, volume and jet bounds.
They use no asymptotic-axis exclusions.

Solver **sector** now uses the
[sheared corner charts](contact_interval.md). Write
\(r=2^{-j-1}\), \(H\in[2r,4r]\), with shear \(a\) as in those
charts. The solver checks the containing intervals for the
transformed coordinate using its chosen integer shear.

* For \(g\) dominant use \(j=8,\ldots,24,\ H=P+D\),
  \(0\le P\le4r\) and
  \(s=g+P/2+a(H-3r)\in[3/4-ar,1+2r+ar]\).
* For \(P\) or \(D\) dominant write the large jet as \(M\), the
  smaller as \(Y\), and take \(H=Y+\beta g\),
  \(s=M+t g+a(H-3r)\). The pairs \((\beta,t)\) are
  \((109/256,19/4)\) and \((35/256,11/4)\), respectively.
  Then \(u/8\le H\le u\), so \(j=8,\ldots,27\) suffice.
  From \(g\le H/\beta\), the ranges
  \(g\le\min(1/128,16r)\) and \(g\le\min(1/128,32r)\)
  suffice respectively.

In these charts the logarithmic rule in §1 gives
\(\delta H=-H/2\). The velocity of \(s\) includes the shear term
\(a\,\delta H\). Here \(K\le2u^2<.001\), justifying the level
guard. This proves the assertion for all three pair sums.

## 3. Individual faces and the lower angular interval

Assume \(g\le1/2,\ P+D\ge1/4\), hence \(M\ge1/8\).
For \(Y\le1/512\), §2 gives \(g>1/256\). Solver **tube** uses
[the two transverse charts](interior_faces.md), \(j=2,\ldots,8\),
\(g\in[2^{-j},2^{1-j}]\), with uniform \(Y\in[0,1/512]\).
Use the earlier table of tilts, shears and cuts. Here
\(s=M+t g+a(Y-1/1024)\) and
\(\delta s=M+t g-2aY\). The finite pressure test is retained,
and the sign condition on the initial curvature is removed.

For \(g\le1/512\), §2 gives \(Y>3/512\). Solver **warp** uses
[the ten shells in each chart](interior_axis.md#1-domain-and-two-tilted-coordinates)
including the shifted panels near the affine curve. If
\(H=Y+\beta g\), then \(\delta H=H-3\beta g\) and
\(\delta s=M-2t g+a\,\delta H\). In particular the shifted
chart has \(\beta=-1/2,\ t=3/2,\ a=1\). The inherited check
\(g^2P\le7/128\) follows from \(g\le1/512,\ P<11/4\).

Finally, \(K\le1/4096\) would imply \(Y\le1/4\) since
\(K=2gMY\ge2gY^2,\ g>1/512\).
Use solver **angle**, the same two charts with \(H=Y+\beta g\)
as in **sector**, on the larger range \(1/8\le M\le4\).
Here \(1/512\le H\le1/4+(109/256)/2<1/2\). Thus
\(j=2,\ldots,9\) cover both charts, with the previous bounds
on \(g\) using \(1/2\) in place of \(1/128\).
Use \(s\in[-3/2,13/2]\) with the containment check at each
root. The same logarithmic direction, now with unit velocity
on \(M\), handles the whole interval.

Solver **upper** repeats these charts on
\(1/4096\le K\le7/16384\). For \(g\le1/16\) the same product
bound gives \(Y<1/3\), so \(H<1/3+(109/256)/16<1/2\).
For \(g>1/16\) it gives \(Y<1/4\), and the previous bound on
\(H\) applies. The boxes include both sides of the shared level.

## 4. Verification

Use the [finite vertex prerequisites](../../../FINITE_VERTICES.md#6-reproduction-and-scope),
the [comparison estimates](effective_shadow.md), and the same
strict C++20 interval arithmetic assumptions. From the PC-3461
directory run the following.

~~~sh
python3 -B research/detached/general/accelerate_faces.py --algebra
python3 -B research/detached/general/accelerate_faces.py --jobs 4
~~~

The [driver](accelerate_faces.py) accepts a solver name with
**--source** for generated C++ or **--part** for a partial replay.
It checks hashes, root coverage, returned keys where printed, binary
tree counts, success status and totals. Exceeding a work or depth
limit is a failure. The scalar rows count state decisions and
preliminary cuts in the two leaf columns.

| Solver | Roots | Nodes | Cone or scalar leaves | Exclusions | Trial steps | Depth |
|---|---:|---:|---:|---:|---:|---:|
| j | 5 | 19,125 | 9,564 | 1 | 781,140 | 24 |
| g | 16 | 68,452 | 26,444 | 7,790 | 6,024,481 | 15 |
| b | 3 | 2,063 | 1,033 | 0 | 31,683 | 12 |
| sector | 57 | 323,563 | 72,976 | 88,834 | 20,868,685 | 34 |
| tube | 14 | 353,748 | 74,367 | 102,514 | 19,622,366 | 28 |
| warp | 20 | 1,459,788 | 209,298 | 520,606 | 69,510,246 | 39 |
| angle | 16 | 483,250 | 38,717 | 202,916 | 14,108,367 | 32 |
| upper | 16 | 558,412 | 42,940 | 236,274 | 17,223,263 | 39 |
