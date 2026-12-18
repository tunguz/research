# Positive Λ from the intrinsic horizon equation

[PositiveGlobalResult.classification](PositiveGlobalResult.lean#L67) starts with
the smooth metric atlas, torus action and intrinsic tensor equation on
the horizon section, together with a surjective covering by a compact,
simply connected, locally path-connected space. It uses the same
intrinsic setup as the negative-Λ proof. In particular the caller supplies
neither a volume coordinate nor a preferred rotation vector, period
lattice or Gaussian null scalar. The proper-distance components used
in the final quadratic form are those of the adapted chart in
[Intrinsic.coordinates](IntrinsicCoordinates.lean). That earlier theorem
constructs a smooth, full-rank local map into the original atlas around
each point of every free orbit.

The conclusion is a dichotomy on an orbit interval constructed from the
given section.

* In the static case the angular one-form vanishes, the radial one-form
  is $-d\log G$ and $FG$ is constant on the open cylinder. The change of
  Gaussian null radius $R=G r$ puts the quadratic form there into
  $G(2\,dv\,dr+c r^2dv^2)+\gamma$. This $c$ denotes the static value
  $FG$.
* In the rotating case the theorem produces the regular normalized
  profile, both physical axes, the Kerr parameter match, an equivariant
  homeomorphism to a lens space and its cyclic fundamental group.
  [Pulls](PositiveGlobalResult.lean) identifies the full five-dimensional
  quadratic form on the free-orbit region by a smooth coordinate change
  with invertible derivative. The Gaussian null time and radius are fixed
  in this comparison. [Model.lattice](PositiveGlobalLens.lean) identifies
  all angular periods in these coordinates.

A separate equivalence,
[PositiveGlobal.local_iff](PositiveGlobalMaps.lean#L80), classifies **local
horizon-pair isometries on the open angular cover**. For two normalized
regular profiles at fixed $\Lambda>0$ it proves
$$
  \text{there is a germ preserving }(\gamma,h)
  \quad\Longleftrightarrow\quad
  \frac{|a_1|}{m_1}=\frac{|a_2|}{m_2},\qquad
  \frac{c_1}{m_1}=\frac{c_2}{m_2}.
$$
The germ may mix orbit and angular coordinates. Its definition imposes
differentiability, surjectivity of the derivative and preservation of both
tensors. The converse constructs one linear comparison on the open
interval times the angular cover.

The [quotient comparison](PositiveGlobalPeriods.lean#L89) constructs a
single such map preserving the five-dimensional Gaussian null metric.
Its angular part carries each regular collapsing generator to its
counterpart up to sign. For any common quotient order and chosen
primitive generators, it tests whether the map identifies the two
period lattices. Start with the source label $q$, invert it if the map
exchanges the two axes and negate the result if the signs on the rods
differ. Equality with this label is necessary and sufficient for this
map to preserve the periods. This test does not classify all isometries
of unmarked quotients.

## What the proof uses

1. [Static](PositiveGlobalStatic.lean), [Gauge](PositiveGlobalGauge.lean)
   and [Intrinsic](PositiveGlobalIntrinsic.lean) integrate the mixed
   equation before fixing an angular frame. For the zero generator,
   differentiating the radial and angular identities yields $(FG)'=0$
   directly. The proof also gives $dh=0$ and $dF=Fh$ in orbit components.
   For a nonzero generator a determinant-one frame aligns its first
   direction with that generator. Both branches of this reduction work
   for either sign of Λ.
2. [ScaleData](PositiveGlobalScaleData.lean),
   [ScaleVacuum](PositiveGlobalScaleVacuum.lean) and
   [Scale](PositiveGlobalScale.lean) take the actual volume interval
   $[0,b]$ to $[-1,1]$. Under $y=(b/2)(x+1)$ the second angular
   coordinate of a rod is multiplied by $b/2$. The normalized data obey
   the original regularity and vacuum definitions. The warp parameters
   $m,a$ are the half-sum and half-difference of the endpoint values.
   The signed constant $c$ is the normalized product of the central
   warp and Gram determinant minus $3\Lambda m$.
3. [Lens](PositiveGlobalLens.lean) constructs the normalized transversal,
   applies the orbit diagram theorem and transports the two actual
   primitive rods. The order is $|\det(P,Q)|$. The deck label records
   this chosen rod order and signs. [Pull](PositiveGlobalPull.lean)
   recovers $F=P_{11}/G^2-c/G$ from the intrinsic equation.
   [Chart](PositiveGlobalChart.lean) and
   [Regular](PositiveGlobalRegular.lean) prove the metric and one-form
   identities and identify the tangent map with the Fréchet derivative.
4. [Pair](PositiveGlobalPair.lean), [Rigid](PositiveGlobalRigid.lean)
   and [Local](PositiveGlobalLocal.lean) recover both parameters from
   the scalar $\Lambda+|h|^2$ and the radial metric. For nonconstant warp
   an isometry germ carries the normalized volume coordinate to itself
   up to sign. [Compare](PositiveGlobalCompare.lean) and
   [Maps](PositiveGlobalMaps.lean) match the signed twist and angular
   shear, including zero twist, to prove the converse.
5. [Descent](PositiveGlobalDescent.lean) extends the Gram comparison
   by continuity and transforms both one-sided derivatives in the
   no-conical-defect equation. This fixes the scale of each collapsing
   generator. [Periods](PositiveGlobalPeriods.lean) tests the induced
   angular linear map using the full lattice, including the covering
   periods and the fractional generator.

## Scope

The homeomorphism covers the axes. The derivative and tensor comparison
in this proof apply on free orbits. Smooth extension of the comparison
in Cartesian disk charts, the complete identification of lens labels
under global isometries and classification of arbitrary spacetime
isometries are separate questions. The static alternative is an explicit
warped-product statement on the regular region. There is no separate
five-dimensional Frobenius proof in the original axis charts here.

[PositiveKerr.Match](PositiveKerr.lean) verifies parameter inequalities,
degeneracy, curvature, warp and radial profile identities. A derivation
of every component by taking the near-horizon limit of the ambient
Kerr–de Sitter metric remains outside this theorem. See the written
[positive classification](../POSITIVE.md) and
[isometry analysis](../POSITIVE_ISOMETRIES.md) for the further arguments.

## Replay

Use the pinned dependencies and authenticated comparison setup in the
[Lean instructions](README.md). From the project root run

```sh
python3 -B lean/verify_positive_global.py
```

The [transcript](results/positive-global.txt) records a clean build of
the 18 positive-global modules with warnings as errors. The run reused
the checked comparison and 427 cached older local imports with matching
source copies, and rebuilt one older import. The verifier audits 59
declarations, runs the kernel checker on both the classification
and quotient comparison modules, then exports the cited declarations with their transitive
dependencies for Lean and Nanoda. The allowed axioms are
`propext`, `Classical.choice` and `Quot.sound`. To rebuild the entire
local import graph and regenerate the private comparison, use

```sh
python3 -B lean/verify_positive_global.py --fresh
```
