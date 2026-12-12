import OriginalRank

/- Move the regular proper-distance and angle coordinates to an arbitrary overlapping original chart. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Original
open PC3461.Bridge PC3461.Field LensTorus Polar Walk Orbit Global AdSGeometry
local notation "Jac" => AdSGeometry.D
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d}
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}

variable {p q : H} {z : Domain} {t : ℝ} {w : Torus} {f : Domain → Action.T}

structure Spatial (A : MetricAtlas H) (k : Track a d) (w : Torus) (z : Domain)
    (p : H) (f : Domain → Action.T) : Prop where
  inside : f z ∈ (A.coord p).source
  point : ∀ᶠ y in 𝓝 z, A.coord p (f y) = Intrinsic.orbitPoint k w y
  smooth : ContDiffAt ℝ ∞ f z
  rank : Function.Bijective (fderiv ℝ f z)
  g : ∀ i j, A.g p (f z) (fderiv ℝ f z (Intrinsic.basis i)) (fderiv ℝ f z (Intrinsic.basis j)) =
    Distance.metric k.raw z.2 i j
  h : ∀ i, A.h p (f z) (fderiv ℝ f z (Intrinsic.basis i)) = Distance.one k.raw z.2 i

theorem recenter (C : Intrinsic.Coordinates A k w z q f)
    (hit : Intrinsic.orbitPoint k w z ∈ (A.coord p).target) :
    ∃ b, Spatial A k w z p b := by
  let j := transition (A.coord q) (A.coord p) 0
  have l : A.coord q (f z) ∈ (A.coord p).target := C.point.self_of_nhds.symm ▸ hit
  obtain ⟨s,r,g,h⟩ := Original.change C.inside l
  have i : j (f z) ∈ (A.coord p).source := by
    simpa [j,Field.transition] using (A.coord p).map_target l
  have d : fderiv ℝ (j ∘ f) z = (fderiv ℝ j (f z)).comp (fderiv ℝ f z) :=
    fderiv_comp z (s.differentiableAt (by simp)) (C.smooth.differentiableAt (by simp))
  refine ⟨j ∘ f,i,?_,s.comp z C.smooth,?_,?_,?_⟩
  · have c := ((A.coord q).continuousAt C.inside).comp C.smooth.continuousAt
    filter_upwards [c.eventually ((A.coord p).open_target.eventually_mem l),C.point] with y hy e
    simpa [j,Field.transition,← e] using (A.coord p).right_inv hy
  · rw [d]; exact r.comp C.rank
  · intro a b
    rw [d]
    exact (g _ _).trans (C.components.here.1 a b)
  intro a
  rw [d]
  exact (h _).trans (C.components.here.2 a)

theorem spatial [ContinuousVAdd Torus H] [T2Space H] (B : MetricAtlas.Rechart A a)
    (ht : t ∈ Ioo 0 k.L) (hit : w +ᵥ k.path t ∈ (A.coord p).target) :
    ∃ f, Spatial A k w (0,t) p f := by
  obtain ⟨_,C⟩ := Intrinsic.coordinates B k w ht
  apply recenter C
  simpa [Intrinsic.orbitPoint] using hit

#print axioms recenter
#print axioms spatial
end PC3461.Original
end
